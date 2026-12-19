module

public import TwoTermWeylLawLean.BulkCompact
public import TwoTermWeylLawLean.NeumannMode
public import TwoTermWeylLawLean.Upgrade58.RobinModes

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Boundary
open Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)}

def embedField (hΩ : Domain Ω) {v : Field d} (hv : H1 Ω v) : bulk Ω :=
  ⟨liftData hv,⟨⟨_,mem_traceGraph hΩ hv⟩,rfl⟩⟩

def IsTrace (Ω : Set (V d)) (G : bulk Ω →L[ℂ] SpaceY Ω) : Prop :=
  ∀ u : bulk Ω, (u.val,G u) ∈ traceGraph Ω

theorem IsTrace.field {G : bulk Ω →L[ℂ] SpaceY Ω} (hg : IsTrace Ω G)
    (hΩ : Domain Ω) {v : Field d} (hv : H1 Ω v) :
    G (embedField hΩ hv) = traceY hv := by
  let w : traceGraph Ω := ⟨_, hg (embedField hΩ hv)⟩ - ⟨_,mem_traceGraph hΩ hv⟩
  have hw : w.val.1 none = 0 := sub_self (hv.1.toLp v.f)
  exact sub_eq_zero.mp (zero_trace hΩ hw)

theorem bounded_trace (hΩ : Domain Ω) : ∃ G, IsTrace Ω G := by
  obtain ⟨Γ,hΓ⟩ := trace_linear hΩ
  let L := Γ.comp (inc Ω).toLinearMap
  have he (u : bulk Ω) : (u.val,L u) ∈ traceGraph Ω := by
    obtain ⟨v,hv⟩ := u.property
    have h : v.val.1 = u.val := hv
    have hh := h1_of_trace hΩ v (f := v.val.1 none) EventuallyEq.rfl
    have h₁ : hh.1.toLp _ = inc Ω u := by
      rw [show inc Ω u = u.val none from rfl,← h]
      exact Lp.ext hh.1.coeFn_toLp
    have h₂ : hh.2.1.toLp _ = v.val.2 := Lp.ext hh.2.1.coeFn_toLp
    have h' := hΓ _ hh
    rw [h₁,h₂] at h'
    change (u.val,Γ (inc Ω u)) ∈ _
    rw [h',← h]
    exact v.property
  obtain ⟨C,hC,h⟩ := multiplicative_trace hΩ
  have hb (u : bulk Ω) : ‖L u‖ ≤ Real.sqrt C * ‖u‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hC.le,sq ‖u‖,← mul_assoc]
    exact (h ⟨_,he u⟩).trans (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le u.val none)
      (by positivity : 0 ≤ C * ‖u‖))
  exact ⟨L.mkContinuous _ hb,he⟩

def essentialSubspace (G : bulk Ω →L[ℂ] SpaceY Ω) (D : Set (V d)) : Submodule ℂ (bulk Ω) where
  carrier := {v | ∀ᵐ x ∂(area Ω).restrict D, G v x = 0}
  zero_mem' := by rw [mem_ofPred_eq,map_zero]; exact ae_restrict_of_ae (Lp.coeFn_zero _ _ _)
  add_mem' := by
    intro u v hu hv
    change ∀ᵐ x ∂(area Ω).restrict D, G (u+v) x = 0
    rw [map_add]
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_add (G u) (G v)),hu,hv] with x ha hb hc
    rw [ha,Pi.add_apply,hb,hc,zero_add]
  smul_mem' := by
    intro c u hu
    change ∀ᵐ x ∂(area Ω).restrict D, G (c • u) x = 0
    rw [map_smul]
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul c (G u)),hu] with x ha hb
    rw [ha,Pi.smul_apply,hb,smul_zero]

theorem essential_closed (G : bulk Ω →L[ℂ] SpaceY Ω) (D : Set (V d)) :
    IsClosed (essentialSubspace G D : Set (bulk Ω)) := by
  have hm : (area Ω).restrict D ≤ (1:ℝ≥0∞) • area Ω := by
    rw [one_smul]; exact Measure.restrict_le_self
  let R : SpaceY Ω →L[ℝ] Lp ℂ 2 ((area Ω).restrict D) :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hm
  have he : (essentialSubspace G D : Set (bulk Ω)) = {v | R (G v) = 0} := by
    ext v
    have hh : ⇑(R (G v)) =ᵐ[(area Ω).restrict D] ⇑(G v) :=
      Lp.coeFn_LpToLpOfMeasureLeSMul _ hm _
    constructor
    · intro h
      exact Lp.ext ((hh.trans h).trans (Lp.coeFn_zero _ _ _).symm)
    · intro h
      change R (G v) = 0 at h
      rw [h] at hh
      exact hh.symm.trans (Lp.coeFn_zero _ _ _)
  rw [he]
  exact isClosed_eq (R.continuous.comp G.continuous) continuous_const


def mixedSpace (G : bulk Ω →L[ℂ] SpaceY Ω) (D : Set (V d)) : Submodule ℂ (Data Ω) :=
  (essentialSubspace G D).map (bulk Ω).subtype

def toBulk (G : bulk Ω →L[ℂ] SpaceY Ω) (D : Set (V d)) : mixedSpace G D →L[ℂ] bulk Ω :=
  (mixedSpace G D).subtypeL.codRestrict (bulk Ω) fun x => by
    obtain ⟨u,_,hu⟩ := x.property
    change x.val ∈ bulk Ω
    rw [← show u.val = x.val from hu]
    exact u.property

theorem mixed_mem {G : bulk Ω →L[ℂ] SpaceY Ω} (x : mixedSpace G D) :
    ∀ᵐ y ∂(area Ω).restrict D, G (toBulk G D x) y = 0 := by
  obtain ⟨v,hv,he⟩ := x.property
  rw [show toBulk G D x = v from Subtype.ext he.symm]
  exact hv

theorem mixed_closed (hΩ : Domain Ω) (G : bulk Ω →L[ℂ] SpaceY Ω) (D : Set (V d)) :
    IsClosed (mixedSpace G D : Set (Data Ω)) :=
  (bulk_closed hΩ).isClosedEmbedding_subtypeVal.isClosedMap _ (essential_closed G D)

end Weyl.Boundary
