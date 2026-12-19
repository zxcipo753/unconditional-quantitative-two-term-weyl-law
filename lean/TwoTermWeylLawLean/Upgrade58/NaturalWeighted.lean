module
public import TwoTermWeylLawLean.Upgrade58.NaturalTransfer
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet Real Asymptotics

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

def NaturalData (Ω D : Set (V d)) : Prop :=
  ∃ S, ∃ hS : Realization Ω D (constantOp Ω 0) S, UnitWindow hS ∧
    ∀ ψ, ContDiff ℝ ∞ ψ → WeightedLaw Ω D S .closed ψ

theorem natural_count (hs : BasisFor Ω D 0 S)
    (h : WeightedLaw Ω D S .closed (fun _ => 1)) :
    mixedRemainder Ω D S .closed =o[atTop] (fun t : ℝ => t^(d-1)) := by
  have hc : (fun t => (mixedRemainder Ω D S .closed t : ℂ))
      =o[atTop] (fun t : ℝ => t^(d-1)) := by
    refine IsLittleO.congr' h (Eventually.of_forall fun t => ?_) (EventuallyEq.refl ..)
    simp only [one_mul,integral_complex_ofReal,trace_count hs,volume_one,
      setIntegral_const,Complex.real_smul,mul_one,mixedRemainder]
    push_cast
    ring
  exact isLittleO_iff.mpr fun ε hε => by
    simpa only [Complex.norm_real] using isLittleO_iff.mp hc hε

/-- Neither pointwise asymptotics nor any nonzero scalar coefficient is
required to transfer the weighted law on a fixed partition. -/
theorem NaturalData.weighted (h : NaturalData Ω D) (hΩ : Domain Ω) (hD : MeasurableSet D)
    (ht : U.IsSymmetric) (hR : Realization Ω D U R) (c : Cut) {ψ : Func d}
    (hψ : ContDiff ℝ ∞ ψ) : WeightedLaw Ω D R c ψ := by
  obtain ⟨S,hS,hw,hs⟩ := h
  have hb : BasisFor Ω D 0 S := (constantOp_iff hD _).mp hS
  have hl := natural_count hb (hs _ contDiff_const)
  have href : WeightedLaw Ω D S c ψ := by
    cases c
    · exact hs ψ hψ
    · exact weighted_strict hb (hs ψ hψ)
  obtain ⟨C,hC⟩ := hΩ.2.2.2.1.isCompact_closure.exists_bound_of_continuousOn
    hψ.continuous.continuousOn
  have hψ' : MemLp ψ ⊤ (dx Ω) :=
    memLp_top_of_bound hψ.continuous.aestronglyMeasurable C
      ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun y hy => hC y (subset_closure hy))
  have hd : (fun r : ℝ => (∫ y, ψ y * (diagonal R c r y : ℂ) ∂dx Ω) -
      (∫ y, ψ y * (diagonal S c r y : ℂ) ∂dx Ω)) =o[atTop] (fun r : ℝ => r^(d-1)) := by
    refine isLittleO_iff.mpr fun ε hε => ?_
    let L := lpNorm ψ ⊤ (dx Ω)
    have hL : 0 ≤ L := lpNorm_nonneg
    have he : 0 < ε/(L+1) := by positivity
    filter_upwards [hw.trace_transfer hΩ hD hl ht hR c he,eventually_gt_atTop 0] with r hr hp
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ r^(d-1))]
    refine (hr.2 ψ hψ').trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
      (show L ≤ L+1 by linarith) he.le).trans_eq (mul_div_cancel₀ _ (by positivity))) (by positivity)
  refine IsLittleO.congr' (hd.add href) (Eventually.of_forall fun r => ?_) (EventuallyEq.refl ..)
  dsimp only
  abel

theorem NaturalData.scalar (h : NaturalData Ω D) (hΩ : Domain Ω) (hD : MeasurableSet D)
    {σ : V d → ℝ} (hσ : MemLp σ ⊤ (area Ω)) (hR : BasisFor Ω D σ R)
    (c : Cut) {ψ : Func d} (hψ : ContDiff ℝ ∞ ψ) : WeightedLaw Ω D R c ψ := by
  obtain ⟨T,ht,_,he⟩ := multiplier hσ
  exact h.weighted hΩ hD ht ((multiplier_iff hD he).mpr hR) c hψ

def InteriorLocal (Ω : Set (V d)) : Prop :=
  ∀ D, Partition Ω D → ∀ σ : V d → ℝ, ContDiff ℝ ∞ σ →
    ∃ R, BasisFor Ω D σ R ∧ ∀ᵐ x ∂dx Ω, LocalLaw R .closed x

theorem closedLocal_of_natural (hΩ : Domain Ω)
    (h : ∀ D, Partition Ω D → NaturalData Ω D) (hi : InteriorLocal Ω) :
    ClosedLocal Ω := by
  intro D hd σ hσ
  obtain ⟨R,hR,hl⟩ := hi D hd σ hσ
  refine ⟨R,hR,hl,fun _ hψ => (h D hd).scalar hΩ hd.2.1.measurableSet ?_ hR .closed hψ⟩
  obtain ⟨C,hC⟩ := hΩ.2.2.2.1.isCompact_closure.exists_bound_of_continuousOn
    hσ.continuous.continuousOn
  exact memLp_top_of_bound hσ.continuous.aestronglyMeasurable C
    ((Boundary.wall_ae Ω).mono fun y hy => hC y (frontier_subset_closure hy))

end Weyl.Upgrade58.NonlocalRobinTraceNorm
