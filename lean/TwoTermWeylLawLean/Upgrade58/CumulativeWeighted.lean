module
public import TwoTermWeylLawLean.Upgrade58.CumulativeTransfer
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet Real Asymptotics

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}


theorem traceClose.test {hS : Realization Ω D T S} {hR : Realization Ω D U R}
    {c : Cut} {r ε : ℝ} (h : traceClose hS hR c r ε) {ψ : Func d}
    (hψ : MemLp ψ ⊤ (dx Ω)) :
    ‖(∫ y, ψ y * (diagonal R c r y : ℂ) ∂dx Ω) -
      (∫ y, ψ y * (diagonal S c r y : ℂ) ∂dx Ω)‖ ≤ lpNorm ψ ⊤ (dx Ω) * (ε*r^(d-1)) := by
  let K := joint hS hR c r
  have h₀ : range (lowVectors hS c r) ⊆ K := fun _ h => Submodule.subset_span (Or.inl h)
  have h₁ : range (lowVectors hR c r) ⊆ K := fun _ h => Submodule.subset_span (Or.inr h)
  exact (weighted_difference hψ h₀ h₁).trans (mul_le_mul_of_nonneg_left h lpNorm_nonneg)

def CumulativeData (Ω D : Set (V d)) : Prop :=
  ∃ S, ∃ hS : Realization Ω D (constantOp Ω 0) S, Cumulative hS ∧
    ∀ ψ, ContDiff ℝ ∞ ψ → WeightedLaw Ω D S .closed ψ

theorem NaturalData.cumulativeData (h : NaturalData Ω D) (hΩ : Domain Ω) :
    CumulativeData Ω D := by
  obtain ⟨S,hS,hw,hs⟩ := h
  exact ⟨S,hS,hw.cumulative hΩ hS,hs⟩

theorem CumulativeData.weighted (h : CumulativeData Ω D) (hΩ : Domain Ω) (hD : MeasurableSet D)
    (ht : U.IsSymmetric) (hR : Realization Ω D U R) (c : Cut) {ψ : Func d}
    (hψ : ContDiff ℝ ∞ ψ) : WeightedLaw Ω D R c ψ := by
  obtain ⟨S,hS,hw,hs⟩ := h
  have hb : BasisFor Ω D 0 S := (constantOp_iff hD _).mp hS
  have hl := natural_count hb (hs _ contDiff_const)
  have hsmall := small_of_tests hΩ hS hl
    (tests_of_weighted (le_trans (by decide) hΩ.1) hs)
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
    filter_upwards [hw.transfer hΩ hD hsmall hl ht hR c he,eventually_gt_atTop 0] with r hr hp
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ r^(d-1))]
    refine (hr.test hψ').trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
      (show L ≤ L+1 by linarith) he.le).trans_eq (mul_div_cancel₀ _ (by positivity))) (by positivity)
  refine IsLittleO.congr' (hd.add href) (Eventually.of_forall fun r => ?_) (EventuallyEq.refl ..)
  dsimp only
  abel

theorem CumulativeData.scalar (h : CumulativeData Ω D) (hΩ : Domain Ω) (hD : MeasurableSet D)
    {σ : V d → ℝ} (hσ : MemLp σ ⊤ (area Ω)) (hR : BasisFor Ω D σ R)
    (c : Cut) {ψ : Func d} (hψ : ContDiff ℝ ∞ ψ) : WeightedLaw Ω D R c ψ := by
  obtain ⟨T,ht,_,he⟩ := multiplier hσ
  exact h.weighted hΩ hD ht ((multiplier_iff hD he).mpr hR) c hψ

theorem closedLocal_of_cumulative (hΩ : Domain Ω)
    (h : ∀ D, Partition Ω D → CumulativeData Ω D) (hi : InteriorLocal Ω) :
    ClosedLocal Ω := by
  intro D hd σ hσ
  obtain ⟨R,hR,hl⟩ := hi D hd σ hσ
  refine ⟨R,hR,hl,fun _ hψ => (h D hd).scalar hΩ hd.2.1.measurableSet ?_ hR .closed hψ⟩
  obtain ⟨C,hC⟩ := hΩ.2.2.2.1.isCompact_closure.exists_bound_of_continuousOn
    hσ.continuous.continuousOn
  exact memLp_top_of_bound hσ.continuous.aestronglyMeasurable C
    ((Boundary.wall_ae Ω).mono fun y hy => hC y (frontier_subset_closure hy))

end Weyl.Upgrade58.NonlocalRobinTraceNorm
