module

public import TwoTermWeylLawLean.Upgrade58.VanishingTransfer

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

open Real Asymptotics

theorem weighted_perturbation {c : Cut} {ψ : Func d}
    (h : WeightedLaw Ω D S c ψ) {e : ℝ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hh : ∀ᶠ r : ℝ in atTop,
      ‖(∫ y, ψ y * (diagonal R c r y : ℂ) ∂dx Ω) -
        (∫ y, ψ y * (diagonal S c r y : ℂ) ∂dx Ω)‖ ≤ e r * r^(d-1)) :
    WeightedLaw Ω D R c ψ := by
  have hd : (fun r : ℝ => (∫ y, ψ y * (diagonal R c r y : ℂ) ∂dx Ω) -
      (∫ y, ψ y * (diagonal S c r y : ℂ) ∂dx Ω)) =o[atTop] (fun r : ℝ => r^(d-1)) := by
    refine isLittleO_iff.mpr fun ε hε => ?_
    filter_upwards [hh,he.eventually (gt_mem_nhds hε),eventually_gt_atTop 0] with r hr he' hp
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ r^(d-1))]
    exact hr.trans (mul_le_mul_of_nonneg_right he'.le (by positivity))
  refine IsLittleO.congr' (hd.add h) (Eventually.of_forall fun r => ?_) (EventuallyEq.refl ..)
  dsimp only
  abel

/-- Transfer the native weighted two-term law to every bounded
self-adjoint boundary operator. No boundary value of the operator or
smoothness of its kernel is assumed. -/
theorem mixed_weighted (hΩ : Domain Ω) (hd : Partition Ω D) (he : LocalE Ω)
    (ht : U.IsSymmetric) (hS : Realization Ω D (constantOp Ω 0) S) {P M : Spectrum d}
    (hm : BasisFor Ω D (fun _ => -(‖U‖+1)) M)
    (hp : BasisFor Ω D (fun _ => ‖U‖) P)
    (hw : ScalarWindows hS M P) :
    (∃ R, Realization Ω D U R) ∧ ∀ R, Realization Ω D U R → ∀ c ψ,
      ContDiff ℝ ∞ ψ → WeightedLaw Ω D R c ψ := by
  refine ⟨realization hΩ D ht,fun R hR c ψ hψ => ?_⟩
  have hs := (constantOp_iff hd.2.1.measurableSet 0).mp hS
  have h := ((he D hd (fun _ => 0) contDiff_const).2 S hs c).2 ψ hψ
  obtain ⟨e,he',hv⟩ := vanishing_transfer hΩ hd he ht hR hS hm hp hw c
  obtain ⟨C,hC⟩ := hΩ.2.2.2.1.isCompact_closure.exists_bound_of_continuousOn
    hψ.continuous.continuousOn
  have hψ' : MemLp ψ ⊤ (dx Ω) :=
    memLp_top_of_bound hψ.continuous.aestronglyMeasurable C
      ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun y hy => hC y (subset_closure hy))
  have hl : Tendsto (fun r => lpNorm ψ ⊤ (dx Ω) * e r) atTop (𝓝 0) := by
    simpa only [mul_zero] using he'.const_mul (lpNorm ψ ⊤ (dx Ω))
  refine weighted_perturbation h hl ?_
  filter_upwards [hv] with r hr
  rw [mul_assoc]
  exact hr.2 ψ hψ'

end Weyl.Upgrade58.NonlocalRobinTraceNorm
