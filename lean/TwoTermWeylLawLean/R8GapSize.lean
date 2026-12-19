module
public import TwoTermWeylLawLean.R8ModeResidual

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Riesz
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

def gapSize (hS : Realization Ω D T S) (hR : Realization Ω D U R) (t : ℝ) :=
  ∑ j ∈ lowSet hR .strict t, ‖gapVector hS hR t j‖

theorem gap_size (hΩ : Domain Ω) (hD : MeasurableSet D) (ht : T.IsSymmetric)
    (hu : U.IsSymmetric) (hS : Realization Ω D T S) (hR : Realization Ω D U R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t : ℝ in atTop,
      gapSize hS hR t ≤ B * ‖T-U‖ * √t * t^d := by
  obtain ⟨C,hC,h⟩ := gap_estimate hΩ ht hu hS hR
  obtain ⟨D₁,h₁,hD₁⟩ := cumulative_all hΩ hD hR .strict
  obtain ⟨D₂,h₂,hD₂⟩ := count_growth hΩ hD hu hR
  refine ⟨√(D₂*(C*D₁)),by positivity,?_⟩
  filter_upwards [h,hD₁,hD₂,eventually_gt_atTop 0] with t he hm hn hp
  let I := lowSet hR .strict t
  have ha : (I.card:ℝ) ≤ D₂*t^d := (low_count hR .strict t).le.trans (hn .strict)
  have hb : ∑ j ∈ I, ‖gapVector hS hR t j‖^2 ≤ C*t*‖T-U‖^2 * (D₁*t^d) := by
    refine (Finset.sum_le_sum he).trans ?_
    simp only [mul_pow,← Finset.mul_sum]
    rw [mul_assoc (C*t)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (sq_nonneg _)) (by positivity)
  have hh := Finset.sum_mul_sq_le_sq_mul_sq I (fun _ => (1:ℝ))
    (fun j => ‖gapVector hS hR t j‖)
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at hh
  apply le_of_sq_le_sq _ (by positivity)
  refine hh.trans ((mul_le_mul ha hb (by positivity) (by positivity)).trans_eq ?_)
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hp.le]
  ring

end Weyl.Riesz
