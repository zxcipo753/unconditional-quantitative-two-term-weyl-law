module

public import TwoTermWeylLawLean.PathCost

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Charge

/-- A telescoping comparison with integer observation horizons. It
also applies when the crossing lies beyond every horizon in the sum. -/
theorem time_sum {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x)
    (f : ℕ → ℝ≥0∞)
    (h : ∀ n : ℕ, s ≤ n+1 → ENNReal.ofReal x ≤ ENNReal.ofReal ((n:ℝ)+2) * f n)
    (N : ℕ) :
    ENNReal.ofReal (x/(1+s)) ≤ ENNReal.ofReal (2*x/((N:ℝ)+2)) +
      ∑ n ∈ Finset.range N, ENNReal.ofReal (2/((n:ℝ)+2)) * f n := by
  induction N with
  | zero =>
    rw [Finset.range_zero,Finset.sum_empty,add_zero]
    apply ENNReal.ofReal_le_ofReal
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  | succ N ih =>
    rw [Finset.sum_range_succ,add_comm (∑ _ ∈ _, _),← add_assoc,Nat.cast_succ]
    let u := (N:ℝ)+2
    have hu : 0 < u := by unfold u; positivity
    rw [show (N:ℝ)+1+2 = u+1 by unfold u; ring]
    by_cases ht : s ≤ (N:ℝ)+1
    · have h₁ : 2*x/u ≤ 2*x/(u+1) + 2/u^2*x := by
        field_simp
        nlinarith
      have h₂ := mul_le_mul_right (h N ht) (ENNReal.ofReal (2/u^2))
      change _ ≤ ENNReal.ofReal _ * (ENNReal.ofReal u * _) at h₂
      rw [← ENNReal.ofReal_mul (by positivity),← mul_assoc,← ENNReal.ofReal_mul (by positivity),
        show 2/u^2*u = 2/u by field_simp] at h₂
      refine ih.trans (add_le_add_left ?_ _)
      refine (ENNReal.ofReal_le_ofReal h₁).trans ?_
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      exact add_le_add_right h₂ _
    · apply le_add_right
      apply le_add_right
      apply ENNReal.ofReal_le_ofReal
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h₁ : u + 1 ≤ 2*(1+s) := by unfold u; linarith [Nat.cast_nonneg (α := ℝ) N]
      nlinarith

end Charge
end Weyl
