module

public import TwoTermWeylLawLean.Upgrade58.ModeBands

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

open Real

theorem near_scale {r v a b A B N : ℝ} (hd : 2 ≤ d) (hr : 0 < r) (hv : 0 < v)
    (hN : 0 ≤ N) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : a ≤ A * (1+v) * r^(d-1)) (hb : b ≤ B * r^d) :
    N * (√a * √b) / (2 * r * v) ≤
      (N * √A * √B / 2) * √(1+v) * r ^ ((d:ℝ) - 3 / 2) / v := by
  have he : √(r^(d-1)) * √(r^d) = r ^ ((d:ℝ) - 3 / 2) * r := by
    rw [← Real.rpow_natCast r (d-1),← Real.rpow_natCast r d,
      Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hr.le,
      ← Real.rpow_mul hr.le,← Real.rpow_add hr,← Real.rpow_add_one hr.ne',
      Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one]
    congr 1
    ring
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul (sqrt_le_sqrt ha) (sqrt_le_sqrt hb) (sqrt_nonneg _) (sqrt_nonneg _))
    hN) (by positivity : 0 ≤ 2 * r * v)).trans_eq ?_
  rw [Real.sqrt_mul (by positivity : 0 ≤ A * (1+v)),Real.sqrt_mul hA,Real.sqrt_mul hB]
  rw [div_eq_div_iff (by positivity) hv.ne']
  linear_combination N * √A * √B * √(1+v) * v * he

theorem far_scale {r v a b A B N : ℝ} (hr : 0 < r) (hv : 0 < v)
    (hN : 0 ≤ N) (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : a ≤ A * r^d) (hb : b ≤ B * r^d) :
    N * √a * √b * v ^ (-(3:ℝ) / 2) ≤
      N * √A * √B * r ^ (d:ℝ) * v ^ (-(3:ℝ) / 2) := by
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (sqrt_le_sqrt ha) hN)
    (sqrt_le_sqrt hb) (sqrt_nonneg _) (by positivity)).trans_eq ?_
  rw [Real.sqrt_mul hA,Real.sqrt_mul hB,Real.rpow_natCast]
  linear_combination N * √A * √B * Real.sq_sqrt (show 0 ≤ r^d by positivity)

/-- The count at either endpoint is controlled by a single heat trace. -/
theorem heat_card (hR : Realization Ω D U R) (c : Cut) {r : ℝ} (hr : 0 < r)
    (hz : Summable (heatTerm R (r^2)⁻¹)) :
    ((lowSet hR c r).card : ℝ) ≤ exp 1 * ∑' i, heatTerm R (r^2)⁻¹ i := by
  let I := lowSet hR c r
  have hu := hz.sum_le_tsum I (fun i _ => (exp_pos _).le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (exp_pos 1).le)
  rw [Finset.mul_sum]
  calc (I.card:ℝ) = ∑ _i ∈ I, (1:ℝ) := by simp
       _ ≤ _ := by
        refine Finset.sum_le_sum fun i hi => ?_
        change 1 ≤ exp 1 * exp (-(r^2)⁻¹ * R.μ i)
        rw [← exp_add]
        apply Real.one_le_exp
        rw [neg_mul,← sub_eq_add_neg,sub_nonneg,← div_eq_inv_mul,div_le_iff₀ (by positivity),
          one_mul]
        exact in_low hR c r hi

end Weyl.Upgrade58.NonlocalRobinTraceNorm
