module

public import TwoTermWeylLawLean.Upgrade58.NonlocalRobinTraceNorm

@[expose] public section
noncomputable section

open Filter Real Set
open scoped Topology

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm

/-- Infinite heat traces. Nonnegativity of the Jensen deficit permits
restricting to a finite window before taking the heat trace difference.
No summability of the weighted boundary masses is assumed. -/
theorem window_mass {d : ℕ} {R C : ℝ} (hR : 0 < R)
    {ν w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j) (F : Finset ℕ)
    (hf : ∀ j ∈ F, ν j ≤ R ^ 2)
    (hheat : let t := (R^2)⁻¹
             Summable (fun j => exp (-t * (ν j - w j))) ∧
             Summable (fun j => exp (-t * ν j)) ∧
             (∑' j, exp (-t * (ν j - w j))) - (∑' j, exp (-t * ν j)) ≤
               C * t ^ (1 - (d : ℝ) / 2)) :
    ∑ j ∈ F, w j ≤ exp 1 * C * R ^ d := by
  let t := (R^2)⁻¹
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨ha,hb,hc⟩ := hheat
  let D := fun j => exp (-t * (ν j - w j)) - exp (-t * ν j)
  have hpt (j : ℕ) : t * (exp (-t * ν j) * w j) ≤ D j := by
    unfold D
    rw [show -t * (ν j - w j) = -t * ν j + t * w j by ring, exp_add]
    linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t * w j)) (exp_pos (-t * ν j)).le]
  have hnn (j : ℕ) : 0 ≤ D j :=
    le_trans (mul_nonneg ht.le (mul_nonneg (exp_pos _).le (hw j))) (hpt j)
  have hu : ∑ j ∈ F, D j ≤ C * t ^ (1 - (d : ℝ) / 2) := by
    rw [← ha.tsum_sub hb] at hc
    exact ((ha.sub hb).sum_le_tsum F (fun j _ => hnn j)).trans hc
  have hl : t * exp (-1) * (∑ j ∈ F, w j) ≤ C * t ^ (1 - (d : ℝ) / 2) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun j hj => ?_).trans hu
    rw [mul_assoc]
    apply le_trans _ (hpt j)
    have he : -1 ≤ -t * ν j := by
      rw [neg_mul, neg_le_neg_iff]
      exact (mul_le_mul_of_nonneg_left (hf j hj) ht.le).trans_eq
        (inv_mul_cancel₀ (by positivity : R^2 ≠ 0))
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr he) (hw j)) ht.le
  have hpow : t ^ (1 - (d : ℝ) / 2) = t * R ^ d := by
    unfold t
    rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast R 2, ← Real.rpow_mul hR.le,
      ← Real.rpow_neg hR.le, ← Real.rpow_neg hR.le, ← Real.rpow_natCast R d, ← Real.rpow_add hR]
    congr 1
    push_cast
    ring
  rw [hpow, exp_neg] at hl
  apply (mul_le_mul_iff_right₀ (show 0 < t * (exp 1)⁻¹ by positivity)).mp
  apply hl.trans_eq
  field_simp

/-- The window has finite support even if the enumeration is unsorted. -/
theorem rough_mass_tsum {d : ℕ} {R C : ℝ} (hR : 0 < R)
    {ν w : ℕ → ℝ} (hν : Tendsto ν atTop atTop) (hw : ∀ j, 0 ≤ w j)
    (hheat : let t := (R^2)⁻¹
             Summable (fun j => exp (-t * (ν j - w j))) ∧
             Summable (fun j => exp (-t * ν j)) ∧
             (∑' j, exp (-t * (ν j - w j))) - (∑' j, exp (-t * ν j)) ≤
               C * t ^ (1 - (d : ℝ) / 2)) :
    ∑' j, (if ν j ≤ R ^ 2 then w j else 0) ≤ exp 1 * C * R ^ d := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp (hν.eventually (eventually_gt_atTop (R ^ 2)))
  let F := (Finset.range n).filter fun j => ν j ≤ R ^ 2
  have hf (j) (hj : j ∈ F) := (Finset.mem_filter.mp hj).2
  rw [tsum_eq_sum (s := F)]
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun j hj => ite_eq_left (hf j hj))) ?_
    exact window_mass hR hw F hf hheat
  · intro j hj
    exact ite_eq_right fun h => hj (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (lt_of_not_ge fun h' => (hn j h').not_ge h),h⟩)

end Weyl.Upgrade58.NonlocalRobinTraceNorm
