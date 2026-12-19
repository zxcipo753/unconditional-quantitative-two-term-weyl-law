module
public import TwoTermWeylLawLean.R7PlateRational

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal ComplexConjugate

namespace Weyl.HalfSpace

variable {d p : ℕ}

open Complex
variable {α t : ℝ}

theorem free_unit (α t : ℝ) : ‖freeReflection α t‖ = 1 := by
  rw [freeReflection,norm_neg,show -2 * (freeAngle α t:ℂ) =
    ((-2 * freeAngle α t:ℝ):ℂ) by simp,norm_exp_ofReal_mul_I]

theorem free_iff (hα : α < 1) (ht : t^2 < 1) (R : ℂ) :
    (∃ c, total (moment α t) t R c = 0 ∧ total (force α t) t R c = 0) ↔
      R = freeReflection α t := by
  have hn : (radiation α t:ℂ) * I + impedance α t ≠ 0 := by
    intro he
    have hi := congrArg Complex.im he
    simp at hi
    exact (radiation_pos hα ht).ne' hi
  rw [plate_eliminate hα ht,mul_comm _ R,← eq_div_iff hn]
  by_cases h : lower α t = 0
  · rw [singular_reflection h]
    have hz : (impedance α t:ℂ) = 0 := by simp [impedance,h]
    rw [hz,add_zero] at hn
    rw [hz,add_zero,sub_zero,div_self hn]
  rw [regular_reflection h,← neg_div,neg_add,neg_neg,sub_eq_add_neg]

theorem supported_iff (α : ℝ) (ht : t^2 < 1) (R c : ℂ) :
    (total (fun _ => 1) t R c = 0 ∧ total (moment α t) t R c = 0) ↔ R = -1 ∧ c = 0 := by
  rw [moment_eq _ ht]
  simp only [total,mul_one]
  constructor
  · rintro ⟨he,hm⟩
    have hu : (lower α t:ℂ)+upper α t = 2 := by
      unfold lower upper; push_cast; ring
    have hz : c = 0 := by
      linear_combination (norm := ring) (lower α t:ℂ)/2 * he + hm/2 - c/2 * hu
    exact ⟨by linear_combination he - hz,hz⟩
  rintro ⟨rfl,rfl⟩
  simp

end Weyl.HalfSpace
