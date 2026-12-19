module
public import TwoTermWeylLawLean.R7PlateSymbols

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal ComplexConjugate

namespace Weyl.HalfSpace

variable {d p : ℕ}

open Complex

def impedance (α t : ℝ) := evanescent t * (lower α t)^2
def radiation (α t : ℝ) := wave t * (upper α t)^2

theorem upper_pos {α : ℝ} (hα : α < 1) (t : ℝ) : 0 < upper α t :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg (sub_nonneg.mpr hα.le) (sq_nonneg _))

theorem radiation_pos {α t : ℝ} (hα : α < 1) (ht : t^2 < 1) : 0 < radiation α t :=
  mul_pos (Real.sqrt_pos.mpr (sub_pos.mpr ht)) (pow_pos (upper_pos hα t) 2)

theorem plate_eliminate {α t : ℝ} (hα : α < 1) (ht : t^2 < 1) (R : ℂ) :
    (∃ c, total (moment α t) t R c = 0 ∧ total (force α t) t R c = 0) ↔
      (radiation α t * I + impedance α t) * R = radiation α t * I - impedance α t := by
  have hn : (upper α t:ℂ) ≠ 0 := by exact_mod_cast (upper_pos hα t).ne'
  simp_rw [moment_eq α ht,force_eq α ht,radiation,impedance]
  push_cast
  constructor
  · rintro ⟨c,hm,hf⟩
    linear_combination -(upper α t:ℂ) * hf - (evanescent t:ℂ) * lower α t * hm
  intro he
  refine ⟨(lower α t:ℂ) * (1+R) / upper α t,?_,?_⟩
  · rw [div_mul_cancel₀ _ hn]; ring
  apply mul_left_cancel₀ hn
  rw [mul_sub,← mul_assoc,← mul_assoc,← mul_assoc]
  field_simp
  linear_combination -he

def freeReflection (α t : ℝ) :=
  -exp ((-2 * (freeAngle α t:ℂ)) * I)

theorem singular_reflection {α t : ℝ} (he : lower α t = 0) : freeReflection α t = 1 := by
  unfold lower at he
  rw [freeReflection,freeAngle,ite_eq_left he]
  push_cast
  rw [show (-2:ℂ) * (Real.pi/2) * I = -(Real.pi*I) by ring,exp_neg,exp_pi_mul_I]
  norm_num

theorem regular_reflection {α t : ℝ} (he : lower α t ≠ 0) :
    freeReflection α t =
      -((-((radiation α t:ℂ)*I) + impedance α t) / ((radiation α t:ℂ)*I + impedance α t)) := by
  have he' : 0 < impedance α t :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) (sq_pos_of_ne_zero he)
  have hx : freeAngle α t = Real.arctan (radiation α t / impedance α t) := by
    unfold lower at he
    rw [freeAngle,ite_eq_right he]
    rfl
  rw [freeReflection,hx,ofReal_arctan,ofReal_div,mul_assoc,
    angle_step (by rw [ofReal_re]; exact he')]

end Weyl.HalfSpace
