module
public import TwoTermWeylLawLean.R7Impedance

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal ComplexConjugate

namespace Weyl.HalfSpace

variable {d p : ℕ}

open Complex
variable {m j : ℕ}

def angle (m : ℕ) (η : V d) (u : ℝ) :=
  ∑ j ∈ Finset.Ico 1 m, arctan ((u:ℂ) / decay m η j)

theorem angle_step {z : ℂ} (hz : 0 < z.re) (u : ℝ) :
    exp (-2 * (arctan (u / z) * I)) = (-(u*I) + z) / (u*I + z) := by
  have hn : z ≠ 0 := by intro he; simp [he] at hz
  have ha : (u:ℂ)*I + z ≠ 0 := by
    intro he
    have hh := congrArg Complex.re he
    simp at hh
    exact hz.ne' hh
  have hb : -((u:ℂ)*I) + z ≠ 0 := by
    intro he
    have hh := congrArg Complex.re he
    simp at hh
    exact hz.ne' hh
  have he : (1 + u / z * I) / (1 - u / z * I) = ((u:ℂ)*I + z) / (-((u:ℂ)*I) + z) := by
    rw [← mul_div_mul_right _ _ hn]
    congr 1 <;> field_simp <;> ring
  rw [neg_mul,exp_neg,arctan,← mul_rotate,← mul_assoc,
    show 2 * (I * (-I / 2)) = 1 by simp [field],one_mul,he,
    exp_log (div_ne_zero ha hb),inv_div]

theorem angle_product (m : ℕ) (η : V d) (u : ℝ) :
    exp (-2 * (angle m η u * I)) = -amplitude m η u := by
  rw [angle,Finset.sum_mul,Finset.mul_sum,exp_sum,amplitude,neg_neg,factor,factor,
    ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun _ hj => angle_step (decay_pos η hj) u

theorem angle_real (m : ℕ) (η : V d) (u : ℝ) : (angle m η u).im = 0 := by
  have hn := congrArg norm (angle_product m η u)
  rw [norm_neg,unit_amplitude,norm_exp,Real.exp_eq_one_iff] at hn
  simp at hn
  exact hn

theorem reflected_phase (m : ℕ) (η : V d) (u : ℝ) :
    amplitude m η u = -exp ((-2 * (angle m η u).re : ℝ) * I) := by
  have he : ((angle m η u).re : ℂ) = angle m η u := by
    apply Complex.ext
    · simp
    simp [angle_real]
  push_cast
  rw [he,mul_assoc,angle_product,neg_neg]

end Weyl.HalfSpace
