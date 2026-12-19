module
public import TwoTermWeylLawLean.R7FreeWave
public import TwoTermWeylLawLean.R7SurfaceMode

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal ComplexConjugate

namespace Weyl.HalfSpace

variable {d p : ℕ}

open Complex

theorem normal_iff (α : ℝ) {t : ℝ} (ht : t^2 < 1) (R c : ℂ) :
    (total id t R c = 0 ∧ total (force α t) t R c = 0) ↔ R = 1 ∧ c = 0 := by
  rw [force_eq _ ht]
  simp only [total,id_eq]
  constructor
  · rintro ⟨he,hf⟩
    have hu : (lower α t:ℂ)+upper α t = 2 := by
      unfold lower upper; push_cast; ring
    have hv : (evanescent t:ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by positivity : 0 < 1+t^2)).ne'
    have hw : (wave t:ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (sub_pos.mpr ht)).ne'
    have hz : c = 0 := by
      apply mul_right_cancel₀ hv
      linear_combination -(upper α t:ℂ)/2 * he - hf/2 - c * evanescent t / 2 * hu
    rw [hz,zero_mul,add_zero] at he
    refine ⟨mul_right_cancel₀ (mul_ne_zero hw I_ne_zero) ?_,hz⟩
    linear_combination he
  rintro ⟨rfl,rfl⟩
  simp

theorem surface_determinant (α : ℝ) {s : ℝ} (hs : 0 < s) (ht : s ≤ 1) :
    let r := (-Real.sqrt (1-s):ℂ)
    let z := (-Real.sqrt (1+s):ℂ)
    moment α 1 r * force α 1 z - moment α 1 z * force α 1 r = 0 ↔ surfaceMode α s := by
  intro r z
  have hr : r^2 = 1-(s:ℂ) := by
    unfold r
    rw [neg_sq]
    exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr ht)
  have hz : z^2 = 1+(s:ℂ) := by
    unfold z
    rw [neg_sq]
    exact_mod_cast Real.sq_sqrt (by linarith : 0 ≤ 1+s)
  unfold moment force surfaceMode
  rw [hr,hz,← Complex.ofReal_inj]
  push_cast
  unfold r z
  constructor <;> intro h <;> linear_combination -h

end Weyl.HalfSpace
