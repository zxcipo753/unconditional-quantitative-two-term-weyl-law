module
public import TwoTermWeylLawLean.R7SurfaceRoot

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal ComplexConjugate

namespace Weyl.HalfSpace

variable {d p : ℕ}

/-- The surface determinant for the two evanescent exponents
−√(1−s), −√(1+s), at unit tangential frequency. -/
def surfaceMode (α s : ℝ) :=
  Real.sqrt (1-s) * (1-α+s)^2 = Real.sqrt (1+s) * (1-α-s)^2

theorem surface_iff {α s : ℝ} (hl : -1 < α) (hu : α < 1) (hs : 0 < s) (ht : s ≤ 1) :
    surfaceMode α s ↔ s^2 = surface α := by
  let L := Real.sqrt (1-s) * (1-α+s)^2
  let R := Real.sqrt (1+s) * (1-α-s)^2
  have he : L^2 - R^2 = -2*s * secular α (s^2) := by
    unfold L R secular centre
    rw [mul_pow,mul_pow,Real.sq_sqrt (sub_nonneg.mpr ht),Real.sq_sqrt (by linarith : 0 ≤ 1+s)]
    ring
  have hz : L = R ↔ L^2 - R^2 = 0 := by
    rw [sub_eq_zero]
    exact ⟨fun h => congrArg (·^2) h,fun h =>
      (Real.sqrt_sq (show 0 ≤ L by unfold L; positivity)).symm.trans
        ((congrArg Real.sqrt h).trans (Real.sqrt_sq (show 0 ≤ R by unfold R; positivity)))⟩
  change L = R ↔ _
  rw [hz,he,mul_eq_zero,or_iff_right (mul_ne_zero (by norm_num) hs.ne'),secular_unique hl hu
    (sq_nonneg _)]

theorem surface_exists {α : ℝ} (hl : -1 < α) (hu : α < 1) :
    (∃ s, 0 < s ∧ s < 1 ∧ surfaceMode α s) ↔ α ≠ 0 := by
  constructor
  · rintro ⟨s,hs,ht,he⟩ hz
    have hf := (surface_iff hl hu hs ht.le).mp he
    rw [(surface_le hl hu).2.mpr hz] at hf
    nlinarith
  intro hn
  have hp := (surface_pos hl hu).1
  have ht : surface α < 1 := (surface_le hl hu).1.lt_of_ne (mt (surface_le hl hu).2.mp hn)
  have hs := Real.sqrt_pos.mpr hp
  have hh : Real.sqrt (surface α) < 1 := by nlinarith [Real.sq_sqrt hp.le]
  exact ⟨_,hs,hh,(surface_iff hl hu hs hh.le).mpr (Real.sq_sqrt hp.le)⟩

theorem admissible {α : ℝ} (hd : 2 ≤ d) (hl : -1 / ((d:ℝ)-1) < α) :
    -1 < α := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  exact lt_of_le_of_lt ((le_div_iff₀ (by linarith : 0 < (d:ℝ)-1)).mpr (by linarith)) hl

end Weyl.HalfSpace
