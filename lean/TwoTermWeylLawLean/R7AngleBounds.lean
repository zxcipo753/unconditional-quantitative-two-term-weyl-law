module
public import TwoTermWeylLawLean.R7ClampedAngle

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal ComplexConjugate

namespace Weyl.HalfSpace

variable {d p : ℕ}

open Complex

theorem arctan_bounds {z : ℂ} (hz : 0 < z.re) :
    0 < (arctan z).re ∧ (arctan z).re < Real.pi/2 := by
  let w := (1 + z*I) / (1 - z*I)
  have hn : 1 - z*I ≠ 0 := by
    intro he
    have hh := congrArg Complex.im he
    simp at hh
    exact hz.ne' hh
  have hw : 0 < w.im := by
    unfold w
    rw [Complex.div_im,← sub_div]
    apply div_pos _ (normSq_pos.mpr hn)
    simp
    linarith
  have hl : 0 < w.arg :=
    (arg_nonneg_iff.mpr hw.le).lt_of_ne fun he => hw.ne' (arg_eq_zero_iff.mp he.symm).2
  have hu := arg_lt_pi_iff.mpr (Or.inr hw.ne')
  have he : (arctan z).re = w.arg / 2 := by
    change (-I / 2 * log w).re = _
    rw [mul_re,div_ofNat_re,div_ofNat_im,log_im]
    simp
    ring
  rw [he]
  constructor <;> linarith

theorem mode_bounds {m j : ℕ} {η : V d} (hη : η ∈ ball (0:V d) 1)
    (hj : j ∈ Finset.Ico 1 m) :
    let z := arctan ((height η:ℂ) / decay m η j)
    0 < z.re ∧ z.re < Real.pi/2 := by
  apply arctan_bounds
  rw [Complex.div_re,ofReal_re,ofReal_im,zero_mul,zero_div,add_zero]
  have h := decay_pos η hj
  have hn : decay m η j ≠ 0 := by intro he; simp [he] at h
  exact div_pos (mul_pos (height_pos hη) h) (normSq_pos.mpr hn)

theorem angle_measurable (m : ℕ) :
    Measurable (fun η : V d => (angle m η (height η)).re) := by
  unfold angle decay arctan height
  fun_prop

end Weyl.HalfSpace
