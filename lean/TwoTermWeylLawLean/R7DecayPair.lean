module
public import TwoTermWeylLawLean.R7NormalRoots

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal ComplexConjugate

namespace Weyl.HalfSpace

variable {d p : ℕ}

open Complex
variable {m j : ℕ}

theorem root_obstruction (hj : j ∈ Finset.Ico 1 m) {x : ℝ} (hx : 0 ≤ x) :
    root m j ≠ (x:ℂ) := by
  intro he
  obtain ⟨ha,hb⟩ := Finset.mem_Ico.mp hj
  have hu := root_unit m j
  rw [he,norm_real,Real.norm_eq_abs,abs_of_nonneg hx] at hu
  rw [hu,ofReal_one] at he
  have hz : root m 0 = 1 := by simp [root]
  have hn := root_unique hb (show 0 < m by omega) (he.trans hz.symm)
  omega

theorem decay_pos (η : V d) (hj : j ∈ Finset.Ico 1 m) :
    0 < (decay m η j).re := by
  have hn : 0 ≤ (decay m η j).re := by
    rw [decay,one_div,cpow_inv_two_re]
    exact Real.sqrt_nonneg _
  apply lt_of_le_of_ne hn
  intro he
  let y := (decay m η j).im
  have hy : decay m η j = y*I := by
    rw [← re_add_im (decay m η j),← he,ofReal_zero,zero_add]
  have hh := decay_sq m η j
  rw [hy,mul_pow,I_sq,mul_neg_one] at hh
  apply root_obstruction hj (show 0 ≤ ‖η‖^2+y^2 by positivity)
  push_cast
  linear_combination hh

theorem root_pair (hj : j ∈ Finset.Ico 1 m) :
    root m (m-j) = conj (root m j) := by
  obtain ⟨_,h⟩ := Finset.mem_Ico.mp hj
  have hm : (m:ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  unfold root
  rw [← exp_conj,exp_eq_exp_iff_exists_int]
  refine ⟨1,?_⟩
  rw [Nat.cast_sub h.le]
  simp only [map_div₀,map_mul,map_natCast,conj_I,conj_ofReal,map_ofNat,Int.cast_one]
  field_simp
  ring

theorem decay_pair (η : V d) (hj : j ∈ Finset.Ico 1 m) :
    decay m η (m-j) = conj (decay m η j) := by
  have hk : m-j ∈ Finset.Ico 1 m := by
    obtain ⟨ha,hb⟩ := Finset.mem_Ico.mp hj
    exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
  have hh : decay m η (m-j) ^ 2 = (conj (decay m η j)) ^ 2 := by
    rw [← map_pow,decay_sq,decay_sq,root_pair hj,map_sub,map_pow,conj_ofReal]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with he|he
  · exact he
  have hn := decay_pos η hk
  rw [he,neg_re,conj_re] at hn
  linarith [decay_pos η hj]

end Weyl.HalfSpace
