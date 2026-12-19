module
public import TwoTermWeylLawLean.R7Face

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal ComplexConjugate

namespace Weyl.HalfSpace

variable {d p : ℕ}

open Complex

def root (m j : ℕ) := exp (2 * Real.pi * I * j / m)

def decay (m : ℕ) (η : V d) (j : ℕ) := ((‖η‖ : ℂ)^2 - root m j) ^ ((1:ℂ)/2)

theorem root_unique {m j k : ℕ} (hj : j < m) (hk : k < m) (he : root m j = root m k) :
    j = k := by
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have hm : (m:ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h : (j:ℂ) = k + (n:ℂ)*m := by
    field_simp at hn
    rw [hn,mul_comm (m:ℂ)]
  have h' : (j:ℤ) = k + n*m := by exact_mod_cast h
  rcases lt_trichotomy n 0 with hl|hl|hl
  · nlinarith [show (k:ℤ) < m by omega]
  · simp only [hl,zero_mul,add_zero] at h'
    omega
  nlinarith [show (j:ℤ) < m by omega]

theorem decay_sq (m : ℕ) (η : V d) (j : ℕ) :
    decay m η j ^ 2 = (‖η‖:ℂ)^2 - root m j := by
  rw [decay,← cpow_mul_nat]
  norm_num

theorem decay_inj (m : ℕ) (η : V d) : Set.InjOn (decay m η) (Finset.Ico 1 m) := by
  intro j hj k hk he
  have ha := congrArg (· ^ 2) he
  rw [decay_sq,decay_sq] at ha
  exact root_unique (Finset.mem_Ico.mp hj).2 (Finset.mem_Ico.mp hk).2 (sub_right_inj.mp ha)

theorem root_unit (m j : ℕ) : ‖root m j‖ = 1 := by
  have he : root m j = exp (((2 * Real.pi * j / m : ℝ):ℂ)*I) := by
    unfold root
    push_cast
    congr 1
    ring
  rw [he,norm_exp_ofReal_mul_I]

end Weyl.HalfSpace
