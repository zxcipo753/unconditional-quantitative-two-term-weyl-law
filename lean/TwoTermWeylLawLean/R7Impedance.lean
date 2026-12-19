module
public import TwoTermWeylLawLean.R7DecayPair
public import TwoTermWeylLawLean.R7BoundaryJets

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal ComplexConjugate

namespace Weyl.HalfSpace

variable {d p : ℕ}

open Complex
variable {m j : ℕ}

theorem dispersion (η : V d) (hj : j ∈ Finset.Ico 1 m) :
    ((‖η‖:ℂ)^2 - (-decay m η j)^2)^m = 1 := by
  have h := (Finset.mem_Ico.mp hj).2
  have hm : (m:ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  rw [neg_sq,decay_sq,sub_sub_cancel,root,← exp_natCast_mul,
    mul_div_cancel₀ _ hm,mul_comm,exp_nat_mul_two_pi_mul_I]

def factor (m : ℕ) (η : V d) (z : ℂ) :=
  ∏ j ∈ Finset.Ico 1 m, (z + decay m η j)

theorem factor_ne (m : ℕ) (η : V d) (u : ℝ) : factor m η (u*I) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj hz
  have he := congrArg Complex.re hz
  simp only [add_re,mul_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,sub_zero,zero_add,zero_re] at he
  exact (decay_pos η hj).ne' he

theorem factor_pair (m : ℕ) (η : V d) (u : ℝ) :
    factor m η (-(u*I)) = conj (factor m η (u*I)) := by
  rw [factor,factor,map_prod]
  symm
  apply Finset.prod_nbij' (fun j => m-j) (fun j => m-j)
  · intro j hj; simp only [Finset.mem_Ico] at *; omega
  · intro j hj; simp only [Finset.mem_Ico] at *; omega
  · intro j hj; simp only [Finset.mem_Ico] at *; omega
  · intro j hj; simp only [Finset.mem_Ico] at *; omega
  intro j hj
  rw [map_add,map_mul,conj_ofReal,conj_I,mul_neg,decay_pair η hj]

def amplitude (m : ℕ) (η : V d) (u : ℝ) :=
  -(factor m η (-(u*I)) / factor m η (u*I))

theorem unit_amplitude (m : ℕ) (η : V d) (u : ℝ) : ‖amplitude m η u‖ = 1 := by
  rw [amplitude,norm_neg,norm_div,factor_pair,norm_conj,div_self (norm_ne_zero_iff.mpr
    (factor_ne _ _ _))]

theorem clamped_iff (m : ℕ) (η : V d) (u : ℝ) (R : ℂ) :
    Jets (Finset.Ico 1 m) (decay m η) (-(u*I)) (u*I) 1 R ↔ R = amplitude m η u := by
  rw [jets_iff _ _ _ _ _ _ (decay_inj m η),one_mul,amplitude,← neg_div,
    eq_div_iff (factor_ne m η u)]
  exact add_eq_zero_iff_neg_eq.trans eq_comm

end Weyl.HalfSpace
