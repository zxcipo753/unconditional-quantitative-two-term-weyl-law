module
public import TwoTermWeylLawLean.R9Ivrii.LineField
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! ## The real isotropic prime

We work over ℝ for this step. An irreducibility proof using two coordinate-wise
derivatives works for one slope as well as in higher dimensions. It
lets us avoid a separate choice of a common generic tangent for a
finite list of real quadrics. -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace Ivrii.Formal

abbrev Pol (n : ℕ) := MvPolynomial (Vars n) ℝ
abbrev iso (n : ℕ) : Pol n := directionPoly ℝ n

variable {n : ℕ}

theorem iso_origin (n : ℕ) : eval 0 (iso n) = 1 := by
  simp [iso, directionPoly]

theorem iso_ne (n : ℕ) : iso n ≠ 0 := by
  intro he
  exact one_ne_zero ((iso_origin n).symm.trans (he ▸ map_zero (eval (0 : Vars n → ℝ))))

theorem iso_partial (i : Fin n) : pderiv (.inl i) (iso n) = 2 * X (.inl i) := by
  rw [iso, directionPoly, map_add, pderiv_one, zero_add, map_sum, Finset.sum_eq_single i]
  · rw [pderiv_pow, pderiv_X_self]
    norm_num
  · intro j _ hji
    rw [pderiv_pow, pderiv_X_of_ne (by simpa), mul_zero]
  · simp

theorem iso_second (i : Fin n) :
    pderiv (.inl i) (pderiv (.inl i) (iso n)) = 2 := by
  rw [iso_partial, ← one_add_one_eq_two, pderiv_mul, map_add, pderiv_one,
    pderiv_X_self, zero_add, zero_mul, zero_add, mul_one]

theorem small_partial {f : Pol n} (hf : f.totalDegree ≤ 1) (j : Vars n) :
    ∃ a : ℝ, pderiv j f = C a := by
  by_cases he : pderiv j f = 0
  · exact ⟨0, he.trans (map_zero _).symm⟩
  have hlt := partial_degree_lt he
  exact ⟨_, totalDegree_eq_zero_iff_eq_C.mp (by omega)⟩

theorem iso_degree (hn : 1 ≤ n) : (iso n).totalDegree = 2 := by
  apply le_antisymm
  · unfold iso directionPoly
    apply (totalDegree_add _ _).trans
    refine max_le (by simp) (totalDegree_finsetSum_le fun _ _ => ?_)
    simp
  · by_contra! h
    let i : Fin n := ⟨0,hn⟩
    obtain ⟨a, ha⟩ := small_partial (Nat.le_of_lt_succ h) (.inl i)
    have he := iso_second i
    rw [ha, pderiv_C] at he
    have he' := congrArg (eval (0 : Vars n → ℝ)) he
    rw [map_zero, map_ofNat] at he'
    exact two_ne_zero he'.symm

theorem positive_quadratic_no_split (a b s t : ℝ) (h0 : s*t = 1) (h1 : a*t+s*b = 0)
    (h2 : a*b + a*b = 2) : False := by
  have hprod : (a*t)*(s*b) = 1 := by
    rw [show a*t*(s*b) = (a*b)*(s*t) by ring, h0, mul_one]
    linarith
  rw [show s*b = -(a*t) by linarith] at hprod
  nlinarith [sq_nonneg (a*t)]

theorem iso_prime (hn : 1 ≤ n) : Prime (iso n) := by
  apply Irreducible.prime
  constructor
  · intro hu
    have hz := (isUnit_iff_totalDegree_of_isReduced.mp hu).2
    rw [iso_degree hn] at hz
    contradiction
  · intro f g he
    have hf : f ≠ 0 := fun h => iso_ne n (by rw [he, h, zero_mul])
    have hg : g ≠ 0 := fun h => iso_ne n (by rw [he, h, mul_zero])
    have hdeg := iso_degree hn
    rw [he, totalDegree_mul_of_isDomain hf hg] at hdeg
    have h0 := iso_origin n
    rw [he, map_mul] at h0
    by_cases hF : f.totalDegree = 0
    · left
      have hc := totalDegree_eq_zero_iff_eq_C.mp hF
      rw [hc, eval_C] at h0
      exact isUnit_iff_eq_C_of_isReduced.mpr ⟨_, isUnit_of_mul_isUnit_left (h0 ▸ isUnit_one), hc⟩
    by_cases hG : g.totalDegree = 0
    · right
      have hc := totalDegree_eq_zero_iff_eq_C.mp hG
      rw [hc, eval_C] at h0
      exact isUnit_iff_eq_C_of_isReduced.mpr ⟨_, isUnit_of_mul_isUnit_right (h0 ▸ isUnit_one), hc⟩
    let i : Fin n := ⟨0,hn⟩
    obtain ⟨a, ha⟩ := small_partial (show f.totalDegree ≤ 1 by omega) (.inl i)
    obtain ⟨b, hb⟩ := small_partial (show g.totalDegree ≤ 1 by omega) (.inl i)
    have h1 := iso_partial i
    rw [he, pderiv_mul, ha, hb] at h1
    have h2 := iso_second i
    rw [he, pderiv_mul, ha, hb, map_add, pderiv_mul, pderiv_mul,
      pderiv_C, pderiv_C, ha, hb, zero_mul, mul_zero, zero_add, add_zero] at h2
    exfalso
    apply positive_quadratic_no_split a b _ _ h0
    · simpa using congrArg (eval (0 : Vars n → ℝ)) h1
    · simpa only [map_add, map_mul, eval_C, map_ofNat] using
        congrArg (eval (0 : Vars n → ℝ)) h2

end Ivrii.Formal
