module
public import TwoTermWeylLawLean.R9Ivrii.Independence
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.Ring

/-! ## The direction class on the rational field of a line (§18.2)

A putative rational square root is integral over the polynomial ring.
After clearing that obstruction by integral closedness, restriction to a
single variable is legitimate, even if the original denominator vanished
on that slice. This proof works also after complexifying the constants.
-/

@[expose] public section
noncomputable section
namespace Ivrii.Formal

variable {n : ℕ} {K L : Type} [Field K] [CharZero K]

open Polynomial in
theorem no_polynomial_square (f : Polynomial K) : f ^ 2 ≠ 1 + X ^ 2 := by
  intro he
  have hu : IsUnit ((f + X) * (f - X)) := by
    rw [← sq_sub_sq, he, add_sub_cancel_right]
    exact isUnit_one
  obtain ⟨a, _, ha⟩ := Polynomial.isUnit_iff.mp (isUnit_of_mul_isUnit_left hu)
  obtain ⟨b, _, hb⟩ := Polynomial.isUnit_iff.mp (isUnit_of_mul_isUnit_right hu)
  have hd : C a - C b = X + (X : Polynomial K) := by rw [ha, hb]; ring
  have hc := congrArg (fun p : Polynomial K => p.coeff 1) hd
  simp only [coeff_sub, coeff_C, one_ne_zero, ↓reduceIte, sub_zero, coeff_add, coeff_X_one,
    one_add_one_eq_two] at hc
  exact two_ne_zero hc.symm

def directionPoly (K : Type) [Field K] (n : ℕ) : MvPolynomial (Vars n) K :=
  1 + ∑ i : Fin n, MvPolynomial.X (.inl i) ^ 2

theorem directionPoly_nonsquare (hn : 1 ≤ n) (f : MvPolynomial (Vars n) K) :
    f ^ 2 ≠ directionPoly K n := by
  intro he
  let i : Fin n := ⟨0,hn⟩
  let v : Vars n → Polynomial K := Pi.single (.inl i) Polynomial.X
  have hv : MvPolynomial.aeval v (directionPoly K n) = 1 + Polynomial.X ^ 2 := by
    rw [directionPoly, map_add, map_one, map_sum, Finset.sum_eq_single i]
    · simp [v]
    · intro j _ hj
      have hji : (Sum.inl j : Vars n) ≠ .inl i := by simpa
      rw [map_pow, MvPolynomial.aeval_X, show v (.inl j) = 0 from Pi.single_eq_of_ne hji _]
      exact zero_pow (by decide)
    · simp
  exact no_polynomial_square (MvPolynomial.aeval v f) (by rw [← map_pow, he, hv])

theorem rational_nonsquare (hn : 1 ≤ n) (y : FractionRing (MvPolynomial (Vars n) K)) :
    y ^ 2 ≠ algebraMap _ _ (directionPoly K n) := by
  intro he
  have hi : IsIntegral (MvPolynomial (Vars n) K) (y ^ 2) := by
    rw [he]
    exact isIntegral_algebraMap
  obtain ⟨p, hp⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := MvPolynomial (Vars n) K) (by decide : 0 < 2) hi
  apply directionPoly_nonsquare hn p
  apply IsFractionRing.injective (MvPolynomial (Vars n) K) (FractionRing (MvPolynomial (Vars n) K))
  rw [map_pow, hp, he]

variable [Field L] [Algebra K L]

theorem line_nonsquare {c : Vars n → L} (hn : 1 ≤ n) (hc : AlgebraicIndependent K c)
    {z : L} (hz : z ∈ IntermediateField.adjoin K (Set.range c)) :
    z ^ 2 ≠ 1 + ∑ i : Fin n, c (.inl i) ^ 2 := by
  intro he
  let y := hc.aevalEquivField.symm ⟨z,hz⟩
  apply rational_nonsquare hn y
  apply hc.aevalEquivField.injective
  rw [map_pow, show hc.aevalEquivField y = ⟨z,hz⟩ from hc.aevalEquivField.apply_symm_apply _]
  apply Subtype.ext
  rw [hc.aevalEquivField_algebraMap_apply_coe, directionPoly, map_add, map_one, map_sum]
  change z ^ 2 = _
  simp only [map_pow, MvPolynomial.aeval_X, he]

end Ivrii.Formal
