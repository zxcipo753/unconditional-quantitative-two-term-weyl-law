module
public import TwoTermWeylLawLean.R9Ivrii.DirectionConstants
public import TwoTermWeylLawLean.R9Ivrii.MarkedField

/-! ## The direction class over the field of a pencil of lines -/

@[expose] public section
noncomputable section
namespace Ivrii.Formal

variable {n : ℕ} {K L : Type} [Field K] [CharZero K]

def slopePolynomial (K : Type) [Field K] (n : ℕ) : MvPolynomial (Fin n) K :=
  1 + ∑ i : Fin n, MvPolynomial.X i ^ 2

theorem slopePolynomial_nonsquare (hn : 1 ≤ n) (f : MvPolynomial (Fin n) K) :
    f ^ 2 ≠ slopePolynomial K n := by
  intro he
  let i : Fin n := ⟨0,hn⟩
  let v : Fin n → Polynomial K := Pi.single i Polynomial.X
  have hv : MvPolynomial.aeval v (slopePolynomial K n) = 1 + Polynomial.X ^ 2 := by
    rw [slopePolynomial, map_add, map_one, map_sum, Finset.sum_eq_single i]
    · simp [v]
    · intro j _ hj
      rw [map_pow, MvPolynomial.aeval_X, show v j = 0 from Pi.single_eq_of_ne hj _]
      exact zero_pow (by decide)
    · simp
  exact no_polynomial_square (MvPolynomial.aeval v f) (by rw [← map_pow, he, hv])

theorem fraction_slopes_nonsquare (hn : 1 ≤ n) (y : FractionRing (MvPolynomial (Fin n) K)) :
    y ^ 2 ≠ algebraMap _ _ (slopePolynomial K n) := by
  intro he
  have hi : IsIntegral (MvPolynomial (Fin n) K) (y ^ 2) := by
    rw [he]
    exact isIntegral_algebraMap
  obtain ⟨p, hp⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := MvPolynomial (Fin n) K) (by decide : 0 < 2) hi
  apply slopePolynomial_nonsquare hn p
  apply IsFractionRing.injective (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
  rw [map_pow, hp, he]

variable [Field L] [Algebra K L]

theorem slope_nonsquare {c : Fin n → L} (hn : 1 ≤ n) (hc : AlgebraicIndependent K c)
    {z : L} (hz : z ∈ IntermediateField.adjoin K (Set.range c)) :
    z ^ 2 ≠ 1 + ∑ i : Fin n, c i ^ 2 := by
  intro he
  let y := hc.aevalEquivField.symm ⟨z,hz⟩
  apply fraction_slopes_nonsquare hn y
  apply hc.aevalEquivField.injective
  rw [map_pow, show hc.aevalEquivField y = ⟨z,hz⟩ from hc.aevalEquivField.apply_symm_apply _]
  apply Subtype.ext
  rw [hc.aevalEquivField_algebraMap_apply_coe, slopePolynomial, map_add, map_one, map_sum]
  change z ^ 2 = _
  simp only [map_pow, MvPolynomial.aeval_X, he]

end Ivrii.Formal
