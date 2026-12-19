module
public import TwoTermWeylLawLean.R9Ivrii.Quadric
public import TwoTermWeylLawLean.R9Ivrii.Descent

/-! ## Products of tangent discriminants and the orientation class, §18.2

No independence among the discriminants is needed. Repeated factors
and an empty list of quadrics are allowed.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace Ivrii.Formal

variable {n : ℕ}

def discProd (Qs : List (Quadric n)) : Pol n := (Qs.map Quadric.disc).prod

theorem discProd_not_dvd (hn : 1 ≤ n) (Qs : List (Quadric n)) :
    ¬iso n ∣ discProd Qs := by
  induction Qs with
  | nil =>
    intro hd
    exact (iso_prime hn).not_isUnit (isUnit_of_dvd_one hd)
  | cons Q Qs ih =>
    intro hd
    exact ((iso_prime hn).dvd_or_dvd (show iso n ∣ Q.disc * discProd Qs from hd)).elim
      (Q.not_dvd hn) ih

theorem discProd_ne (hn : 1 ≤ n) (Qs : List (Quadric n)) :
    discProd Qs ≠ 0 := fun h => discProd_not_dvd hn Qs (h ▸ dvd_zero _)

theorem no_iso_multiple_square (hn : 1 ≤ n) {D : Pol n} (hd : ¬iso n ∣ D) (p : Pol n) :
    p ^ 2 ≠ iso n * D := by
  intro he
  obtain ⟨q, hq⟩ := (iso_prime hn).dvd_of_dvd_pow (show iso n ∣ p ^ 2 by rw [he]; exact dvd_mul_right _ _)
  apply hd
  refine ⟨q ^ 2, ?_⟩
  apply mul_left_cancel₀ (iso_ne n)
  rw [← he, hq, mul_pow, sq (iso n), mul_assoc]

variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem polynomial_square_of_line_square {c : Vars n → L} (hc : AlgebraicIndependent K c)
    {z : L} (hz : z ∈ IntermediateField.adjoin K (Set.range c))
    {D : MvPolynomial (Vars n) K} (he : z ^ 2 = aeval c D) :
    ∃ p : MvPolynomial (Vars n) K, p ^ 2 = D := by
  let y := hc.aevalEquivField.symm ⟨z,hz⟩
  have hy : y ^ 2 = algebraMap _ _ D := by
    apply hc.aevalEquivField.injective
    rw [map_pow, show hc.aevalEquivField y = ⟨z,hz⟩ from hc.aevalEquivField.apply_symm_apply _]
    apply Subtype.ext
    rw [hc.aevalEquivField_algebraMap_apply_coe]
    exact he
  have hi : IsIntegral (MvPolynomial (Vars n) K) (y ^ 2) := by
    rw [hy]
    exact isIntegral_algebraMap
  obtain ⟨p, hp⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := MvPolynomial (Vars n) K) (by decide : 0 < 2) hi
  refine ⟨p, ?_⟩
  apply IsFractionRing.injective (MvPolynomial (Vars n) K) (FractionRing (MvPolynomial (Vars n) K))
  rw [map_pow, hp, hy]

variable [Algebra ℝ L] {c : Vars n → L}

theorem no_real_line_square (hn : 1 ≤ n) (hc : AlgebraicIndependent ℝ c)
    {z : L} (hz : z ∈ IntermediateField.adjoin ℝ (Set.range c))
    {D : Pol n} (hd : ¬iso n ∣ D) :
    z ^ 2 ≠ aeval c (iso n) * aeval c D := by
  intro he
  obtain ⟨p, hp⟩ := polynomial_square_of_line_square hc hz (D := iso n * D) (by rw [map_mul, he])
  exact no_iso_multiple_square hn hd p hp

theorem iso_eval (c : Vars n → L) :
    aeval c (iso n) = 1 + ∑ i : Fin n, c (.inl i) ^ 2 := by
  simp [iso, directionPoly]

theorem discProd_eval_ne (hn : 1 ≤ n) (hc : AlgebraicIndependent ℝ c)
    (Qs : List (Quadric n)) : aeval c (discProd Qs) ≠ (0 : L) := by
  intro he
  exact discProd_ne hn Qs (hc (he.trans (map_zero _).symm))

theorem real_orientation_not_spanned (hn : 1 ≤ n) (hc : AlgebraicIndependent ℝ c)
    {z : L} (hz : z ∈ IntermediateField.adjoin ℝ (Set.range c))
    (Qs : List (Quadric n)) :
    z ^ 2 ≠ (1 + ∑ i : Fin n, c (.inl i) ^ 2) * aeval c (discProd Qs) := by
  rw [← iso_eval]
  exact no_real_line_square hn hc hz (discProd_not_dvd hn Qs)

end Ivrii.Formal
