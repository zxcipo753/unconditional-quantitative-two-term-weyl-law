module
public import TwoTermWeylLawLean.R9Ivrii.DiscProduct
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! ## Descent of a complex square of a real polynomial

The square root is either real or purely imaginary. This lets the
single real prime test work even when it splits over ℂ, as it does for
planar billiards. -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace Ivrii.Formal

variable {n : ℕ}

abbrev complexify (n : ℕ) := MvPolynomial.map (σ := Vars n) Complex.ofRealHom

theorem complex_parts (p : MvPolynomial (Vars n) ℂ) :
    ∃ u v : Pol n, p = complexify n u + C Complex.I * complexify n v := by
  induction p using MvPolynomial.induction_on with
  | C z =>
    refine ⟨C z.re, C z.im, ?_⟩
    rw [complexify, map_C, map_C, Complex.ofRealHom_eq_coe, Complex.ofRealHom_eq_coe,
      mul_comm, ← map_mul, ← map_add, Complex.re_add_im]
  | add p q hp hq =>
    obtain ⟨a,b,ha⟩ := hp
    obtain ⟨c,d,hc⟩ := hq
    refine ⟨a+c,b+d,?_⟩
    rw [ha,hc,map_add,map_add]
    ring
  | mul_X p i hp =>
    obtain ⟨a,b,ha⟩ := hp
    refine ⟨a * X i,b * X i,?_⟩
    rw [ha, map_mul, map_mul, complexify, map_X]
    ring

theorem parts_unique {a b d : Pol n}
    (h : complexify n a + C Complex.I * complexify n b = complexify n d) :
    a = d ∧ b = 0 := by
  constructor
  · ext m
    have he := congrArg (fun p : MvPolynomial (Vars n) ℂ => (p.coeff m).re) h
    simpa [complexify, coeff_C_mul, coeff_map] using he
  · ext m
    have he := congrArg (fun p : MvPolynomial (Vars n) ℂ => (p.coeff m).im) h
    simpa [complexify, coeff_C_mul, coeff_map] using he

theorem complex_square_descends {p : MvPolynomial (Vars n) ℂ} {d : Pol n}
    (he : p ^ 2 = complexify n d) :
    ∃ f : Pol n, f ^ 2 = d ∨ f ^ 2 = -d := by
  obtain ⟨a,b,hp⟩ := complex_parts p
  have hi : (C Complex.I : MvPolynomial (Vars n) ℂ) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have ht : complexify n (a ^ 2 - b ^ 2) + C Complex.I * complexify n (2*a*b) =
      complexify n d := by
    rw [← he, hp, map_sub, map_pow, map_pow, map_mul, map_mul, map_ofNat]
    linear_combination -(complexify n b)^2 * hi
  obtain ⟨hd,hz⟩ := parts_unique ht
  rcases mul_eq_zero.mp hz with ha | hb
  · have h0 := (mul_eq_zero.mp ha).resolve_left two_ne_zero
    exact ⟨b,Or.inr (by rw [← hd, h0]; ring)⟩
  · exact ⟨a,Or.inl (by rw [← hd, hb]; ring)⟩

theorem no_complex_iso_square (hn : 1 ≤ n) {D : Pol n} (hd : ¬iso n ∣ D)
    (p : MvPolynomial (Vars n) ℂ) : p ^ 2 ≠ complexify n (iso n * D) := by
  intro he
  obtain ⟨f,hf|hf⟩ := complex_square_descends he
  · exact no_iso_multiple_square hn hd f hf
  · rw [← mul_neg] at hf
    exact no_iso_multiple_square hn (D := -D) (by simpa) f hf

variable {L : Type} [Field L] [Algebra ℂ L] [Algebra ℝ L] [IsScalarTower ℝ ℂ L]

theorem eval_complexify (c : Vars n → L) (D : Pol n) :
    aeval c (complexify n D) = aeval c D := by
  rw [complexify, aeval_eq_eval₂Hom, eval₂Hom_map_hom, aeval_eq_eval₂Hom]
  change eval₂Hom ((algebraMap ℂ L).comp (algebraMap ℝ ℂ)) c D = _
  rw [← IsScalarTower.algebraMap_eq ℝ ℂ L]

theorem complex_orientation_not_spanned (hn : 1 ≤ n) {c : Vars n → L}
    (hc : AlgebraicIndependent ℂ c) {z : L}
    (hz : z ∈ IntermediateField.adjoin ℂ (Set.range c)) (Qs : List (Quadric n)) :
    z ^ 2 ≠ (1 + ∑ i : Fin n, c (.inl i) ^ 2) * aeval c (discProd Qs) := by
  intro he
  obtain ⟨p,hp⟩ := polynomial_square_of_line_square hc hz
    (D := complexify n (iso n * discProd Qs)) (by rw [eval_complexify, map_mul, iso_eval, he])
  exact no_complex_iso_square hn (discProd_not_dvd hn Qs) p hp

end Ivrii.Formal
