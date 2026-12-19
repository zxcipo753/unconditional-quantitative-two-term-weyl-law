module
public import TwoTermWeylLawLean.R9Ivrii.NullCoordinates

/-! ## A generic isotropic direction avoids every real linear hyperplane

Eliminating a slope with nonzero coefficient gives a polynomial in the
remaining free slopes. Its constant term would make minus one a square
in the coefficient field. This also works with just one slope. -/

public section
noncomputable section
open MvPolynomial
namespace Ivrii.Formal.NullArc

variable {n : ℕ} {F K : Type} [Field F] [Field K] [Algebra F K] {a : Fin n → K}

theorem linear_test (h : cone a = 0) (hs : ∀ r, AlgebraicIndependent F (others r a))
    (hr : ∀ x : F, x ^ 2 ≠ -1) (c : F) (d : Fin n → F)
    (hl : algebraMap F K c + ∑ i, algebraMap F K (d i) * a i = 0) :
    c = 0 ∧ ∀ i, d i = 0 := by
  have hd : ∀ r, d r = 0 := by
    intro r
    by_contra hn
    let p : MvPolynomial (Others r) F :=
      (C c + ∑ i : Others r, C (d i.val) * X i) ^ 2 +
      C (d r) ^ 2 * (1 + ∑ i : Others r, X i ^ 2)
    have hp : p = 0 := by
      apply algebraicIndependent_iff.mp (hs r)
      simp only [p,map_add,map_mul,map_pow,map_sum,aeval_X,aeval_C,map_one,others]
      rw [split r] at hl
      have he : algebraMap F K c + ∑ i : Others r, algebraMap F K (d i.val) * a i.val =
          -(algebraMap F K (d r) * a r) := by linear_combination hl
      rw [he,neg_sq,mul_pow,last_sq h r,mul_neg,neg_add_cancel]
    have ht := congrArg (eval (fun _ => (0 : F))) hp
    simp [p] at ht
    apply hr (c / d r)
    rw [div_pow,div_eq_iff (pow_ne_zero 2 hn)]
    linear_combination ht
  refine ⟨?_,hd⟩
  simpa [hd] using hl

theorem Generic.nonzero [Algebra ℝ K] {b : Fin n → K} (h : Generic a b) (i : Fin n) :
    a i ≠ 0 := by
  intro he
  have hs (r : Fin n) : AlgebraicIndependent ℝ (others r a) :=
    (h.free r).comp Sum.inl Sum.inl_injective
  have hh := linear_test h.null hs (fun x : ℝ => by nlinarith [sq_nonneg x])
    0 (Pi.single i 1) (by simp [Pi.single_apply,he])
  simpa using hh.2 i

end Ivrii.Formal.NullArc
