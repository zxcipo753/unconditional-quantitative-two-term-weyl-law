module
public import TwoTermWeylLawLean.R9Ivrii.ExtensionConstants

/-! ## Derivatives of elements algebraic over a stable subfield -/

public section
noncomputable section
open Polynomial Set
namespace Ivrii.Formal

theorem derivative_over_field {K M : Type} [Field K] [CharZero K] [Field M] [Algebra K M]
    [Differential K] [Differential M] [DifferentialAlgebra K M]
    {z : M} (hz : IsAlgebraic K z) : IsAlgebraic K (Differential.deriv z) := by
  let p := minpoly K z
  have h0 : aeval z p = 0 := minpoly.aeval _ _
  have hs := (minpoly.irreducible hz.isIntegral).separable.aeval_derivative_ne_zero h0
  have h := Differential.deriv_aeval_eq z p
  rw [h0,map_zero] at h
  have he : Differential.deriv z =
      -(aeval z (Differential.mapCoeffs p)) / aeval z (derivative p) :=
    (eq_div_iff hs).mpr ((mul_comm _ _).trans (eq_neg_of_add_eq_zero_right h.symm))
  rw [he]
  let T := IntermediateField.adjoin K ({z} : Set M)
  let _ : FiniteDimensional K T := IntermediateField.adjoin.finiteDimensional hz.isIntegral
  have ha (f : K[X]) : IsAlgebraic K (aeval z f) := by
    have hm : aeval z f ∈ T := by
      induction f using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add]; exact T.add_mem hp hq
      | monomial m a =>
        rw [← C_mul_X_pow_eq_monomial,map_mul,aeval_C,map_pow,aeval_X]
        exact T.mul_mem (T.algebraMap_mem _) (T.toSubfield.pow_mem
          (IntermediateField.mem_adjoin_simple_self K z) _)
    exact IsAlgebraic.algHom T.val (Algebra.IsAlgebraic.isAlgebraic (⟨_,hm⟩ : T))
  rw [div_eq_mul_inv]
  exact (ha _).neg.mul (ha _).inv

variable {L : Type} [Field L] [CharZero L] {H : Subfield L}
    {d : Derivation ℤ L L} {w : Derivation ℤ (AlgebraicClosure L) (AlgebraicClosure L)}

theorem algebraic_derivative (hd : ∀ x ∈ H, d x ∈ H)
    (hw : ∀ x, w (algebraMap L (AlgebraicClosure L) x) =
      algebraMap L (AlgebraicClosure L) (d x))
    {z : AlgebraicClosure L} (hz : IsAlgebraic H z) : IsAlgebraic H (w z) := by
  obtain ⟨δ,hδ⟩ := restrict_derivation d hd
  let _ : Differential H := ⟨δ⟩
  let _ : Differential (AlgebraicClosure L) := ⟨w⟩
  let _ : DifferentialAlgebra H (AlgebraicClosure L) := ⟨fun x =>
    (hw x.val).trans (congrArg (algebraMap L (AlgebraicClosure L)) (hδ x).symm)⟩
  exact derivative_over_field hz

end Ivrii.Formal
