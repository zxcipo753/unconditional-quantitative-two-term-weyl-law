module
public import TwoTermWeylLawLean.R9Ivrii.DifferentialFrame
public import Mathlib.FieldTheory.Separable
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Tactic.Ring

/-! ## Stability of simple algebraic extensions in characteristic zero -/

public section
noncomputable section
open Polynomial
namespace Ivrii.Formal

variable {L I : Type} [Field L] {D : I → Derivation ℤ L L} {F : Subfield L}

theorem generated_eval_mem (F : Subfield L) (y : L) (p : Polynomial F) :
    aeval y p ∈ IntermediateField.adjoin F ({y} : Set L) := by
  let E := IntermediateField.adjoin F ({y} : Set L)
  have hy : y ∈ E := IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact E.add_mem hp hq
  | monomial m a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,aeval_C,map_pow,aeval_X]
    exact E.mul_mem (E.algebraMap_mem _) (E.toSubfield.pow_mem hy _)

theorem DiffClosed.eval_difference (h : DiffClosed D F) (i : I) (y : L) (p : Polynomial F) :
    D i (aeval y p) - aeval y (derivative p) * D i y ∈
      IntermediateField.adjoin F ({y} : Set L) := by
  let E := IntermediateField.adjoin F ({y} : Set L)
  have hy : y ∈ E := IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add,map_add,map_add,map_add,add_mul,add_sub_add_comm]
    exact E.add_mem hp hq
  | monomial m a =>
    rw [← C_mul_X_pow_eq_monomial,derivative_C_mul_X_pow,map_mul,map_pow,aeval_X,
      aeval_C,Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,smul_eq_mul,
      nsmul_eq_mul,smul_eq_mul,map_mul,map_pow,aeval_X,aeval_C,map_mul,map_natCast]
    have hd : D i (algebraMap F L a) ∈ E :=
      E.algebraMap_mem ⟨_,h i a a.2⟩
    convert E.mul_mem (E.toSubfield.pow_mem hy m) hd using 1
    ring

theorem DiffClosed.algebraic [CharZero L] (h : DiffClosed D F) {y : L}
    (hy : IsAlgebraic F y) :
    DiffClosed D (IntermediateField.adjoin F ({y} : Set L)).toSubfield := by
  let E := IntermediateField.adjoin F ({y} : Set L)
  apply diffClosed_adjoin
  · intro i r
    exact E.algebraMap_mem ⟨_,h i r r.2⟩
  intro i z hz
  have heq : z = y := Set.mem_singleton_iff.mp hz
  subst z
  let p := minpoly F y
  have h0 : aeval y p = 0 := minpoly.aeval _ _
  have hd := (minpoly.irreducible hy.isIntegral).separable.aeval_derivative_ne_zero h0
  have hm := h.eval_difference i y p
  rw [h0,map_zero,zero_sub] at hm
  have he := E.div_mem (E.neg_mem hm) (generated_eval_mem F y (derivative p))
  rw [neg_neg,mul_div_cancel_left₀ _ hd] at he
  exact he

end Ivrii.Formal
