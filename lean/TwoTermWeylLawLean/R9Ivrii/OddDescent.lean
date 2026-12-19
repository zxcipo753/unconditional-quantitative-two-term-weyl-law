module
public import TwoTermWeylLawLean.R9Ivrii.AlgebraicStep
public import Mathlib.RingTheory.Norm.Defs
import Mathlib.Tactic.Ring

/-! ## Square-class descent along an odd-degree algebraic step -/

public section
noncomputable section
open Module
namespace Ivrii.Formal

variable {K L : Type} [Field K] [Field L]

theorem odd_square_descends [Algebra K L] [FiniteDimensional K L]
    (h : Odd (finrank K L)) {a : K} {y : L} (he : y^2 = algebraMap K L a) :
    ∃ b : K, b^2 = a := by
  by_cases ha : a = 0
  · exact ⟨0,by rw [ha]; simp⟩
  obtain ⟨m,hm⟩ := h
  have hn := congrArg (Algebra.norm K) he
  rw [map_pow,Algebra.norm_algebraMap,hm] at hn
  refine ⟨Algebra.norm K y / a^m,?_⟩
  rw [div_pow,hn,div_eq_iff (pow_ne_zero _ (pow_ne_zero _ ha)),
    ← pow_mul,pow_succ,Nat.mul_comm 2 m,mul_comm]

theorem odd_preserves {F : Subfield L} {z : L}
    (ha : IsAlgebraic F z) (ho : Odd (minpoly F z).natDegree) :
    PreservesSquares F (IntermediateField.adjoin F ({z} : Set L)).toSubfield := by
  let E := IntermediateField.adjoin F ({z} : Set L)
  let _ : FiniteDimensional F E := IntermediateField.adjoin.finiteDimensional ha.isIntegral
  have hh : Odd (finrank F E) := by
    rw [show finrank F E = _ from IntermediateField.adjoin.finrank ha.isIntegral]
    exact ho
  refine ⟨fun x hx => E.algebraMap_mem ⟨x,hx⟩,fun y hy hs => ?_⟩
  have he : (⟨y,hy⟩ : E)^2 = algebraMap F E (⟨_,hs⟩ : F) := by
    apply Subtype.ext
    rfl
  obtain ⟨b,hb⟩ := odd_square_descends hh he
  have ht : y^2 = (b : L)^2 := congrArg Subtype.val hb.symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with h|h
  · rw [h]; exact b.2
  · rw [h]; exact F.neg_mem b.2

end Ivrii.Formal
