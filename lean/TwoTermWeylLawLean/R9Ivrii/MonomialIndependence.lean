module
public import TwoTermWeylLawLean.R9Ivrii.GraphCommutation
public import Mathlib.RingTheory.MvPolynomial.Basic

/-! ## Algebraic independence under disjoint base change -/

public section
noncomputable section
open MvPolynomial Set
namespace Ivrii.Formal

variable {I L : Type} [Field L] {K : Subfield L} {a : I → L}

theorem monomial_independence (F : Type) [Field F] [Algebra F L] (a : I → L) :
    AlgebraicIndependent F a ↔
      LinearIndependent F (fun d : I →₀ ℕ => d.prod fun i k => a i ^ k) := by
  let f := (aeval a : MvPolynomial I F →ₐ[F] L).toLinearMap
  have he : f ∘ (basisMonomials I F) =
      (fun d : I →₀ ℕ => d.prod fun i k => a i ^ k) := by
    funext d
    simp only [f,Function.comp_apply,coe_basisMonomials,AlgHom.toLinearMap_apply,
      aeval_monomial,map_one,one_mul]
  rw [← he]
  exact ⟨fun h => (basisMonomials I F).linearIndependent.map' f (LinearMap.ker_eq_bot.mpr h),
    fun h => LinearMap.injective_of_linearIndependent (basisMonomials I F).span_eq h⟩

theorem disjoint_independent {A B : IntermediateField K L} (h : A.LinearDisjoint B)
    (ha : AlgebraicIndependent K a) (hm : ∀ i, a i ∈ A) :
    AlgebraicIndependent B.toSubfield a := by
  let m (d : I →₀ ℕ) := d.prod fun i k => a i ^ k
  have hv (d) : m d ∈ A := A.toSubfield.prod_mem fun i _ => A.toSubfield.pow_mem (hm i) _
  let v (d) : A := ⟨_,hv d⟩
  have hi : LinearIndependent K v :=
    LinearIndependent.of_comp A.val.toLinearMap ((monomial_independence K a).mp ha)
  exact (monomial_independence B.toSubfield a).mpr (h.linearIndependent_left hi)

end Ivrii.Formal
