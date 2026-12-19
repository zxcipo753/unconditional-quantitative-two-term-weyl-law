module
public import TwoTermWeylLawLean.R9Ivrii.EvenInterior
public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.RingTheory.Polynomial.IsIntegral
public import Mathlib.FieldTheory.PrimitiveElement

/-! ## Relative algebraic closedness and disjointness from finite extensions

The coefficients of the new minimal polynomial are integral over the
ground field. Relative algebraic closedness therefore preserves its
degree. A primitive power basis stays independent. -/

public section
noncomputable section
open Polynomial IntermediateField
namespace Ivrii.Formal

variable {F E L : Type*} [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra F L] [Algebra E L] [IsScalarTower F E L]

theorem degree_preserved (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Algebra F L] [Algebra E L] [IsScalarTower F E L] [IsIntegrallyClosedIn F E]
    {x : L} (h : IsIntegral F x) :
    (minpoly F x).natDegree ≤ (minpoly E x).natDegree := by
  have hd := minpoly.dvd_map_of_isScalarTower F E x
  have hE : IsIntegral E x := h.tower_top
  have hm := minpoly.monic hE
  have hl : minpoly E x ∈ lifts (algebraMap F E) := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro i
    exact IsIntegrallyClosedIn.isIntegral_iff.mp
      (Polynomial.isIntegral_coeff_of_dvd _ _ (minpoly.monic h) hm hd i)
  obtain ⟨p,hp,hn,hm'⟩ := lifts_and_natDegree_eq_and_monic hl hm
  have he : aeval x p = 0 := by rw [← aeval_map_algebraMap E,hp,minpoly.aeval]
  exact (natDegree_le_natDegree (minpoly.min F x hm' he)).trans hn.le

theorem finite_disjoint [CharZero F] (A : IntermediateField F L)
    [FiniteDimensional F A] (E : Type*) [Field E] [Algebra F E] [Algebra E L]
    [IsScalarTower F E L] [IsIntegrallyClosedIn F E] : A.LinearDisjoint E := by
  let p := Field.powerBasisOfFiniteOfSeparable F A
  let x := A.val p.gen
  have h : IsIntegral F x := (IsIntegral.of_finite F p.gen).map A.val
  have hd : p.dim ≤ (minpoly E x).natDegree := by
    rw [← p.natDegree_minpoly,← minpoly.algHom_eq A.val A.val.injective]
    exact degree_preserved F E h
  apply IntermediateField.LinearDisjoint.of_basis_left p.basis
  have he : (A.val ∘ p.basis) = (fun i : Fin (minpoly E x).natDegree => x ^ (i : ℕ)) ∘
      Fin.castLE hd := by
    funext i
    rw [Function.comp_apply,p.basis_eq_pow,map_pow]
    rfl
  rw [he]
  exact (linearIndependent_pow (K := E) x).comp _ (Fin.castLE_injective hd)

end Ivrii.Formal
