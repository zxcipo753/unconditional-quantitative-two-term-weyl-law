module
public import TwoTermWeylLawLean.R9Ivrii.MonomialIndependence
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! ## Parameter counting after rational and algebraic adjunctions -/

public section
noncomputable section
open Set
namespace Ivrii.Formal

variable {L : Type} [Field L] {K F : Subfield L} {x : L} {n m : ℕ}

theorem algebraic_mono (h : F ≤ K) (hx : IsAlgebraic F x) : IsAlgebraic K x := by
  let _ : Algebra F K := (Subfield.inclusion h).toAlgebra
  let _ : IsScalarTower F K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact hx.tower_top K

theorem algebraic_in_field {E : IntermediateField K L} [FiniteDimensional K E]
    (h : x ∈ E) : IsAlgebraic K x :=
  IsAlgebraic.algHom E.val (Algebra.IsAlgebraic.isAlgebraic (⟨_,h⟩ : E))

theorem algebraic_over_generators {S : Set L} (h : IsAlgebraic (generated K S) x) :
    IsAlgebraic (Algebra.adjoin K S) x := by
  let A := Algebra.adjoin K S
  let E := IntermediateField.adjoin K S
  let _ : Algebra A E := (Subalgebra.inclusion
    (IntermediateField.algebra_adjoin_le_adjoin K S)).toRingHom.toAlgebra
  let _ : IsScalarTower A E L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let _ : Algebra.IsAlgebraic A E := by
    constructor
    intro z
    apply (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom A E L)
      (IsScalarTower.toAlgHom A E L).injective).mp
    change IsAlgebraic A (z : L)
    obtain ⟨u,hu,v,hv,he⟩ := IntermediateField.mem_adjoin_iff_div.mp z.2
    have ha : IsAlgebraic A u := isAlgebraic_algebraMap (A := L) (⟨_,hu⟩ : A)
    have hb : IsAlgebraic A v := isAlgebraic_algebraMap (A := L) (⟨_,hv⟩ : A)
    rw [he,div_eq_mul_inv]
    exact ha.mul hb.inv
  change IsAlgebraic E x at h
  exact h.restrictScalars A

theorem parameter_count {a : Fin n → L} {b : Fin m → L}
    (ha : AlgebraicIndependent K a)
    (hb : ∀ i, IsAlgebraic (generated K (range b)) (a i)) : n ≤ m := by
  let M := AlgebraicIndependent.matroid K L
  have hi : M.Indep (range a) := AlgebraicIndependent.matroid_indep_iff.mpr ha.coe_range
  have hl : range a ⊆ M.closure (range b) := by
    unfold M
    rw [AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨i,rfl⟩
    exact (Subalgebra.mem_algebraicClosure _ _).mpr (algebraic_over_generators (hb i))
  have hk := hi.cardinalMk_le_cRk_of_subset hl
  rw [M.cRk_closure] at hk
  have ht := hk.trans ((M.cRk_le_cardinalMk _).trans (Cardinal.mk_range_le (f := b)))
  rw [Cardinal.mk_range_eq a ha.injective,Cardinal.mk_fin,Cardinal.mk_fin] at ht
  exact_mod_cast ht

end Ivrii.Formal
