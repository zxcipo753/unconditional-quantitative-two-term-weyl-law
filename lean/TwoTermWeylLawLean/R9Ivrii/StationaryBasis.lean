module
public import TwoTermWeylLawLean.R9Ivrii.DegreeWord
public import TwoTermWeylLawLean.R9Ivrii.RationalIntegrals

/-! ## Independent parameters for a field of individual jets

A transcendence basis of the constants over the position remains free
over the larger field of the marked prefix and one new height whenever
the only constants there are position functions. -/

public section
noncomputable section
open Set
namespace Ivrii.Formal.NullArc

variable {I J L : Type} [Field L] {M F : Subfield L} {D : I → Derivation ℤ L L}

theorem basis_in_set (F : Subfield L) (s : Set L) :
    ∃ t : Set L, t ⊆ s ∧ AlgebraicIndependent F (Subtype.val : t → L) ∧
      ∀ x ∈ s, IsAlgebraic (generated F t) x := by
  obtain ⟨t,_,h⟩ := exists_maximal_algebraicIndependent (R := F) ∅ s
    (empty_subset s) algebraicIndependent_empty
  refine ⟨t,h.prop.2,h.prop.1,fun x hx => ?_⟩
  by_contra hh
  have ht : Transcendental (Algebra.adjoin F (id '' t)) (id x) := by
    rw [image_id]
    exact fun h' => hh (algebraic_adjoin_iff.mp h')
  have hm := h.le_of_ge ⟨h.prop.1.insert ht,insert_subset hx h.prop.2⟩ (subset_insert x t)
  exact hh (isAlgebraic_algebraMap (A := L)
    (⟨x,generated_mem F (hm (mem_insert x t))⟩ : generated F t))

theorem independent_stationary {v : J → L} (hv : AlgebraicIndependent F v)
    (hc : ∀ j, v j ∈ stationary D) (hm : DiffClosed D M)
    (h0 : M ⊓ stationary D ≤ F) : AlgebraicIndependent M v := by
  apply (monomial_independence M v).mpr
  refine independent_constants ((monomial_independence F v).mp hv) hm ?_
    (fun _ h1 h2 => h0 ⟨h1,h2⟩)
  intro d
  change d.prod (fun i k => v i ^ k) ∈ stationary D
  exact (stationary D).prod_mem fun i _ => (stationary D).pow_mem (hc i) _

theorem stationary_parameters (hm : DiffClosed D M) (h0 : M ⊓ stationary D ≤ F) :
    ∃ t : Set L, AlgebraicIndependent M (Subtype.val : t → L) ∧
      ∀ x ∈ stationary D, IsAlgebraic (generated F t) x := by
  obtain ⟨t,ht,hi,hg⟩ := basis_in_set F (stationary D)
  exact ⟨t,independent_stationary hi (fun i => ht i.2) hm h0,hg⟩

theorem independent_height_parameters {y : L} (hy : Transcendental F y) {v : J → L}
    (hv : AlgebraicIndependent (insertRoot F y) v) :
    AlgebraicIndependent F (Sum.elim v (fun _ : Unit => y)) := by
  let G := insertRoot F y
  let _ : Algebra F G := ((algebraMap F L).codRestrict G
    (fun x => le_insertRoot F y x.2)).toAlgebra
  let _ : IsScalarTower F G L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hi : AlgebraicIndependent F (fun _ : Unit => y) :=
    algebraicIndependent_unique_type_iff.mpr hy
  exact hi.sumElim_of_tower (S := G) (range_subset_iff.mpr fun _ =>
    ⟨⟨y,root_mem F y⟩,rfl⟩) hv

end Ivrii.Formal.NullArc
