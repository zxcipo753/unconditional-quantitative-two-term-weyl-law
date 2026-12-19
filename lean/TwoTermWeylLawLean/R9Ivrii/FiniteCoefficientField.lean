module
public import TwoTermWeylLawLean.R9Ivrii.ConjugatePencil

/-! ## A polynomial relation uses only finitely many marked coordinates -/

public section
noncomputable section
open Polynomial Set
namespace Ivrii.Formal

variable {L : Type} [Field L] {E : Subfield L} {S : Set L}
    {z : AlgebraicClosure L}

theorem finite_coefficient_field (hz : IsAlgebraic (generated E S) z) :
    ∃ U : Set L, U.Finite ∧ U ⊆ S ∧ IsAlgebraic (generated E U) z := by
  classical
  let B := generated E S
  let p := minpoly B z
  have h (i : ℕ) : ∃ T : Finset L, (T : Set L) ⊆ S ∧
      ((p.coeff i : B) : L) ∈ generated E T :=
    IntermediateField.exists_finset_of_mem_adjoin (p.coeff i).2
  choose T ht hm using h
  let U := p.support.biUnion T
  have hu : (U : Set L) ⊆ S := by
    intro x hx
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
    exact ht i hi
  let F := generated E U
  have hle : F ≤ B := generated_le (le_generated E S) (fun _ hx => generated_mem _ (hu hx))
  let j := Subfield.inclusion hle
  have hl : p ∈ lifts j := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro i
    by_cases hi : i ∈ p.support
    · have htf : generated E (T i) ≤ F := generated_le (le_generated E U)
        (fun _ hx => generated_mem E (Finset.mem_biUnion.mpr ⟨i,hi,hx⟩))
      exact ⟨⟨_,htf (hm i)⟩,rfl⟩
    · exact ⟨0,(map_zero j).trans (notMem_support_iff.mp hi).symm⟩
  obtain ⟨q,hq⟩ := hl
  change q.map j = p at hq
  refine ⟨U,Finset.finite_toSet _,hu,q,fun h0 => minpoly.ne_zero hz.isIntegral ?_,?_⟩
  · change p = 0
    rw [← hq,h0,Polynomial.map_zero]
  · have hp : aeval z p = 0 := minpoly.aeval _ _
    rw [← hq,aeval_def,eval₂_map] at hp
    exact hp

end Ivrii.Formal
