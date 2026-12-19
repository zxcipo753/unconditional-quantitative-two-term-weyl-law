module
public import TwoTermWeylLawLean.R9Ivrii.FirstPairReduction

/-! ## Exchanging a finite system of independent parameters -/

public section
noncomputable section
open Set Cardinal
namespace Ivrii.Formal

variable {I J L : Type} [Field L] {K : Type} [Field K] [Algebra K L]
    {a : I → L} {b : J → L}

theorem independent_exchange [Fintype I] [Fintype J] (h : AlgebraicIndependent K a)
    (hc : Fintype.card I = Fintype.card J)
    (he : range a ⊆ (AlgebraicIndependent.matroid K L).closure (range b)) :
    AlgebraicIndependent K b ∧ (AlgebraicIndependent.matroid K L).closure (range a) =
      (AlgebraicIndependent.matroid K L).closure (range b) := by
  classical
  let M := AlgebraicIndependent.matroid K L
  have ha : M.Indep (range a) := AlgebraicIndependent.matroid_indep_iff.mpr h.coe_range
  have hi : #(range a) = #J := by rw [mk_range_eq _ h.injective,mk_fintype,mk_fintype,hc]
  have hb : #(range b) ≤ #(range a) := mk_range_le.trans_eq hi.symm
  have hle : #(range a) ≤ M.cRk (range b) := by
    rw [← M.cRk_closure]
    exact ha.cardinalMk_le_cRk_of_subset he
  have hcard := le_antisymm hb (hle.trans (M.cRk_le_cardinalMk _))
  have hinj : Function.Injective b := by
    have hh := hcard.trans hi
    rw [mk_fintype,mk_fintype] at hh
    exact rangeFactorization_injective.mp
      ((Fintype.bijective_iff_surjective_and_card _).mpr
        ⟨rangeFactorization_surjective,Nat.cast_injective hh.symm⟩).1
  constructor
  · obtain ⟨T,hT⟩ := M.exists_isBasis (range b) (by simp [M])
    have hle' : #(range b) ≤ #T := by
      refine hb.trans (hle.trans ?_)
      rw [← M.cRk_closure,← hT.closure_eq_closure,M.cRk_closure]
      exact M.cRk_le_cardinalMk _
    have ht := ((finite_range b).subset hT.subset).eq_of_subset_of_encard_le
      hT.subset (Cardinal.toENat.monotone' hle')
    subst T
    exact (algebraicIndependent_subtype_range hinj).mp
      (AlgebraicIndependent.matroid_indep_iff.mp hT.indep)
  · obtain ⟨T,hT,hT'⟩ := ha.subset_isBasis_of_subset he (by simp [M])
    have ht : #T ≤ #(range a) := by
      have hle' := hT.indep.cardinalMk_le_cRk_of_subset hT.subset
      rw [M.cRk_closure] at hle'
      exact hle'.trans ((M.cRk_le_cardinalMk _).trans hb)
    have heq := (finite_range a).eq_of_subset_of_encard_le hT' (Cardinal.toENat.monotone' ht)
    subst T
    exact hT.closure_eq_closure.trans (M.closure_closure _)

end Ivrii.Formal
