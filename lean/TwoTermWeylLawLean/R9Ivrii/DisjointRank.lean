module
public import TwoTermWeylLawLean.R9Ivrii.LastHeightRank

/-! ## Finite transcendence degree descends across disjoint extensions -/

public section
noncomputable section
open MvPowerSeries Set
namespace Ivrii.Formal

open Cardinal
variable {L : Type} [Field L] {K E : Subfield L} {S U : Set L}

theorem independent_size {F : Type} [Field F] [Algebra F L] {I : Type} {a : I → L}
    (ha : AlgebraicIndependent F a)
    (h : ∀ i, IsAlgebraic (IntermediateField.adjoin F U).toSubfield (a i)) :
    #I ≤ #U := by
  let M := AlgebraicIndependent.matroid F L
  have hi : M.Indep (range a) := AlgebraicIndependent.matroid_indep_iff.mpr ha.coe_range
  have hl : range a ⊆ M.closure U :=
    range_subset_iff.mpr fun i => algebraic_closure_iff.mpr (h i)
  have hk := hi.cardinalMk_le_cRk_of_subset hl
  rw [M.cRk_closure,mk_range_eq _ ha.injective] at hk
  exact hk.trans (M.cRk_le_cardinalMk _)

theorem disjoint_rank {H : IntermediateField K L} (hke : K ≤ E)
    (hd : (overBase hke).LinearDisjoint H)
    (hu : U.Finite) (ha : ∀ z ∈ H, IsAlgebraic (generated E U) z) :
    ∃ V : Set L, V.Finite ∧ ∀ z ∈ H, IsAlgebraic (generated K V) z := by
  obtain ⟨V,hV⟩ := (AlgebraicIndependent.matroid K L).exists_isBasis (H : Set L) (by simp)
  obtain ⟨hi,hv,ha'⟩ := AlgebraicIndependent.matroid_isBasis_iff.mp hV
  have h0 : AlgebraicIndependent K (Subtype.val : V → L) := hi
  have h1 : AlgebraicIndependent E (Subtype.val : V → L) :=
    disjoint_independent hd.symm h0 (fun i => hv i.2)
  have hle : #V ≤ #U := independent_size h1 (fun i => ha _ (hv i.2))
  let _ := finite_coe_iff.mpr hu
  exact ⟨V,finite_coe_iff.mp (mk_lt_aleph0_iff.mp
    (hle.trans_lt (mk_lt_aleph0 _))),fun z hz => algebraic_adjoin_iff.mp (ha' z hz)⟩

theorem rank_over_reals [Algebra ℝ L] {n : ℕ}
    {ι : R n →+* L} {c : Vars n → R n} {V : Set L}
    (hv : V.Finite)
    (h : ∀ z ∈ S, IsAlgebraic (generated (lineField ℝ ι c).toSubfield V) z) :
    ∃ U : Set L, U.Finite ∧ ∀ z ∈ S,
      IsAlgebraic (IntermediateField.adjoin ℝ U).toSubfield z := by
  let U := range (ι ∘ c) ∪ V
  have hl : lineField ℝ ι c ≤ IntermediateField.adjoin ℝ U :=
    IntermediateField.adjoin.mono _ _ _ subset_union_left
  refine ⟨U,(finite_range _).union hv,fun z hz => algebraic_mono ?_ (h z hz)⟩
  exact generated_le hl (fun _ hx => IntermediateField.subset_adjoin _ _ (Or.inr hx))

end Ivrii.Formal
