module
public import TwoTermWeylLawLean.R9Ivrii.NonCircularWord

/-! ## Null directions free over the full coefficient field of a marking -/

@[expose] public section
noncomputable section
open Set
namespace Ivrii.Formal.NullArc

variable {K : Type} [Field K] {n : ℕ} {T : Subfield K} {a b : Fin n → K}

structure FreeDirection (T : Subfield K) (a : Fin n → K) : Prop where
  null : cone a = 0
  free : ∀ r, AlgebraicIndependent T (others r a)

def slopes (T : Subfield K) (a : Fin n → K) (r : Fin n) :=
  (algebraicClosure (IntermediateField.adjoin T (range (others r a))).toSubfield K).toSubfield

theorem slopes_le (T : Subfield K) (a : Fin n → K) (r : Fin n) : T ≤ slopes T a r := by
  let J := (IntermediateField.adjoin T (range (others r a))).toSubfield
  have hj : T ≤ J := le_generated _ _
  exact fun _ hx => (algebraicClosure J K).algebraMap_mem ⟨_,hj hx⟩

theorem all_slopes (T : Subfield K) (ha : cone a = 0) (r i : Fin n) :
    a i ∈ slopes T a r := by
  let J := (IntermediateField.adjoin T (range (others r a))).toSubfield
  have hj (j : Others r) : a j.val ∈ J :=
    IntermediateField.subset_adjoin T _ (mem_range_self j)
  apply mem_algebraicClosure_iff.mpr
  by_cases hi : i = r
  · subst i
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [last_sq ha]
    have ht : -(1 + ∑ j : Others r, a j.val ^ 2) ∈ J :=
      J.neg_mem (J.add_mem J.one_mem (J.sum_mem fun j _ => J.pow_mem (hj j) 2))
    exact isAlgebraic_algebraMap (A := K) (⟨_,ht⟩ : J)
  exact isAlgebraic_algebraMap (A := K) (⟨_,hj ⟨i,hi⟩⟩ : J)

theorem free_of_others (ha : cone a = 0) {r : Fin n} (hi : AlgebraicIndependent T (others r a)) :
    FreeDirection T a := by
  refine ⟨ha,fun j => (field_exchange (b := others j a) hi ?_ ?_).1⟩
  · rw [other_card,other_card]
  · exact fun i => mem_algebraicClosure_iff.mp (all_slopes T ha j i.val)

theorem exists_free_direction [IsAlgClosed K] (r : Fin n) {u : Others r → K}
    (hu : AlgebraicIndependent T u) : ∃ a : Fin n → K, FreeDirection T a := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (-(1 + ∑ j, u j ^ 2)) (by decide : 0 < 2)
  refine ⟨fill r u x,free_of_others (r := r) ?_ ?_⟩
  · rw [cone,split r]
    simp only [fill_self,fill_rest,hx]
    ring
  · rwa [show others r (fill r u x) = u from funext (fill_rest r u x)]

theorem FreeDirection.reflection (h : FreeDirection T a) {e : Axes n}
    {w : Axis n → K} (hm : ∀ i, w i ∈ T) (hn : w ⬝ᵥ w ≠ 0) {s : K} (hs : s ≠ 0)
    (he : bounce w (vector e a) = s • vector e b) : FreeDirection T b := by
  have hb := reflected_null h.null hs he
  refine ⟨hb,fun r => (field_exchange (b := others r b) (h.free r) rfl ?_).1⟩
  exact fun i => mem_algebraicClosure_iff.mp (recover_slopes hn hs he
    (fun j => slopes_le T b r (hm j)) (all_slopes T hb r) i.val)

end Ivrii.Formal.NullArc
