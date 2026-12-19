module
public import TwoTermWeylLawLean.R9Ivrii.FieldExchange

/-! ## Two parameter systems for a single marked line -/

public section
noncomputable section
open MvPowerSeries Set
namespace Ivrii.Formal

variable {n : ℕ} {p u : V n} {e : Axes n} {c : Vars n → R n}
    {L : Type} [Field L] [Algebra ℝ L]

theorem single_line_exchange (ι : R n →+* L)
    (ha : ∀ i, p (e (some i)) = c (.inr i) + c (.inl i) * p (e none)) :
    AlgebraicIndependent ℝ (Sum.elim (fun _ : Unit => ι (p (e none))) (ι ∘ c)) ↔
      AlgebraicIndependent ℝ (Sum.elim (fun i => ι (c (.inl i))) (ι ∘ p)) := by
  let t := Sum.elim (fun _ : Unit => ι (p (e none))) (ι ∘ c)
  let v := Sum.elim (fun i => ι (c (.inl i))) (ι ∘ p)
  have hcard : Fintype.card (Unit ⊕ Vars n) = Fintype.card (Fin n ⊕ Axis n) := by
    simp only [Vars,Axis,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]
    omega
  constructor
  · intro hi
    let E := IntermediateField.adjoin ℝ (range v)
    have hs (i) : ι (c (.inl i)) ∈ E :=
      IntermediateField.subset_adjoin _ _ (mem_range_self (Sum.inl i))
    have hp (j) : ι (p j) ∈ E :=
      IntermediateField.subset_adjoin _ _ (mem_range_self (Sum.inr j))
    apply exchange_of_mem hi hcard
    rintro (_ | (i | i))
    · exact hp _
    · exact hs _
    · change ι (c (.inr i)) ∈ E
      rw [eq_sub_of_add_eq (ha i).symm,map_sub,map_mul]
      exact E.sub_mem (hp _) (E.mul_mem (hs i) (hp _))
  · intro hi
    let E := IntermediateField.adjoin ℝ (range t)
    have hy : ι (p (e none)) ∈ E :=
      IntermediateField.subset_adjoin _ _ (mem_range_self (Sum.inl ()))
    have hr (j) : ι (c j) ∈ E :=
      IntermediateField.subset_adjoin _ _ (mem_range_self (Sum.inr j))
    apply exchange_of_mem hi hcard.symm
    rintro (i | j)
    · exact hr _
    · change ι (p j) ∈ E
      obtain ⟨(_ | i),rfl⟩ := e.surjective j
      · exact hy
      · rw [ha i,map_add,map_mul]
        exact E.add_mem (hr _) (E.mul_mem (hr _) hy)

end Ivrii.Formal
