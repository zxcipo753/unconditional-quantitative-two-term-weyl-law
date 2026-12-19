module
public import TwoTermWeylLawLean.R9Ivrii.FourWord

/-! # Field intersections forced by orientation on four consecutive markings -/

@[expose] public section
noncomputable section
namespace Ivrii.Formal

variable {M : Type} [Field M] [CharZero M] {K H L A B C D : Subfield M} {z v w : M}

/-- The two sign discriminants
then represent the same square class over the central marked field. -/
def MatchingSigns (K H L : Subfield M) : Prop :=
  ∃ (N T : Subfield M) (m r : ℕ) (δ ε : M),
    3 ≤ m ∧ 3 ≤ r ∧ SymSplit K H N m δ ∧ SymSplit K L T r ε ∧
    SqEq K δ ε

theorem SheetOver.keeps (s : SheetOver K H z) : PreservesSquares K H := by
  rcases s with rfl|⟨_,_,_,hm,hs,_⟩
  · exact .refl _
  · exact hs.preservesSquares hm

theorem SheetOver.extend_or_collide (s : SheetOver K H z) (l : SheetOver K L w)
    (hz : z^2 ∈ K) : SheetOver L (H ⊔ L) z ∨ MatchingSigns K H L := by
  rcases s with rfl|⟨N,m,δ,hm,hs,hn⟩
  · exact .inl (.inl (sup_eq_right.mpr l.keeps.1).symm)
  rcases l with rfl|⟨T,r,ε,hr,ht,_⟩
  · rw [sup_eq_left.mpr hs.hEH]
    exact .inl (.inr ⟨N,m,δ,hm,hs,hn⟩)
  rcases hs.disjoint_or_sqEq ht with hj|he
  · left
    refine .inr ⟨_,m,δ,hm,hs.base_change ht.hEH (fun a ha hb => hj a ha (ht.hHN hb)),?_⟩
    have hkn := hs.hEH.trans hs.hHN
    have hb := ht.base_change hkn (fun a ha hb => hj a hb ha)
    rw [sup_comm]
    exact fun hx => hn ((hb.preservesSquares hr).2 z hx (hkn hz))
  exact .inr ⟨N,T,m,r,δ,ε,hm,hr,hs,ht,he⟩

theorem four_sign_obstruction
    (ab : SheetOver B (A ⊔ B) z) (bc : SheetOver B (B ⊔ C) w)
    (cb : SheetOver C (B ⊔ C) w) (dc : SheetOver C (C ⊔ D) v)
    (hz : z^2 ∈ B) (hv : v^2 ∈ C) (hz' : z ∉ B ⊔ C)
    (h : z ∈ A ⊔ (B ⊔ (C ⊔ D))) :
    MatchingSigns B (A ⊔ B) (B ⊔ C) ∨ MatchingSigns C (C ⊔ D) (B ⊔ C) := by
  rcases ab.extend_or_collide bc hz with ha|ha
  · rcases dc.extend_or_collide cb hv with hd|hd
    · have hx := bc.keeps.1 hz
      have hn := ha.exclude hd.primitive hx (fun he => hz' (hd.keeps.2 z he hx))
      exfalso
      apply hn
      rwa [sup_assoc A B (B ⊔ C),sup_left_idem,sup_comm (C ⊔ D) (B ⊔ C),
        sup_assoc B C (C ⊔ D),sup_left_idem,sup_assoc A,sup_assoc B C,
        sup_left_comm C B,sup_left_idem,sup_left_idem]
    · exact .inr hd
  · exact .inl ha

end Ivrii.Formal
