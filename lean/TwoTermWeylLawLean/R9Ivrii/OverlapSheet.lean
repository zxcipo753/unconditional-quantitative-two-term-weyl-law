module
public import TwoTermWeylLawLean.R9Ivrii.SharedClosure

/-! # Orientation on a four-mark window forces the second mark
into the splitting field of the last pair. -/

@[expose] public section
noncomputable section
namespace Ivrii.Formal

variable {M : Type} [Field M] [CharZero M] {A B C D T S : Subfield M} {z w : M}

omit [CharZero M] in
theorem SimpleExtension.disjoint_or_le (h : SimpleExtension B C) (hs : B ≤ S) :
    (∀ y : M, y ∈ S → y ∈ C → y ∈ B) ∨ C ≤ S := by
  by_cases he : ∀ y : M, y ∈ S → y ∈ C → y ∈ B
  · exact .inl he
  push Not at he
  obtain ⟨y,hy,hc,hb⟩ := he
  exact .inr ((h.2 y hc hb).trans (insertRoot_le hs hy))

theorem SheetInside.auxiliary (h : SheetInside 2 B A S) (ha : B ≠ A)
    (hs : z ∉ S) (hc : SheetOver B C w) (hz : z^2 ∈ B) :
    ∃ L : Subfield M, FiniteNormal C L ∧ A ⊔ C ≤ L ∧ z ∉ L := by
  rcases h with he|⟨N,m,δ,_,s,hn⟩
  · exact (ha he).elim
  have hbn := s.hEH.trans s.hHN
  have ho : z ∉ N := fun hx => hs (hn hx)
  rcases hc with rfl|⟨P,r,ε,hr,p,_⟩
  · exact ⟨N,s.normal,sup_le s.hHN hbn,ho⟩
  rcases p.simple.disjoint_or_le hbn with hd|hle
  · exact ⟨_,(s.base_change p.hEH hd).normal,sup_le_sup_right s.hHN _,
      fun hx => ho (p.over_normal hr s.normal hz (sup_comm N C ▸ hx))⟩
  · exact ⟨N,s.normal.raise p.hEH hle,sup_le s.hHN hle,ho⟩

theorem overlap_forces (hab : SheetInside 2 B (A ⊔ B) S) (ha : B ≠ A ⊔ B)
    (hs : z ∉ S) (hbc : SheetOver B (B ⊔ C) w) (hcb : SheetOver C (B ⊔ C) w)
    (hcd : SheetInside 3 C (C ⊔ D) T) (hz : z^2 ∈ B)
    (hx : z ∈ A ⊔ (B ⊔ (C ⊔ D))) : B ≤ T := by
  obtain ⟨L,hL,hl,ho⟩ := hab.auxiliary ha hs hbc hz
  have hl' : A ⊔ (B ⊔ C) ≤ L := by rwa [sup_assoc,sup_left_idem] at hl
  have hmid : B ⊔ C ≤ L := le_sup_right.trans hl'
  have he : z ∈ (C ⊔ D) ⊔ L := by
    exact (sup_le ((le_sup_left.trans hl').trans le_sup_right)
      (sup_le ((le_sup_left.trans hmid).trans le_sup_right) le_sup_left)) hx
  rcases hcd with heq|⟨N,m,δ,hm,s,ht⟩
  · rw [← heq,sup_eq_right.mpr (le_sup_right.trans hmid)] at he
    exact (ho he).elim
  have hcn := s.hEH.trans s.hHN
  rcases hcb.primitive with heq|hp
  · exact (le_sup_left.trans heq.ge).trans (hcn.trans ht)
  rcases hp.disjoint_or_le hcn with hd|hle
  · exfalso
    apply ho
    apply (s.base_change hp.1.le hd).over_normal hm hL ((show B ≤ B ⊔ C from le_sup_left) hz)
    rw [sup_assoc,sup_eq_right.mpr hmid]
    exact he
  · exact le_sup_left.trans (hle.trans ht)

end Ivrii.Formal
