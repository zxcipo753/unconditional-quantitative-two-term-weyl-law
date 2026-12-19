module
public import TwoTermWeylLawLean.R9Ivrii.TwoSidedRecovery

/-! # Two adjacent sheets and a third sheet across a regular interval -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc RegularWord
variable {M : Type} [Field M] [CharZero M] {A B C D K L N T : Subfield M}
  {m r : ℕ} {δ ε z w : M}

theorem free_bridge (hab : SheetOver B (A ⊔ B) w)
    (s : SymSplit K B N m δ) (hm : 3 ≤ m) (t : SymSplit L D T r ε)
    (hl : RegularOver K C) (hr : RegularOver L C) (hz : z^2 ∈ L) (ho : z ∉ T) :
    z ∉ A ⊔ (B ⊔ (C ⊔ D)) := by
  have hb := s.regular_base_change hl.1 hl.2
  have hd := t.regular_base_change hr.1 hr.2
  have hlt := t.hEH.trans t.hHN
  have hfree := hr.free.algebraic_ext hlt (isAlgebraic_of_symSplit t)
  have hno : z ∉ T ⊔ C := by
    rw [sup_comm]
    intro hx
    apply ho
    apply hfree.regular_sup _ hx
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    exact isAlgebraic_algebraMap (A := M) (⟨_,hlt hz⟩ : T)
  have hct := hd.hEH.trans hd.hHN
  have aux : ∃ E, FiniteNormal (B ⊔ C) E ∧ (D ⊔ C) ⊔ (B ⊔ C) ≤ E ∧ z ∉ E := by
    rcases hb.simple.disjoint_or_le hct with he|he
    · exact ⟨_,(hd.base_change hb.hEH he).normal,sup_le_sup_right hd.hHN _,
        fun hx => hno (hb.over_normal hm hd.normal (hr.1 hz) (sup_comm (T ⊔ C) (B ⊔ C) ▸ hx))⟩
    · exact ⟨_,hd.normal.raise hb.hEH he,sup_le hd.hHN he,hno⟩
  obtain ⟨E,hE,hde,hout⟩ := aux
  have hj : B ⊔ C ≤ E := le_sup_right.trans hde
  have hd' : D ≤ E := le_sup_left.trans (le_sup_left.trans hde)
  have hbc : B ≤ E := le_sup_left.trans hj
  have hc : C ≤ E := le_sup_right.trans hj
  intro hx
  have hx' : z ∈ (A ⊔ B) ⊔ E := by
    exact (sup_le (le_sup_left.trans le_sup_left)
      ((sup_le hbc (sup_le hc hd')).trans le_sup_right)) hx
  rcases hab with he|⟨U,l,α,hl',ha,_⟩
  · rw [← he,sup_eq_right.mpr hbc] at hx'
    exact hout hx'
  have hreg : RegularOver B (B ⊔ C) := by
    rw [sup_comm]
    exact ⟨le_sup_right,(hl.free.algebraic_ext s.hEH
      (fun x hx => isAlgebraic_of_symSplit s x (s.hHN hx))).regular_sup⟩
  have ha' := ha.regular_base_change hreg.1 hreg.2
  apply hout
  apply ha'.over_normal hl' hE ((le_sup_right : C ≤ B ⊔ C) (hr.1 hz))
  rw [sup_assoc (A ⊔ B),sup_eq_right.mpr hj]
  exact hx'

end Ivrii.Formal
