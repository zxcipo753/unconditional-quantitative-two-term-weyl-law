module
public import TwoTermWeylLawLean.R9Ivrii.AnyDegree

/-! # A quadratic sheet at the entrance to a free interval -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc RegularWord
variable {M : Type} [Field M] [CharZero M] {A B C D K L N T : Subfield M}
  {m r : ℕ} {δ ε w : M}

theorem SymSplit.stable_across_two (s : SymSplit C D T r ε) (hr : 3 ≤ r)
    (t : SymSplit C B N 2 δ) : StableSquares B (D ⊔ B) := by
  rcases t.simple.disjoint_or_le (s.hEH.trans s.hHN) with hd|hle
  · exact .sheet (s.base_change t.hEH hd) hr
  apply s.stable_restriction hr t.hEH hle
  intro S hs hroot
  obtain ⟨u,hu,_,hu2,heq⟩ := t.quadratic_eq_and_sq_cases.2.1
  have hus := hroot u (hle hu) (hu2.symm ▸ hs t.hΔE)
  exact inf_le_right.trans (heq.le.trans (insertRoot_le hs hus))

theorem SafeNormal.regular (ha : SafeNormal B A w) (h : RegularOver B C) (hw : w^2 ∈ B) :
    SafeNormal C (A ⊔ C) w := by
  obtain ⟨N,hN,hle,ho⟩ := ha
  exact ⟨_,hN.extend h.1,sup_le_sup_right hle _,fun hx => ho
    ((StableSquares.regular h).2 _ hN w hw (sup_comm N C ▸ hx))⟩

theorem quad_bridge (hab : SheetOver B (A ⊔ B) w) (hw : w^2 ∈ B) (hne : ¬ A ≤ B)
    (s : SymSplit K B N 2 δ) (t : SymSplit L D T r ε) (hr : 3 ≤ r)
    (hl : RegularOver K C) (hg : RegularOver L C) :
    w ∉ A ⊔ (B ⊔ (C ⊔ D)) := by
  have hb := s.regular_base_change hl.1 hl.2
  have hd := t.regular_base_change hg.1 hg.2
  have hstable := hd.stable_across_two hr hb
  have hreg : RegularOver B (B ⊔ C) := by
    rw [sup_comm]
    exact ⟨le_sup_right,(hl.free.algebraic_ext s.hEH
      (fun x hx => isAlgebraic_of_symSplit s x (s.hHN hx))).regular_sup⟩
  intro hx
  rcases hab with he|⟨U,l,α,_,ha,ho⟩
  · exact hne (le_sup_left.trans he.ge)
  have hs : SafeNormal B A w := ⟨_,ha.normal,le_sup_left.trans ha.hHN,ho⟩
  apply hstable.avoid (hs.regular hreg hw) ((le_sup_left : B ≤ B ⊔ C) hw)
  apply (show A ⊔ (B ⊔ (C ⊔ D)) ≤ (D ⊔ C) ⊔ (B ⊔ C) ⊔ (A ⊔ (B ⊔ C)) from
    sup_le (le_sup_left.trans le_sup_right)
    (sup_le (le_sup_left.trans (le_sup_right.trans le_sup_left))
      (sup_le (le_sup_right.trans (le_sup_left.trans le_sup_left))
        (le_sup_left.trans (le_sup_left.trans le_sup_left)))))
  exact hx

end Ivrii.Formal
