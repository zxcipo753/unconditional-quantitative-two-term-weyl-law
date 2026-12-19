module
public import TwoTermWeylLawLean.R9Ivrii.FiveLowDegree

/-! # Putting the exceptional mirror of a five-step word last -/

public section
noncomputable section
namespace Ivrii.Formal

variable {n : ℕ} {P : Path n} {g : Motion n}

theorem move_low_last (h : Valid 5 P) (hi : IdentityOnLines 5 P g)
    {i : ℕ} (hle : i < 5) (hl : LowDegree (P.p (i+1))) :
    ∃ A, Valid 5 A ∧ IdentityOnLines 5 A g ∧ action 5 A g = action 5 P g ∧ LowDegree (A.p 5) := by
  induction i generalizing P with
  | zero =>
    obtain ⟨s,hp⟩ := hi.2
    exact ⟨P.cycle 4 g s,h.cycle hi.1 hp,cycle_identity _ _ _ _,
      cycle_action (q := 4) h hi.1 hp,hl.inverse g⟩
  | succ i ih =>
    obtain ⟨s,hp⟩ := hi.2
    have hl' : LowDegree ((P.cycle 4 g s).p (i+1)) := by
      simpa only [Path.cycle,show i+1 ≤ 4 by omega,ite_true] using hl
    obtain ⟨A,hA,hc,he,ha⟩ := ih (h.cycle hi.1 hp) (cycle_identity _ _ _ _) (by omega) hl'
    exact ⟨A,hA,hc,he.trans (cycle_action (q := 4) h hi.1 hp),ha⟩

theorem five_high_prefix (hn : 1 ≤ n) (h : Valid 5 P) (hi : IdentityOnLines 5 P g)
    (hne : action 5 P g ≠ 0) :
    ∃ A, Valid 5 A ∧ IdentityOnLines 5 A g ∧ action 5 A g = action 5 P g ∧
      ∀ i < 4, HighMirror (A.graph i) := by
  have hex : ∃ A, Valid 5 A ∧ IdentityOnLines 5 A g ∧ action 5 A g = action 5 P g ∧
      ∀ i < 4, ¬ LowDegree (A.p (i+1)) := by
    by_cases he : ∃ i < 5, LowDegree (P.p (i+1))
    · obtain ⟨i,hle,hl⟩ := he
      obtain ⟨A,hv,hc,ha,hlo⟩ := move_low_last h hi hle hl
      refine ⟨A,hv,hc,ha,fun j hj hlow => hne (ha.symm.trans ?_)⟩
      exact formal_five_low_pair hn hv hc hj (by decide) hlow hlo
    exact ⟨P,h,hi,rfl,fun i hle hl => he ⟨i,by omega,hl⟩⟩
  obtain ⟨A,hv,hc,ha,hl⟩ := hex
  refine ⟨A,hv,hc,ha,?_⟩
  intro i hle
  obtain ⟨F,hz,hir,_,hp,_⟩ := (hv.suffix (show i+1 ≤ 5 by omega)).contact_equation
    (five_algebraic hn hv hc (ha ▸ hne) i (by omega))
  have hf : F ≠ 0 := fun he => hir.ne_zero (by rw [he,map_zero])
  exact ⟨F,hz,hir,lt_of_not_ge (fun hd => hl i hle ⟨F,hf,hp,hd⟩)⟩

end Ivrii.Formal

namespace Ivrii
open Formal

theorem theoremB_iff_high_five_and_long :
    TheoremB ↔ ∀ n, 1 ≤ n → ∀ q, 4 ≤ q → ∀ (P : Formal.Path n) g,
      RemainingPath q P g → (q = 4 → ∀ i < 4, HighMirror (P.graph i)) →
      action (q+1) P g = 0 := by
  refine ⟨fun h n hn q _ P g hr _ => h n hn _ P g hr.valid hr.closes,?_⟩
  rw [theoremB_iff_from_five]
  intro h n hn q hq P g hr
  by_cases he : q = 4
  · subst q
    by_contra hne
    obtain ⟨A,hv,hc,ha,hp⟩ := five_high_prefix hn hr.valid hr.closes hne
    have hs : ShortestAction 5 A g := by
      intro r hlt Q b hQ hI
      rw [ha]
      exact hr.shortest r hlt Q b hQ hI
    have hne' : action 5 A g ≠ 0 := fun hz => hne (ha.symm.trans hz)
    exact hne' (h n hn 4 le_rfl A g (shortest_nonzero_remaining hn hv hc hs hne') (fun _ => hp))
  exact h n hn q hq P g hr (fun hq' => absurd hq' he)

end Ivrii
