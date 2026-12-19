module
public import TwoTermWeylLawLean.R9Ivrii.AdjacentCycle

/-! ## A four-reflection identity of nonzero action requires four nonplanar algebraic contacts -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n : ℕ} {P : Path n} {g : Motion n}

theorem four_end_obstruction (hn : 1 ≤ n) (h : Valid 4 P) (hi : IdentityOnLines 4 P g)
    (hne : action 4 P g ≠ 0) :
    ¬ PlaneOrNonalgebraic (P.graph 0) (P.p 1) ∧
    ¬ PlaneOrNonalgebraic (P.graph 2) (P.p 3) := by
  constructor
  · intro hf
    apply hne
    apply formal_adjacent_prefix (q := 3) hn h hi (by decide : 1+1 < 3)
    intro i hl h1 h2
    obtain rfl : i = 0 := by omega
    exact hf
  · intro hf
    apply hne
    apply formal_adjacent_prefix (q := 3) hn h hi (by decide : 0+1 < 3)
    intro i hl h1 h2
    obtain rfl : i = 2 := by omega
    exact hf

theorem four_algebraic (hn : 1 ≤ n) (h : Valid 4 P) (hi : IdentityOnLines 4 P g)
    (hne : action 4 P g ≠ 0) : ∀ i < 4, ¬ PlaneOrNonalgebraic (P.graph i) (P.p (i+1)) := by
  obtain ⟨h0,h2⟩ := four_end_obstruction hn h hi hne
  have hne' : action 4 (P.back 4) g.inverse ≠ 0 := by
    rw [reverse_action hi]; exact neg_ne_zero.mpr hne
  obtain ⟨h3,h1⟩ := four_end_obstruction hn h.back (reverse_identity (q := 3) h hi) hne'
  intro i hle
  interval_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem formal_four_free (hn : 1 ≤ n) (h : Valid 4 P) (hi : IdentityOnLines 4 P g)
    (hf : ∃ i < 4, PlaneOrNonalgebraic (P.graph i) (P.p (i+1))) :
    action 4 P g = 0 := by
  obtain ⟨i,hi',hf⟩ := hf
  by_contra hne
  exact four_algebraic hn h hi hne i hi' hf

end Ivrii.Formal

open scoped ContDiff
open Set
namespace Ivrii
open Formal

theorem detected_four_free {n : ℕ} {Ω : Set (E (n+1))} {z : State (n+1)}
    (hn : 1 ≤ n) (h : Domain ∞ Ω) (hz : z ∈ fixed Ω 4)
    (hf : ∃ i < 4, NonalgebraicPatch Ω (pos ((B Ω)^[i+1] z)) ∨
      PlanePatch Ω (pos ((B Ω)^[i+1] z))) :
    ∃ t, Detected Ω 4 z t := by
  by_contra hflat
  obtain ⟨A,ha⟩ := recorded_cycle h (by decide) hz hflat
  obtain ⟨i,hi,hp⟩ := hf
  exact four_algebraic hn ha.valid ha.identity (ha.nonzero (by decide)) i hi (ha.mark i hi hp)

end Ivrii
