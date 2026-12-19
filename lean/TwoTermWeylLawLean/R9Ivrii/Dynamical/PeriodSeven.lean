module
public import TwoTermWeylLawLean.R9Ivrii.PeriodSevenWord
public import TwoTermWeylLawLean.R9Ivrii.Dynamical.PeriodSix

/-! # The period-seven return on arbitrary smooth tables -/

public section
noncomputable section
open Set MeasureTheory
open scoped ENNReal ContDiff
namespace Ivrii
open Formal

variable {d : ℕ} {Ω : Set (E d)} {z : State d}

theorem detected_seven (hd : 2 ≤ d) (h : Domain ∞ Ω) (hz : z ∈ fixed Ω 7) :
    ∃ k, Detected Ω 7 z k := by
  cases d with
  | zero => omega
  | succ n =>
    by_contra hn
    obtain ⟨P,hP,hi,hpos⟩ := flat_return_action h (by decide) hz hn
    rw [formal_seven (by omega) hP hi,map_zero] at hpos
    exact lt_irrefl _ hpos

theorem Domain.seven_dimensions (hd : 2 ≤ d) (h : Domain ∞ Ω) :
    dimH (fixed Ω 7) ≤ ((2*d-3 : ℕ) : ℝ≥0∞) ∧
    dimH (suspend Ω (fixed Ω 7)) ≤ ((2*d-2 : ℕ) : ℝ≥0∞) := by
  have hb := fixed_bounds Ω 7 (fun _ hz => detected_seven hd h hz)
  exact ⟨hb.1,hb.flow.trans (Nat.cast_le.mpr (by omega))⟩

theorem Domain.seven_covers (hd : 2 ≤ d) (h : Domain ∞ Ω) :
    Covered (2*d-3) (sectionSpace Ω) (fixed Ω 7) ∧
    Covered (2*d-2) (phase Ω) (suspend Ω (fixed Ω 7)) := by
  have hc := fixed_cover (q := 7) h (fun _ hz => detected_seven hd h hz)
  refine ⟨hc,?_⟩
  rw [show 2*d-2 = 2*d-3+1 by omega]
  exact hc.flow_cover h (fun _ hz => (hz.1.2 0 (by decide)).1)

theorem Domain.seven_null (hd : 2 ≤ d) (h : Domain ∞ Ω) :
    sectionMeasure Ω (fixed Ω 7) = 0 ∧ flowMeasure Ω (suspend Ω (fixed Ω 7)) = 0 :=
  ⟨section_null_of_dim hd (h.seven_dimensions hd).1,flow_null_of_dim hd (h.seven_dimensions hd).2⟩

theorem theoremA_iff_from_eight :
    TheoremA ↔ ∀ d : ℕ, 2 ≤ d → ∀ Ω : Set (E d), Domain ∞ Ω →
      ∀ q : ℕ, 8 ≤ q → ∀ z ∈ fixed Ω q, ∃ k, Detected Ω q z k := by
  rw [theoremA_iff_from_seven]
  refine ⟨fun h d hd Ω hΩ q hq => h d hd Ω hΩ q (by omega),?_⟩
  intro hb d hd Ω h q hq z hz
  rcases Nat.eq_or_lt_of_le hq with rfl|he
  · exact detected_seven hd h hz
  · exact hb d hd Ω h q he z hz

theorem ivriiIn_iff_from_eight (hd : 2 ≤ d) :
    IvriiIn d ↔ ∀ Ω : Set (E d), Domain ∞ Ω → ∀ q : ℕ, 8 ≤ q → sectionMeasure Ω (fixed Ω q) = 0 := by
  rw [ivriiIn_iff_from_seven hd]
  refine ⟨fun h Ω hΩ q hq => h Ω hΩ q (by omega),?_⟩
  intro hb Ω h q hq
  rcases Nat.eq_or_lt_of_le hq with rfl|he
  · exact (h.seven_null hd).1
  · exact hb Ω h q he

theorem theoremB_iff_from_eight :
    TheoremB ↔ ∀ n, 1 ≤ n → ∀ q, 7 ≤ q → ∀ (P : Formal.Path n) g,
      RemainingPath q P g → action (q+1) P g = 0 := by
  rw [theoremB_iff_remaining]
  refine ⟨fun h n hn q _ => h n hn q,?_⟩
  intro hb n hn q P g hr
  by_cases hq : 7 ≤ q
  · exact hb n hn q hq P g hr
  · exact formal_upto_seven hn (by omega) hr.valid hr.closes

end Ivrii
