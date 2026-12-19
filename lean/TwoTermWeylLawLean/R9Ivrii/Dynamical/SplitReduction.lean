module
public import TwoTermWeylLawLean.R9Ivrii.Dynamical.SplitPatches
public import TwoTermWeylLawLean.R9Ivrii.AppendixA.FamilyOrder

/-! # Conditions at every cut of a remaining signed word or flat orbit -/
@[expose] public section
noncomputable section
open Filter Set MvPowerSeries Ivrii.Formal Ivrii.Formal.NullArc
open scoped Topology ContDiff
namespace Ivrii
variable {n q r s : ℕ} {Ω : Set (E (n+1))} {z : State (n+1)}

namespace Formal
variable {P : Formal.Path n} {g : Motion n}

def AllCuts (P : Formal.Path n) (q : ℕ) : Prop :=
  (∀ r s, r+s = q → (∀ i < s, ¬ FreePos (P.suffix r) i) →
    Recovers P r ∨ Recovers (P.suffix r) s) ∧
  ((∀ i < q, ¬ IsHyperplaneStep P i) → SplitForks P q)

theorem all_cuts (hn : 1 ≤ n) (h : Valid q P) (hi : IdentityOnLines q P g)
    (he : action q P g ≠ 0) : AllCuts P q := by
  refine ⟨?_,split_forks_all hn h hi he⟩
  rintro r s rfl ha
  exact (split_recovery h hi he ha).imp_left (fun hh => hh.front (h.prefix (by omega)))

theorem RemainingPath.back_forks (h : RemainingPath q P g) (hn : 1 ≤ n)
    (he : action (q+1) P g ≠ 0) : SplitForks (P.back (q+1)) (q+1) := by
  apply split_forks_all hn h.valid.back (reverse_identity h.valid h.closes)
  · rw [reverse_action h.closes]
    exact neg_ne_zero.mpr he
  · exact (IntervalOf.reverse (IntervalOf.whole (P := P) (q := q+1))).properties
      h.valid h.nonlinear |>.2.2

end Formal

theorem theoremB_iff_split_forks :
    TheoremB ↔ ∀ n, 1 ≤ n → ∀ q, 7 ≤ q → ∀ (P : Formal.Path n) g,
      RemainingPath q P g → ExceptionalTower q P → TwoSidedRecovery P q →
      SplitForks P (q+1) → SplitForks (P.back (q+1)) (q+1) → action (q+1) P g = 0 := by
  rw [theoremB_iff_from_eight]
  refine ⟨fun h n hn q hq P g hr _ _ _ _ => h n hn q hq P g hr,?_⟩
  intro h n hn q hq P g hr
  by_contra he
  exact he (h n hn q hq P g hr (exceptional_tower hn hr.valid hr.closes he)
    (hr.two_sided hn he) (split_forks_all hn hr.valid hr.closes he hr.nonlinear)
    (hr.back_forks hn he))

def CyclicCuts (P : Formal.Path n) (q : ℕ) : Prop :=
  ∀ r < q, AllCuts (P.roll q r) q ∧ AllCuts ((P.roll q r).back q) q

theorem RecordedCycle.cuts {P : Formal.Path n} (h : RecordedCycle Ω z (q+1) P) (hn : 1 ≤ n) :
    CyclicCuts P (q+1) := by
  intro r hr
  let A := P.roll (q+1) r
  have hv : Valid (q+1) A := h.valid.roll hr h.closeP h.closeU
  obtain ⟨hp,hu⟩ := roll_closes P hr
  have hi : IdentityOnLines (q+1) A (identityMotion n) :=
    ⟨by simpa only [identity_rotate] using hu,0,by simpa using hp.symm⟩
  have hx : 0 < constantCoeff (action (q+1) A (identityMotion n)) :=
    cyclic_positive hv (Nat.succ_pos _) hu hp
      (fun i hi' => h.positive _ (cycleIndex_lt hr hi'.le))
  have he : action (q+1) A (identityMotion n) ≠ 0 := by
    intro h0
    rw [h0,map_zero] at hx
    exact lt_irrefl _ hx
  refine ⟨all_cuts hn hv hi he,all_cuts hn hv.back (reverse_identity hv hi) ?_⟩
  rw [reverse_action hi]
  exact neg_ne_zero.mpr he

theorem theoremA_iff_cyclic_cuts :
    TheoremA ↔ ∀ n, 1 ≤ n → ∀ Ω : Set (E (n+1)), Domain ∞ Ω →
      ∀ q, 7 ≤ q → ∀ z ∈ fixed Ω (q+1), ∀ A, RecordedCycle Ω z (q+1) A →
        CyclicTower A q → CyclicCuts A (q+1) → ∃ k, Detected Ω (q+1) z k := by
  rw [theoremA_iff_from_eight]
  refine ⟨fun h n hn Ω hΩ q hq z hz _ _ _ _ => h (n+1) (by omega) Ω hΩ _ (by omega) z hz,?_⟩
  rintro h (_|n) hd
  · omega
  rintro Ω hΩ (_|q) hq
  · omega
  intro z hz
  by_contra hf
  obtain ⟨P,hP⟩ := recorded_cycle hΩ (Nat.succ_pos _) hz hf
  exact hf (h n (by omega) Ω hΩ q (by omega) z hz P hP (hP.towers (by omega)) (hP.cuts (by omega)))

namespace AppendixA.ReturnFamily
theorem through_seven {X : Type} [TopologicalSpace X] {S : Set X} {d : ℕ}
    (R : ReturnFamily d q S) (hc : IsCompact S) (hd : 2 ≤ d) (hq : 0 < q) (hl : q ≤ 7) :
    R.Quantitative := by
  apply R.uniform hc
  intro x hx
  cases d with
  | zero => omega
  | succ n =>
    by_contra hf
    obtain ⟨P,hP,hi,hpos⟩ := flat_return_action (R.domain x hx) hq (R.periodic x hx) hf
    rw [formal_upto_seven (by omega) hl hP hi,map_zero] at hpos
    exact lt_irrefl _ hpos
end AppendixA.ReturnFamily
end Ivrii
