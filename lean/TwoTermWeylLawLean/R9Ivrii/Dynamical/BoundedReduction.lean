module
public import TwoTermWeylLawLean.R9Ivrii.BoundedCuts

/-! # Large repeated degrees and the residual short-degree tests -/
@[expose] public section
noncomputable section
open Filter Set MvPowerSeries Ivrii.Formal Ivrii.Formal.NullArc
open scoped Topology ContDiff
namespace Ivrii
variable {n q : ℕ} {Ω : Set (E (n+1))} {z : State (n+1)}

theorem detected_large (hn : 1 ≤ n) (h : Domain ∞ Ω) (hz : z ∈ fixed Ω (q+2))
    (m : ℕ → ℕ) (hp : ∀ i < q, PatchSize Ω (pos ((B Ω)^[1+i+1] z)) (m i))
    (hm : ∀ i < q, m i = 0 ∨ q+5 ≤ m i) :
    ∃ k, Detected Ω (q+2) z k := by
  by_contra he
  obtain ⟨A,hA,hF⟩ := record_equations h (by omega) hz he
  apply hA.nonzero (by omega)
  apply formal_large hn hA.valid hA.identity (m := m)
  intro i hi
  refine ⟨?_,hm i hi⟩
  rcases hp i hi with ⟨h0,hg⟩|⟨hd,F,hp',hir,hdeg⟩
  · exact .inl ⟨h0,hA.mark (1+i) (by omega) hg⟩
  exact .inr ⟨hd,F,hF (1+i) (by omega) F hp',hir,hdeg⟩


theorem theoremB_iff_bounded_cuts :
    TheoremB ↔ ∀ n, 1 ≤ n → ∀ q, 7 ≤ q → ∀ (P : Formal.Path n) g,
      RemainingPath q P g → ExceptionalTower q P → TwoSidedRecovery P q →
      SplitForks P (q+1) → SplitForks (P.back (q+1)) (q+1) →
      BoundedCuts P (q+1) → BoundedCuts (P.back (q+1)) (q+1) →
      action (q+1) P g = 0 := by
  rw [theoremB_iff_split_forks]
  refine ⟨fun h n hn q hq P g hr ht hy hf hb _ _ => h n hn q hq P g hr ht hy hf hb,?_⟩
  intro h n hn q hq P g hr ht hy hf hb
  by_contra he
  apply he
  apply h n hn q hq P g hr ht hy hf hb (bounded_cuts hn hr.valid hr.closes he)
  apply bounded_cuts hn hr.valid.back (reverse_identity hr.valid hr.closes)
  rw [reverse_action hr.closes]
  exact neg_ne_zero.mpr he

def CyclicBoundedCuts (P : Formal.Path n) (q : ℕ) : Prop :=
  ∀ r < q, BoundedCuts (P.roll q r) q ∧ BoundedCuts ((P.roll q r).back q) q

theorem RecordedCycle.bounded {P : Formal.Path n} (h : RecordedCycle Ω z (q+1) P) (hn : 1 ≤ n) :
    CyclicBoundedCuts P (q+1) := by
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
  refine ⟨bounded_cuts hn hv hi he,bounded_cuts hn hv.back (reverse_identity hv hi) ?_⟩
  rw [reverse_action hi]
  exact neg_ne_zero.mpr he

theorem theoremA_iff_bounded_cuts :
    TheoremA ↔ ∀ n, 1 ≤ n → ∀ Ω : Set (E (n+1)), Domain ∞ Ω →
      ∀ q, 7 ≤ q → ∀ z ∈ fixed Ω (q+1), ∀ A, RecordedCycle Ω z (q+1) A →
        CyclicTower A q → CyclicCuts A (q+1) → CyclicBoundedCuts A (q+1) → ∃ k, Detected Ω (q+1) z k := by
  rw [theoremA_iff_from_eight]
  refine ⟨fun h n hn Ω hΩ q hq z hz _ _ _ _ _ => h (n+1) (by omega) Ω hΩ _ (by omega) z hz,?_⟩
  rintro h (_|n) hd
  · omega
  rintro Ω hΩ (_|q) hq
  · omega
  intro z hz
  by_contra hf
  obtain ⟨P,hP⟩ := recorded_cycle hΩ (Nat.succ_pos _) hz hf
  exact hf (h n (by omega) Ω hΩ q (by omega) z hz P hP (hP.towers (by omega)) (hP.cuts (by omega)) (hP.bounded (by omega)))

end Ivrii
