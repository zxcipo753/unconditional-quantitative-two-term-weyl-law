module
public import TwoTermWeylLawLean.R9Ivrii.MixedTower

/-! # All starting points of a flat physical return must have exceptional towers -/
@[expose] public section
noncomputable section
open MvPowerSeries Set
open scoped ContDiff
namespace Ivrii
open Formal
variable {n q : ℕ} {Ω : Set (E (n+1))} {z : State (n+1)} {A : Formal.Path n}

def CyclicTower (A : Formal.Path n) (q : ℕ) : Prop :=
  ∀ r < q+1, ExceptionalTower q (A.roll (q+1) r) ∧
    ExceptionalTower q ((A.roll (q+1) r).back (q+1))

theorem RecordedCycle.towers (h : RecordedCycle Ω z (q+1) A) (hn : 1 ≤ n) :
    CyclicTower A q := by
  intro r hr
  let P := A.roll (q+1) r
  have hv : Valid (q+1) P := h.valid.roll hr h.closeP h.closeU
  obtain ⟨hp,hu⟩ := roll_closes A hr
  have hi : IdentityOnLines (q+1) P (identityMotion n) :=
    ⟨by simpa only [identity_rotate] using hu,0,by simpa using hp.symm⟩
  have hx : 0 < constantCoeff (action (q+1) P (identityMotion n)) :=
    cyclic_positive hv (Nat.succ_pos _) hu hp
      (fun i hi' => h.positive _ (cycleIndex_lt hr hi'.le))
  have he : action (q+1) P (identityMotion n) ≠ 0 := by
    intro h0
    rw [h0,map_zero] at hx
    exact lt_irrefl _ hx
  refine ⟨exceptional_tower hn hv hi he,exceptional_tower hn hv.back (reverse_identity hv hi) ?_⟩
  rw [reverse_action hi]
  exact neg_ne_zero.mpr he

theorem detected_of_no_cyclic_tower (hn : 1 ≤ n) (h : Domain ∞ Ω)
    (hz : z ∈ fixed Ω (q+1)) (ht : ∀ A, RecordedCycle Ω z (q+1) A → ¬ CyclicTower A q) :
    ∃ k, Detected Ω (q+1) z k := by
  by_contra he
  obtain ⟨P,hP⟩ := recorded_cycle h (Nat.succ_pos _) hz he
  exact ht P hP (hP.towers hn)

theorem theoremA_iff_cyclic_tower :
    TheoremA ↔ ∀ n : ℕ, 1 ≤ n → ∀ Ω : Set (E (n+1)), Domain ∞ Ω →
      ∀ q : ℕ, 5 ≤ q → ∀ z ∈ fixed Ω (q+1),
        (q = 5 → ∀ j < 6, ¬ (NonalgebraicPatch Ω (pos ((B Ω)^[j+1] z)) ∨
          PlanePatch Ω (pos ((B Ω)^[j+1] z)))) →
        ∀ A, RecordedCycle Ω z (q+1) A → CyclicTower A q → ∃ k, Detected Ω (q+1) z k := by
  rw [theoremA_iff_six_algebraic_and_long]
  refine ⟨fun h n hn Ω hΩ q hq z hz hp _ _ _ =>
    h n hn Ω hΩ (q+1) (by omega) z hz (fun he => hp (by omega)),?_⟩
  rintro h n hn Ω hΩ (_|q) hq
  · omega
  intro z hz hp
  by_contra hf
  obtain ⟨P,hP⟩ := recorded_cycle hΩ (Nat.succ_pos _) hz hf
  exact hf (h n hn Ω hΩ q (by omega) z hz (fun he => hp (by omega)) P hP (hP.towers hn))

end Ivrii
