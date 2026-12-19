module
public import TwoTermWeylLawLean.R9Ivrii.SixPair
public import TwoTermWeylLawLean.R9Ivrii.UniqueNonalg
public import TwoTermWeylLawLean.R9Ivrii.FiveReduction

/-! # Period six with a plane or a nonalgebraic contact -/
public section
noncomputable section
open MvPowerSeries Set
open scoped ContDiff
namespace Ivrii
open Formal
namespace Formal
variable {n : ℕ} {P : Formal.Path n} {g : Motion n}

theorem formal_six_free (hn : 1 ≤ n) (h : Valid 6 P) (hi : IdentityOnLines 6 P g)
    {i : ℕ} (hle : i < 6) (hm : PlaneOrNonalgebraic (P.graph i) (P.p (i+1))) :
    action 6 P g = 0 := by
  rcases hm with ha|hp
  · obtain ⟨j,hj,hji,hb⟩ := nonalgebraic_partner hn h hi hle ha
    exact formal_six_pair hn h hi hj hle hji (.inl hb) (.inl ha)
  · by_contra hne
    exact Six.nonlinear ⟨h,hi,hne⟩ hn i hle hp

theorem Six.algebraic (h : Six P g) (hn : 1 ≤ n) (i : ℕ) (hi : i < 6) :
    ¬ PlaneOrNonalgebraic (P.graph i) (P.p (i+1)) :=
  fun ha => h.nonzero (formal_six_free hn h.valid h.closes hi ha)

end Formal

theorem detected_six_free {n j : ℕ} {Ω : Set (E (n+1))} {z : State (n+1)}
    (hn : 1 ≤ n) (h : Domain ∞ Ω) (hz : z ∈ fixed Ω 6)
    (hj : j < 6) (hm : NonalgebraicPatch Ω (pos ((B Ω)^[j+1] z)) ∨
      PlanePatch Ω (pos ((B Ω)^[j+1] z))) : ∃ k, Detected Ω 6 z k := by
  by_contra hflat
  obtain ⟨A,ha⟩ := recorded_cycle h (by decide) hz hflat
  have hi : IdentityOnLines 6 A (identityMotion n) :=
    ⟨by simpa only [identity_rotate] using ha.closeU,0,by simpa using ha.closeP.symm⟩
  have hx := cyclic_positive ha.valid (by decide) ha.closeU ha.closeP ha.positive
  rw [formal_six_free hn ha.valid hi hj (ha.mark j hj hm),map_zero] at hx
  exact lt_irrefl _ hx

theorem theoremB_iff_two_sided :
    TheoremB ↔ ∀ n, 1 ≤ n → ∀ q, 5 ≤ q → ∀ (P : Formal.Path n) g,
      RemainingPath q P g → MixedObstruction q P → TwoSidedRecovery P q →
      (q = 5 → ∀ i < 6, ¬ PlaneOrNonalgebraic (P.graph i) (P.p (i+1))) →
      action (q+1) P g = 0 := by
  rw [theoremB_iff_tower_obstruction]
  refine ⟨fun h n hn q hq P g hr hm _ _ => h n hn q hq P g hr hm,?_⟩
  intro h n hn q hq P g hr hm
  by_contra hne
  refine hne (h n hn q hq P g hr hm (hr.two_sided hn hne) ?_)
  rintro rfl
  exact Six.algebraic ⟨hr.valid,hr.closes,hne⟩ hn

theorem theoremA_iff_six_algebraic_and_long :
    TheoremA ↔ ∀ n : ℕ, 1 ≤ n → ∀ Ω : Set (E (n+1)), Domain ∞ Ω →
      ∀ q : ℕ, 6 ≤ q → ∀ z ∈ fixed Ω q,
        (q = 6 → ∀ j < 6, ¬ (NonalgebraicPatch Ω (pos ((B Ω)^[j+1] z)) ∨
          PlanePatch Ω (pos ((B Ω)^[j+1] z)))) → ∃ k, Detected Ω q z k := by
  rw [theoremA_iff_from_six]
  refine ⟨fun h n hd Ω hΩ q hq z hz _ => h (n+1) (by omega) Ω hΩ q hq z hz,?_⟩
  rintro h (_|n) hd
  · omega
  intro Ω hΩ q hq z hz
  by_contra hn
  apply hn
  apply h n (by omega) Ω hΩ q hq z hz
  rintro rfl j hj hm
  exact hn (detected_six_free (by omega) hΩ hz hj hm)

end Ivrii
