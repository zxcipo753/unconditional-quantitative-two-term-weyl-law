module
public import TwoTermWeylLawLean.R9Ivrii.ThreeAlgebraic
public import TwoTermWeylLawLean.R9Ivrii.FiveReduction
public import TwoTermWeylLawLean.R9Ivrii.Dynamical.PeriodFour

/-! # A flat five-cycle would have only nonlinear algebraic marks -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n : ℕ} {P : Path n}

theorem no_five_free_cycle (hn : 1 ≤ n) (h : Valid 5 P)
    (hp : P.p 5 = P.p 0) (hu : P.u 5 = P.u 0)
    (ht : ∀ i < 5, 0 < constantCoeff (P.travel i))
    {j : ℕ} (hj : j < 5) (hm : PlaneOrNonalgebraic (P.graph j) (P.p (j+1))) : False := by
  by_cases htwo : ∃ i < 5, i ≠ j ∧ PlaneOrNonalgebraic (P.graph i) (P.p (i+1))
  · obtain ⟨i,hi,hij,hm'⟩ := htwo
    obtain ⟨a,b,hab,ha,hpair⟩ := Ivrii.five_pair ⟨i,hi⟩ ⟨j,hj⟩
      (fun he => hij (congrArg Fin.val he))
    apply no_adjacent_three_cycle (q := 4) hn h hp hu ht a.isLt b.isLt
      (fun he => hab (Fin.ext he)) ha
    intro k hk hka hkb hkc
    have hk' : k = i ∨ k = j :=
      (hpair ⟨k,hk⟩ (fun he => hka (congrArg Fin.val he))
        (fun he => hkb (congrArg Fin.val he)) hkc).imp (congrArg Fin.val) (congrArg Fin.val)
    rcases hk' with rfl|rfl
    · exact hm'
    · exact hm
  let r := if j < 3 then j+2 else j-3
  have hr : r < 5 := by unfold r; split <;> omega
  have hrj : cycleIndex 5 r 3 = j := by unfold cycleIndex r; split_ifs <;> omega
  let A := P.roll 5 r
  have hv : Valid 5 A := h.roll hr hp hu
  obtain ⟨hp',hu'⟩ := roll_closes P hr
  have hi : IdentityOnLines 5 A (identityMotion n) :=
    ⟨by simpa only [identity_rotate] using hu',0,by simpa using hp'.symm⟩
  have hx : 0 < constantCoeff (action 5 A (identityMotion n)) :=
    cyclic_positive hv (by decide) hu' hp' (fun i hle => ht _ (cycleIndex_lt hr hle.le))
  have he : action 5 A (identityMotion n) = 0 := by
    apply formal_three_then_free (q := 4) hn hv hi (by decide)
    · intro i hlt
      simp only [A,Path.roll,Function.comp_apply,cycleIndex_next hp]
      exact fun hh => htwo ⟨_,cycleIndex_lt hr (by omega : i ≤ 5),
        by unfold cycleIndex r; split_ifs <;> omega,hh⟩
    · intro i hl hu
      obtain rfl : i = 3 := by omega
      simp only [A,Path.roll,Function.comp_apply,cycleIndex_next hp,hrj]
      exact hm
  rw [he,map_zero] at hx
  exact lt_irrefl _ hx

end Ivrii.Formal

open scoped ContDiff
namespace Ivrii
open Formal

theorem detected_five_one_free {n j : ℕ} {Ω : Set (E (n+1))} {z : State (n+1)}
    (hn : 1 ≤ n) (h : Domain ∞ Ω) (hz : z ∈ fixed Ω 5) (hj : j < 5)
    (hm : NonalgebraicPatch Ω (pos ((B Ω)^[j+1] z)) ∨ PlanePatch Ω (pos ((B Ω)^[j+1] z))) :
    ∃ t, Detected Ω 5 z t := by
  by_contra hflat
  obtain ⟨_,ha⟩ := recorded_cycle h (by decide) hz hflat
  exact no_five_free_cycle hn ha.valid ha.closeP ha.closeU ha.positive hj (ha.mark j hj hm)

theorem theoremA_iff_five_algebraic_and_long :
    TheoremA ↔ ∀ n : ℕ, 1 ≤ n → ∀ Ω : Set (E (n+1)), Domain ∞ Ω →
      ∀ q : ℕ, 5 ≤ q → ∀ z ∈ fixed Ω q,
        (q = 5 → ∀ j < 5, ¬ (NonalgebraicPatch Ω (pos ((B Ω)^[j+1] z)) ∨
          PlanePatch Ω (pos ((B Ω)^[j+1] z)))) → ∃ k, Detected Ω q z k := by
  rw [theoremA_iff_from_five]
  refine ⟨fun h n hn Ω hΩ q hq z hz _ => h _ (by omega) Ω hΩ q hq z hz,?_⟩
  rintro h (_|n) hd
  · omega
  intro Ω hΩ q hq z hz
  by_contra hflat
  apply hflat (h n (by omega) Ω hΩ q hq z hz ?_)
  rintro rfl j hj hm
  exact hflat (detected_five_one_free (by omega) hΩ hz hj hm)

end Ivrii
