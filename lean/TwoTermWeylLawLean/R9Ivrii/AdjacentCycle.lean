module
public import TwoTermWeylLawLean.R9Ivrii.AdjacentPrefix
public import TwoTermWeylLawLean.R9Ivrii.RecordedCycle

/-! ## Positive cycles with an arbitrary adjacent pair and a third arbitrary impact

The remaining patches may be planar or have algebraically independent
position coordinates. The adjacent pair may cross the chosen start. -/

public section
noncomputable section
open MvPowerSeries Set
open scoped ContDiff
namespace Ivrii.Formal

variable {n q j k : ℕ} {P : Path n}

theorem roll_preserves_pair (hj : j < q+1) (hk : k < q+1) (hd : j ≠ k)
    (hd' : j ≠ cycleIndex (q+1) k 1) :
    ∃ r < q+1, ∃ t, t+1 < q ∧ ∀ i < q, i ≠ t → i ≠ t+1 →
      cycleIndex (q+1) r i ≠ j ∧ cycleIndex (q+1) r i ≠ k ∧
        cycleIndex (q+1) r i ≠ cycleIndex (q+1) k 1 := by
  refine ⟨if j < q then j+1 else 0,by split <;> omega,
    if j < k then k-(j+1) else k+q-j,?_,?_⟩
  · unfold cycleIndex at hd'
    split_ifs at * <;> omega
  · intro i hi h0 h1
    unfold cycleIndex at *
    split_ifs at * <;> omega

theorem no_adjacent_three_cycle (hn : 1 ≤ n) (h : Valid (q+1) P)
    (hp : P.p (q+1) = P.p 0) (hu : P.u (q+1) = P.u 0)
    (ht : ∀ i < q+1, 0 < constantCoeff (P.travel i))
    (hj : j < q+1) (hk : k < q+1) (hd : j ≠ k) (hd' : j ≠ cycleIndex (q+1) k 1)
    (hm : ∀ i < q+1, i ≠ j → i ≠ k → i ≠ cycleIndex (q+1) k 1 →
      PlaneOrNonalgebraic (P.graph i) (P.p (i+1))) : False := by
  obtain ⟨r,hr,t,ht',hm'⟩ := roll_preserves_pair hj hk hd hd'
  let A := P.roll (q+1) r
  have hv : Valid (q+1) A := h.roll hr hp hu
  obtain ⟨hp',hu'⟩ := roll_closes P hr
  have hi : IdentityOnLines (q+1) A (identityMotion n) :=
    ⟨by simpa only [identity_rotate] using hu',0,by simpa using hp'.symm⟩
  have hx : 0 < constantCoeff (action (q+1) A (identityMotion n)) :=
    cyclic_positive hv (Nat.succ_pos q) hu' hp' (fun i hle => ht _ (cycleIndex_lt hr hle.le))
  have ha : action (q+1) A (identityMotion n) = 0 := by
    apply formal_adjacent_prefix hn hv hi ht'
    intro i hi' he he'
    simp only [A,Path.roll,Function.comp_apply,cycleIndex_next hp]
    obtain ⟨h0,h1,h2⟩ := hm' i hi' he he'
    exact hm _ (cycleIndex_lt hr (by omega : i ≤ q+1)) h0 h1 h2
  rw [ha,map_zero] at hx
  exact (lt_irrefl _) hx

end Ivrii.Formal

namespace Ivrii
open Formal

theorem detected_adjacent_three {n q j k : ℕ} {Ω : Set (E (n+1))} {z : State (n+1)}
    (hn : 1 ≤ n) (h : Domain ∞ Ω) (hz : z ∈ fixed Ω q)
    (hj : j < q) (hk : k < q) (hd : j ≠ k) (hd' : j ≠ cycleIndex q k 1)
    (hm : ∀ i < q, i ≠ j → i ≠ k → i ≠ cycleIndex q k 1 →
      NonalgebraicPatch Ω (pos ((B Ω)^[i+1] z)) ∨ PlanePatch Ω (pos ((B Ω)^[i+1] z))) :
    ∃ t, Detected Ω q z t := by
  by_contra hflat
  obtain ⟨A,ha⟩ := recorded_cycle h (by omega) hz hflat
  rcases q with _|q
  · omega
  exact no_adjacent_three_cycle hn ha.valid ha.closeP ha.closeU ha.positive hj hk hd hd'
    (fun i hi h0 h1 h2 => ha.mark i hi (hm i hi h0 h1 h2))

end Ivrii
