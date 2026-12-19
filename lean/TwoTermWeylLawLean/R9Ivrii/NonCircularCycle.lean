module
public import TwoTermWeylLawLean.R9Ivrii.RecordPolynomials

/-! ## Finite-order detection with one arbitrary collision anywhere on the cycle -/

public section
noncomputable section
open MvPowerSeries Set
open scoped ContDiff
namespace Ivrii.Formal
open NullArc

variable {n q j : ℕ} {P : Path n}

theorem no_noncircular_cycle (hn : 1 ≤ n) (h : Valid (q+1) P)
    (hp : P.p (q+1) = P.p 0) (hu : P.u (q+1) = P.u 0)
    (ht : ∀ i < q+1, 0 < constantCoeff (P.travel i)) (hj : j < q+1)
    (hm : ∀ i < q+1, i ≠ j → RegularMark (P.p (i+1))) : False := by
  let r := if j < q then j+1 else 0
  have hr : r < q+1 := by unfold r; split <;> omega
  let A := P.roll (q+1) r
  have hv : Valid (q+1) A := h.roll hr hp hu
  obtain ⟨hp',hu'⟩ := roll_closes P hr
  have hi : IdentityOnLines (q+1) A (identityMotion n) :=
    ⟨by simpa only [identity_rotate] using hu',0,by simpa using hp'.symm⟩
  have hx : 0 < constantCoeff (action (q+1) A (identityMotion n)) :=
    cyclic_positive hv (Nat.succ_pos q) hu' hp' (fun i hle => ht _ (cycleIndex_lt hr hle.le))
  have ha : action (q+1) A (identityMotion n) = 0 := by
    apply formal_noncircular_prefix hn hv hi
    intro i hi'
    simp only [A,Path.roll,Function.comp_apply,cycleIndex_next hp]
    apply hm _ (cycleIndex_lt hr (by omega : i ≤ q+1))
    unfold cycleIndex r
    split_ifs <;> omega
  rw [ha,map_zero] at hx
  exact (lt_irrefl _) hx

end Ivrii.Formal
namespace Ivrii
open Formal

theorem detected_noncircular {n q j : ℕ} {Ω : Set (E (n+1))} {z : State (n+1)}
    (hn : 1 ≤ n) (h : Domain ∞ Ω) (hz : z ∈ fixed Ω q) (hj : j < q)
    (hm : ∀ i < q, i ≠ j → NonCircularPatch Ω (pos ((B Ω)^[i+1] z))) :
    ∃ k, Detected Ω q z k := by
  by_contra hflat
  obtain ⟨A,ha,hp⟩ := record_polynomials h (by omega) hz hflat
  rcases q with _|q
  · omega
  exact no_noncircular_cycle hn ha.valid ha.closeP ha.closeU ha.positive hj
    (fun i hi hij => hp i hi (hm i hi hij))

end Ivrii
