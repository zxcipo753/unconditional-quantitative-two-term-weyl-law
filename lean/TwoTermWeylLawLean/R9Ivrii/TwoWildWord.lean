module
public import TwoTermWeylLawLean.R9Ivrii.AnchorExists
public import TwoTermWeylLawLean.R9Ivrii.NonCircularCycle

/-! ## A completely arbitrary interior mirror and arbitrary final mirror -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

open NullArc
variable {n q i j : ℕ} {P : Path n} {g : Motion n}

theorem formal_noncircular_except (hn : 1 ≤ n) (h : Valid (q+1) P)
    (hc : IdentityOnLines (q+1) P g) (hi : i < q)
    (hp : ∀ k < q, k ≠ i → RegularMark (P.p (k+1))) : action (q+1) P g = 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,inj,ha⟩ := anchor_exists hn h (by omega : i < q+1)
  exact ha.zero hn h hi inj hp hc

theorem formal_noncircular_interior (hn : 1 ≤ n) (h : Valid (q+1) P)
    (hc : IdentityOnLines (q+1) P g) (hp : ∀ k, 0 < k → k < q → RegularMark (P.p (k+1))) :
    action (q+1) P g = 0 := by
  rcases Nat.eq_zero_or_pos q with rfl|hq
  · exact formal_upto_two hn (by decide) h hc
  exact formal_noncircular_except hn h hc hq (fun k hk h0 => hp k (by omega) hk)

theorem no_two_wild_cycle (hn : 1 ≤ n) (h : Valid (q+1) P)
    (hp : P.p (q+1) = P.p 0) (hu : P.u (q+1) = P.u 0)
    (ht : ∀ k < q+1, 0 < constantCoeff (P.travel k)) (hi : i < j) (hj : j < q+1)
    (hm : ∀ k < q+1, k ≠ i → k ≠ j → RegularMark (P.p (k+1))) : False := by
  let r := i + 1
  have hr : r < q+1 := by unfold r; omega
  let A := P.roll (q+1) r
  have hv : Valid (q+1) A := h.roll hr hp hu
  obtain ⟨hp',hu'⟩ := roll_closes P hr
  have hc : IdentityOnLines (q+1) A (identityMotion n) :=
    ⟨by simpa only [identity_rotate] using hu',0,by simpa using hp'.symm⟩
  have hx : 0 < constantCoeff (action (q+1) A (identityMotion n)) :=
    cyclic_positive hv (Nat.succ_pos q) hu' hp' (fun k hle => ht _ (cycleIndex_lt hr hle.le))
  have ha : action (q+1) A (identityMotion n) = 0 := by
    apply formal_noncircular_except hn hv hc (by omega : j-(i+1) < q)
    intro k hk hne
    simp only [A,Path.roll,Function.comp_apply,cycleIndex_next hp]
    apply hm _ (cycleIndex_lt hr (by omega : k ≤ q+1)) <;>
      unfold cycleIndex r <;> split <;> omega
  rw [ha,map_zero] at hx
  exact (lt_irrefl _) hx

end Ivrii.Formal

open scoped ContDiff
namespace Ivrii
open Formal

theorem detected_noncircular_except_two {n q i j : ℕ} {Ω : Set (E (n+1))} {z : State (n+1)}
    (hn : 1 ≤ n) (h : Domain ∞ Ω) (hz : z ∈ fixed Ω q) (hi : i < j) (hj : j < q)
    (hm : ∀ k < q, k ≠ i → k ≠ j → NonCircularPatch Ω (pos ((B Ω)^[k+1] z))) :
    ∃ t, Detected Ω q z t := by
  by_contra hflat
  obtain ⟨A,ha,hp⟩ := record_polynomials h (by omega) hz hflat
  rcases q with _|q
  · omega
  exact no_two_wild_cycle hn ha.valid ha.closeP ha.closeU ha.positive hi hj
    (fun k hk hki hkj => hp k hk (hm k hk hki hkj))

end Ivrii
