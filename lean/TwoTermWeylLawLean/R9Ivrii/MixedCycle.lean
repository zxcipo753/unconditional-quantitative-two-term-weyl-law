module
public import TwoTermWeylLawLean.R9Ivrii.CyclicStart

/-! ## Two arbitrary contacts anywhere in a physical formal cycle -/

public section
noncomputable section
open MvPowerSeries Set
namespace Ivrii.Formal

variable {n q j k : ℕ} {P : Path n}

theorem no_mixed_cycle (hn : 1 ≤ n) (h : Valid (q+1) P)
    (hp : P.p (q+1) = P.p 0) (hu : P.u (q+1) = P.u 0)
    (ht : ∀ i < q+1, 0 < constantCoeff (P.travel i))
    (hj : j < k) (hk : k < q+1)
    (hm : ∀ i < q+1, i ≠ j → i ≠ k → PlaneOrInfinite (P.graph i) (P.p (i+1))) :
    False := by
  let A := P.roll (q+1) (j+1)
  have hj' : j+1 < q+1 := by omega
  have hv : Valid (q+1) A := h.roll hj' hp hu
  obtain ⟨hp',hu'⟩ := roll_closes P hj'
  have hi : IdentityOnLines (q+1) A (identityMotion n) :=
    ⟨by simpa only [identity_rotate] using hu',0,by simpa using hp'.symm⟩
  have hx : 0 < constantCoeff (action (q+1) A (identityMotion n)) :=
    cyclic_positive hv (Nat.succ_pos q) hu' hp' (fun i hle => ht _ (cycleIndex_lt hj' hle.le))
  have ha : action (q+1) A (identityMotion n) = 0 := by
    apply formal_mixed_prefix hn hv hi (by omega : k-(j+1) < q)
    intro i hi' he
    simp only [A,Path.roll,Function.comp_apply,cycleIndex_next hp]
    apply hm _ (cycleIndex_lt hj' (by omega : i ≤ q+1))
    · unfold cycleIndex
      split <;> omega
    · unfold cycleIndex
      split <;> omega
  rw [ha,map_zero] at hx
  exact (lt_irrefl _) hx

end Ivrii.Formal
