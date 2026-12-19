module
public import TwoTermWeylLawLean.R9Eight
public import TwoTermWeylLawLean.R9Ivrii.BoundedCuts
public import TwoTermWeylLawLean.R9Ivrii.MixedTower

@[expose] public section
noncomputable section
open MvPowerSeries Ivrii.Formal Ivrii.Formal.NullArc
namespace Weyl.Jet.Bridge
variable {n q : ℕ} {P : Ivrii.Formal.Path n} {g : Motion n}

theorem bounded_middle (hn : 1 ≤ n) (hv : Ivrii.Formal.Valid (q+2) P)
    (hi : IdentityOnLines (q+2) P g) (ha : action (q+2) P g ≠ 0) :
    BoundedContact (P.suffix 1) q := by
  obtain ⟨e,b,he,hb,hj⟩ := hv.full
  have hs : Start P e b := ⟨he,hb,hj⟩
  have hr : Recovers P (q+1) := ⟨e,b,hs,orientation_at_cut (PhaseFrac n) hn hv hi ha hs⟩
  exact hr.bounded hn (hv.prefix (Nat.le_succ _))

/-- In every cyclic ordering, a complex-irreducible polynomial of degree
between 2 and period+2 vanishes on some interior graph. -/
def AllCuts (q : ℕ) (P : Ivrii.Formal.Path n) :=
  ∀ r < q+2, let A := P.roll (q+2) r
    BoundedContact (A.suffix 1) q ∧ ExceptionalTower (q+1) A ∧ BoundedCuts A (q+2)

theorem all_cuts (hn : 1 ≤ n) (hv : Ivrii.Formal.Valid (q+2) P)
    (hp : P.p (q+2) = P.p 0) (hu : P.u (q+2) = P.u 0)
    (ht : ∀ i < q+2, 0 < constantCoeff (P.travel i)) : AllCuts q P := by
  intro r hr A
  have hA : Ivrii.Formal.Valid (q+2) A := hv.roll hr hp hu
  obtain ⟨hp',hu'⟩ := roll_closes P hr
  have hc : IdentityOnLines (q+2) A (identityMotion n) :=
    ⟨by simpa only [identity_rotate] using hu',0,by simpa using hp'.symm⟩
  have hx := cyclic_positive hA (by omega) hu' hp' (fun i hi => ht _ (cycleIndex_lt hr hi.le))
  have ha : action (q+2) A (identityMotion n) ≠ 0 := by
    intro h
    rw [h,map_zero] at hx
    exact lt_irrefl _ hx
  exact ⟨bounded_middle hn hA hc ha,exceptional_tower hn hA hc ha,bounded_cuts hn hA hc ha⟩

theorem Core.recovery (h : Core n (q+1) P g) (hn : 1 ≤ n) :
    RemainingPath q P g ∧ TwoSidedRecovery P q ∧ SplitForks P (q+1) ∧
      ExceptionalTower q P ∧ BoundedCuts P (q+1) := by
  have ha : action (q+1) P g ≠ 0 := by
    have hp := h.positive
    intro he
    rw [he,map_zero] at hp
    exact lt_irrefl _ hp
  have hs : ShortestAction (q+1) P g :=
    fun r hr Q f hv hi he => h.minimal r hr ⟨Q,f,hv,hi,he⟩
  have hr := shortest_nonzero_remaining hn h.valid h.identity hs ha
  exact ⟨hr,hr.two_sided hn ha,split_forks_all hn h.valid h.identity ha h.curved,
    exceptional_tower hn h.valid h.identity ha,bounded_cuts hn h.valid h.identity ha⟩

/-- Original positive word and the reduced signed word share their full action. -/
def Challenge (n q : ℕ) : Prop :=
  ∃ P : Ivrii.Formal.Path n, Ivrii.Formal.Valid (q+2) P ∧ P.p (q+2) = P.p 0 ∧
    P.u (q+2) = P.u 0 ∧ (∀ i < q+2, 0 < constantCoeff (P.travel i)) ∧ AllCuts q P ∧
    (∀ i j, i < j → j < q+2 → ∃ k < q+2, k ≠ i ∧ k ≠ j ∧ ¬ RegularMark (P.p (k+1))) ∧
    ∃ l ≤ q+1, ∃ Q g, Core n (l+1) Q g ∧ TwoSidedRecovery Q l ∧ SplitForks Q (l+1) ∧
      action (l+1) Q g = action (q+2) P (identityMotion n)

theorem challenge_of_unbounded (hn : 1 ≤ n) (hf : ¬ (failures (n+1) (q+2)).Nonempty) :
    Challenge n q := by
  obtain ⟨P,hv,hi,ha,hu,hp,ht⟩ := closed_action (by omega) hf
  refine ⟨P,hv,hp,hu,ht,all_cuts hn hv hp hu ht,?_,?_⟩
  · intro i j hij hj
    by_contra! hh
    exact no_two_wild_cycle hn hv hp hu ht hij hj hh
  obtain ⟨k,hk,Q,g,hc,he⟩ := minimal_word (q:=q+2) hn ha ⟨P,identityMotion n,hv,hi,rfl⟩
  have hlen := hc.length
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  obtain ⟨_,hr,hs,_⟩ := hc.recovery hn
  exact ⟨l,by omega,Q,g,hc,hr,hs,he⟩

end Weyl.Jet.Bridge
