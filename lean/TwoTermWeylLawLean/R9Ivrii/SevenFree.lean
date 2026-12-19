module
public import TwoTermWeylLawLean.R9Ivrii.ShortSplit

/-! # Excluding nonalgebraic positions at length seven -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc
variable {n q : ℕ} {P : Path n} {g : Motion n} {e a f k : Axes n} {b c d t : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)
local notation "ι" => algebraMap (R n) (PhaseFrac n)


theorem Seven.shift (h : Seven P g) (r : ℕ) :
    ∃ Q, Seven Q g ∧ ∀ i < 7, FreePos P ((r+i)%7) ↔ FreePos Q i := by
  induction r with
  | zero =>
    exact ⟨P,h,fun i hi => by rw [Nat.zero_add,Nat.mod_eq_of_lt hi]⟩
  | succ r ih =>
    obtain ⟨Q,hq,hf⟩ := ih
    obtain ⟨s,hs⟩ := hq.next
    refine ⟨Q.cycle 6 g s,hs,?_⟩
    intro i hi
    by_cases he : i = 6
    · subst i
      rw [show (r+1+6)%7 = (r+0)%7 by omega,hf 0 (by decide)]
      exact ⟨fun hh => g.inverse.independent_apply hh,fun hh => by
        have hm := g.independent_apply (p := g.inverse.apply (Q.p 1)) hh
        rwa [g.apply_inverse] at hm⟩
    rw [show r+1+i = r+(i+1) by omega,hf _ (by omega)]
    simp only [FreePos,Path.cycle,show i+1 ≤ 6 by omega,ite_true]

theorem Seven.skip (h : Seven P g) (hn : 1 ≤ n) (hf : FreePos P 4) : FreePos P 6 := by
  by_contra ht
  obtain ⟨s,hs⟩ := h.next
  have hh : FreePos (P.cycle 6 g s) 3 := hf
  have hz : ¬ FreePos (P.cycle 6 g s) 5 := ht
  by_cases ha : FreePos P 0
  · by_cases hb : FreePos P 5
    · exact h.forbidden hn (r := 6) (s := 1) (j := 1) rfl (by decide) (by decide)
        (by decide) (fun i hi hj => by rwa [show i = 6 by omega])
        (fun i hi => by rwa [show i = 0 by omega])
        (fun i hi hj => by interval_cases i <;> assumption)
    exact h.forbidden hn (r := 5) (s := 2) (j := 1) rfl (by decide) (by decide)
      (by decide) (fun i hi hj => by interval_cases i <;> assumption)
      (fun i hi => by rwa [show i = 0 by omega]) (fun i hi hj => by rwa [show i = 4 by omega])
  have hn0 : ¬ FreePos (P.cycle 6 g s) 6 := fun hm => ha (by
    have hm' := g.independent_apply (p := g.inverse.apply (P.p 1)) hm
    rwa [g.apply_inverse] at hm')
  by_cases hb : FreePos (P.cycle 6 g s) 4
  · exact hs.forbidden hn (r := 5) (s := 2) (j := 0) rfl (by decide) (by decide)
      (by decide) (fun i hi hj => by interval_cases i <;> assumption)
      (fun i hi => by omega) (fun i hi hj => by interval_cases i <;> assumption)
  exact hs.forbidden hn (r := 4) (s := 3) (j := 0) rfl (by decide) (by decide)
    (by decide) (fun i hi hj => by interval_cases i <;> assumption)
    (fun i hi => by omega) (fun i hi hj => by rwa [show i = 3 by omega])

theorem Seven.algebraic (h : Seven P g) (hn : 1 ≤ n) (i : ℕ) (hi : i < 7) :
    ¬ PlaneOrNonalgebraic (P.graph i) (P.p (i+1)) := by
  intro hh
  have hf : FreePos P i := hh.resolve_right (h.nonlinear hn i hi)
  have hs (j : ℕ) (hj : j < 7) (ha : FreePos P j) : FreePos P ((j+2)%7) := by
    obtain ⟨Q,hq,he⟩ := h.shift (j+3)
    rw [show (j+2)%7 = (j+3+6)%7 by omega,he 6 (by decide)]
    exact hq.skip hn ((he 4 (by decide)).mp (by rwa [show (j+3+4)%7 = j by omega]))
  have hall (j : ℕ) : FreePos P ((i+2*j)%7) := by
    induction j with
    | zero => simpa [Nat.mod_eq_of_lt hi] using hf
    | succ j ih =>
      rw [show (i+2*(j+1))%7 = ((i+2*j)%7+2)%7 by omega]
      exact hs _ (by omega) ih
  obtain ⟨e,b,he,hb,hj⟩ := h.valid.full
  have ht : Start P e b := ⟨he,hb,hj⟩
  have hv := h.valid.prefix (by decide : 6 ≤ 7)
  have hr : Recovers P 6 := ⟨e,b,ht,orientation_at_cut (q := 6) (PhaseFrac n)
    hn h.valid h.closes h.nonzero ht⟩
  apply single_mark_nonsquare (PhaseFrac n) hn (hv.prefix (by decide)) he hb
  apply Recovers.at_start _ (hv.prefix (by decide : 1 ≤ 6)) ht
  apply hr.trim hv (by decide)
  intro j _ hj'
  have hm := hall (4*(7+j-i))
  rwa [show (i+2*(4*(7+j-i)))%7 = j by omega] at hm

end Ivrii.Formal
