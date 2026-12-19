module
public import TwoTermWeylLawLean.R9Ivrii.Dynamical.PeriodSeven
public import TwoTermWeylLawLean.R9Ivrii.Dynamical.SpacedPatches

/-! # Localizing recovery to one side of every algebraic cut -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc
variable {n q : ℕ} {P : Path n} {g : Motion n} {e a f k : Axes n} {b c d t : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)
local notation "ι" => algebraMap (R n) (PhaseFrac n)


variable {r s : ℕ}

theorem Recovers.front (hr : Recovers (P.back q) q) (h : Valid q P) : Recovers P q := by
  obtain ⟨e,b,he,hb,hj⟩ := h.full
  obtain ⟨a,c,ht,hx⟩ := hr
  exact ⟨e,b,⟨he,hb,hj⟩,(reversed_field (PhaseFrac n) h he hb ht.first ht.chart).2.mpr hx⟩

theorem split_forks (hn : 1 ≤ n) (h : Valid (r+s) P) (hi : IdentityOnLines (r+s) P g)
    (he : action (r+s) P g ≠ 0) (hr : 3 ≤ r) (hs : 3 ≤ s)
    (hp : ∀ i < r+s, ¬ IsHyperplaneStep P i)
    (ha : ∀ i < s, ¬ FreePos (P.suffix r) i) :
    TwoSidedRecovery P r ∨ TwoSidedRecovery (P.suffix r) s := by
  have hv := h.prefix (by omega : r ≤ r+s)
  rcases split_recovery h hi he ha with hl|hl
  · exact .inl (shortest_interval hn hv hr (fun i hh => hp i (by omega)) (hl.front hv))
  · exact .inr (shortest_interval hn (h.suffix (le_refl (r+s))) hs
      (fun i hh => hp (r+i) (by omega)) hl)

def SplitForks (P : Path n) (q : ℕ) : Prop :=
  ∀ r s, r+s = q → 3 ≤ r → 3 ≤ s → (∀ i < s, ¬ FreePos (P.suffix r) i) →
    TwoSidedRecovery P r ∨ TwoSidedRecovery (P.suffix r) s

theorem split_forks_all (hn : 1 ≤ n) (h : Valid q P) (hi : IdentityOnLines q P g)
    (he : action q P g ≠ 0) (hp : ∀ i < q, ¬ IsHyperplaneStep P i) : SplitForks P q := by
  rintro r s rfl
  exact fun hr hs => split_forks hn h hi he hr hs hp

theorem SplitForks.half (hf : SplitForks P q) (hq : 6 ≤ q)
    (ha : ∀ i < q, ¬ FreePos P i) :
    TwoSidedRecovery P (q/2) ∨ TwoSidedRecovery (P.suffix (q/2)) ((q+1)/2) :=
  hf _ _ (by omega) (by omega) (by omega) (fun i hi => ha (q/2+i) (by omega))

theorem formal_split_spaced {m l : ℕ → ℕ} (hn : 1 ≤ n) (h : Valid ((r+1)+(s+1)) P)
    (hi : IdentityOnLines ((r+1)+(s+1)) P g)
    (ha : ∀ i < s+1, ¬ FreePos (P.suffix (r+1)) i)
    (hl : Spaced (P.suffix 1) r m)
    (hr : Spaced ((P.suffix (r+1)).suffix 1) s l) :
    action ((r+1)+(s+1)) P g = 0 := by
  by_contra he
  have hv := h.prefix (by omega : r+1 ≤ (r+1)+(s+1))
  exact (split_recovery h hi he ha).elim (fun hh => spaced_exclude hn hv hl (hh.front hv))
    (spaced_exclude hn (h.suffix (le_refl _)) hr)

theorem split_three_tail (hn : 1 ≤ n) (h : Valid (r+3) P)
    (hi : IdentityOnLines (r+3) P g)
    (ha : ∀ i < 3, ¬ PlaneOrNonalgebraic ((P.suffix r).graph i) ((P.suffix r).p (i+1)))
    (hl : ¬ Recovers P r) : action (r+3) P g = 0 := by
  by_contra he
  exact hl (recover_opposite hn h hi he (by decide) le_rfl
    (fun i hi hp => ha i hi (.inr hp)) (fun i hi hf => ha i hi (.inl hf)))

end Ivrii.Formal
