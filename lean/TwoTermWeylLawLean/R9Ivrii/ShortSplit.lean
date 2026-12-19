module
public import TwoTermWeylLawLean.R9Ivrii.Dynamical.PeriodSix

/-! # Short algebraic blocks force recovery on the opposite interval -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc
variable {n q : ℕ} {P : Path n} {g : Motion n} {e a f k : Axes n} {b c d t : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)
local notation "ι" => algebraMap (R n) (PhaseFrac n)


variable {r s : ℕ}

theorem Recovers.reverse (hr : Recovers P q) (h : Valid q P) : Recovers (P.back q) q := by
  obtain ⟨e,b,hs,hx⟩ := hr
  obtain ⟨a,c,ha,hc,hj⟩ := h.full_at q le_rfl
  exact ⟨a,c,⟨ha,hc,hj⟩,(reversed_field (PhaseFrac n) h hs.first hs.chart ha hc).2.mp hx⟩

theorem Recovers.at_start (hr : Recovers P q) (h : Valid q P) (hs : Start P e b) :
    scale ι (P.u 0) e ∈ cut (PhaseFrac n) b P q := by
  obtain ⟨a,c,ht,hx⟩ := hr.reverse h
  exact (reversed_field (PhaseFrac n) h hs.first hs.chart ht.first ht.chart).2.mpr hx

theorem Recovers.trim (hr : Recovers P q) (h : Valid q P) (hle : r ≤ q)
    (hf : ∀ i, r ≤ i → i < q → FreePos P i) : Recovers P r := by
  obtain ⟨e,b,hs,hx⟩ := hr
  exact ⟨e,b,hs,strip_nonalgebraic_orientation (PhaseFrac n) h hs.first hs.chart hs.jac
    hle (fun i hi hj => .inl (hf i hi hj)) hx⟩

theorem recover_opposite (hn : 1 ≤ n) (h : Valid (r+s) P) (hi : IdentityOnLines (r+s) P g)
    (he : action (r+s) P g ≠ 0) (hs : 1 ≤ s) (hs' : s ≤ 3)
    (hp : ∀ i < s, ¬ IsHyperplaneStep (P.suffix r) i)
    (ha : ∀ i < s, ¬ FreePos (P.suffix r) i) : Recovers P r := by
  rcases split_recovery h hi he ha with ⟨a,c,ht,hx⟩|⟨a,c,ht,hx⟩
  · obtain ⟨e,b,hb,hl,hj⟩ := h.full
    exact ⟨e,b,⟨hb,hl,hj⟩,(reversed_field (PhaseFrac n) (h.prefix (by omega : r ≤ r+s))
      hb hl ht.first ht.chart).2.mpr hx⟩
  have hv := h.suffix (le_refl (r+s))
  exfalso
  interval_cases s
  · exact single_mark_nonsquare (PhaseFrac n) hn hv ht.first ht.chart hx
  · exact two_marks_nonsquare (PhaseFrac n) hn hv ht.first ht.chart ht.jac hx
  · exact three_nonplanar hn hv ht (hp 1 (by decide)) hx

structure Seven (P : Path n) (g : Motion n) : Prop where
  valid : Valid 7 P
  closes : IdentityOnLines 7 P g
  nonzero : action 7 P g ≠ 0

theorem Seven.nonlinear (h : Seven P g) (hn : 1 ≤ n) (i : ℕ) (hi : i < 7) :
    ¬ IsHyperplaneStep P i := by
  intro hh
  obtain ⟨A,b,hA,hb,he⟩ := push_hyperplane (q := 6) h.valid h.closes hi hh
  exact h.nonzero (he.symm.trans (formal_six hn hA hb))

theorem Seven.reverse (h : Seven P g) : Seven (P.back 7) g.inverse := by
  refine ⟨h.valid.back,reverse_identity (q := 6) h.valid h.closes,?_⟩
  rw [reverse_action h.closes]
  exact neg_ne_zero.mpr h.nonzero

theorem Seven.next (h : Seven P g) : ∃ s, Seven (P.cycle 6 g s) g := by
  obtain ⟨s,hs⟩ := h.closes.2
  refine ⟨s,h.valid.cycle h.closes.1 hs,cycle_identity _ _ _ _,?_⟩
  rw [cycle_action (q := 6) h.valid h.closes.1 hs]
  exact h.nonzero

theorem Seven.forbidden (h : Seven P g) (hn : 1 ≤ n) {j : ℕ}
    (hr : r+s = 7) (hs : 1 ≤ s) (hs' : s ≤ 3) (hj : j+3 ≤ r)
    (ha : ∀ i, r ≤ i → i < 7 → ¬ FreePos P i)
    (hl : ∀ i < j, FreePos P i) (ht : ∀ i, j+3 ≤ i → i < r → FreePos P i) : False := by
  have hv : Valid (r+s) P := hr.symm ▸ h.valid
  have hx : Recovers P r := recover_opposite hn hv (by rw [hr]; exact h.closes)
    (by rw [hr]; exact h.nonzero) hs hs' (fun i hi => h.nonlinear hn (r+i) (by omega))
    (fun i hi => ha (r+i) (by omega) (by omega))
  have hq := hv.prefix (by omega : r ≤ r+s)
  have hv' := (hq.prefix hj).back
  have hh := ((hx.trim hq hj ht).reverse (hq.prefix hj)).trim hv' (by omega : 3 ≤ j+3)
    (fun i hi hi' => by
      unfold FreePos
      rw [P.back_contact hi']
      exact hl _ (by omega))
  obtain ⟨e,b,he,hy⟩ := hh
  exact three_nonplanar hn (hv'.prefix (by omega : 3 ≤ j+3)) he
    (h.nonlinear hn (j+3-(1+1)) (by omega)) hy

end Ivrii.Formal
