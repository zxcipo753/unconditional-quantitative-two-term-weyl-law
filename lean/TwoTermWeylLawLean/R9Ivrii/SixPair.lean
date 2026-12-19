module
public import TwoTermWeylLawLean.R9Ivrii.SixShift

/-! # A period-six counterexample has at most one free position -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc RegularWord
variable {n : ℕ} {P : Path n} {g : Motion n} {e a : Axes n} {b c : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)
local notation "ι" => algebraMap (R n) (PhaseFrac n)

theorem Six.first (h : Six P g) (hn : 1 ≤ n) (hl : FreePos P 1) (hr : FreePos P 4) :
    ¬ LightMark (P.p 1) := by
  obtain ⟨e,b,hs,hx⟩ := h.prefix hn hr
  have hv := h.valid.prefix (by decide : 4 ≤ 6)
  obtain ⟨a,c,ha,hc,hj⟩ := hv.full_at 4 le_rfl
  have hb : Start (P.back 4) a c := ⟨ha,hc,hj⟩
  have hm := (reversed_field (PhaseFrac n) hv hs.first hs.chart ha hc).2.mp hx
  apply free_four_forces hn hv.back hb _ (h.nonlinear hn 1 (by decide)) hl hm
  intro i hi
  interval_cases i
  · exact fun h' => h'.elim (h.separate hn hr).2 (h.nonlinear hn 3 (by decide))
  · have he : ¬ FreePos P 2 := fun he => by
      have := h.opposite hn (by decide : 1 < 6) (by decide : 2 < 6) hl he
      omega
    exact fun h' => h'.elim he (h.nonlinear hn 2 (by decide))

theorem Six.next (h : Six P g) : ∃ s, Six (P.cycle 5 g s) g := by
  obtain ⟨s,hs⟩ := h.closes.2
  refine ⟨s,h.valid.cycle h.closes.1 hs,cycle_identity _ _ _ _,?_⟩
  rw [cycle_action (q := 5) h.valid h.closes.1 hs]
  exact h.nonzero

theorem Six.fourth (h : Six P g) (hn : 1 ≤ n) (hl : FreePos P 1) (hr : FreePos P 4) :
    ¬ LightMark (P.p 4) := by
  obtain ⟨_,h1⟩ := h.next
  obtain ⟨_,h2⟩ := h1.next
  obtain ⟨_,h3⟩ := h2.next
  exact h3.first hn hr (g.inverse.independent_apply hl)

theorem Six.high (h : Six P g) (hn : 1 ≤ n) (i : ℕ) (hi : i < 6)
    (hl : ¬ LightMark (P.p (i+1))) : HighMirror (P.graph i) := by
  have hv := h.valid.suffix (show i+1 ≤ 6 from hi)
  have hp : ¬ PlaneOrNonalgebraic (P.graph i) (P.p (i+1)) := by
    intro ha
    exact ha.elim (fun he => hl (.inl he)) (h.nonlinear hn i hi)
  exact (hv.high_or_light hp).resolve_right hl

theorem Six.no_opposite (h : Six P g) (hn : 1 ≤ n) (hl : FreePos P 1) (hr : FreePos P 4) :
    False := by
  obtain ⟨e,b,hs,hx⟩ := h.prefix hn hr
  have hv := h.valid.prefix (by decide : 4 ≤ 6)
  obtain ⟨a,c,ha,hc,hj⟩ := hv.full_at 4 le_rfl
  have hb : Start (P.back 4) a c := ⟨ha,hc,hj⟩
  have hm := (reversed_field (PhaseFrac n) hv hs.first hs.chart ha hc).2.mp hx
  exact free_four_exclude hv.back hb
    (h.high hn 3 (by decide) (h.fourth hn hl hr))
    (h.high hn 2 (by decide) (h.reverse.fourth hn hr hl))
    ((h.valid.nonalgebraic_at (by decide : 1 < 6)).mpr hl)
    (h.high hn 0 (by decide) (h.first hn hl hr)) hm

theorem formal_six_pair (hn : 1 ≤ n) (h : Valid 6 P) (hi : IdentityOnLines 6 P g)
    {i j : ℕ} (hi' : i < 6) (hj : j < 6) (hne : i ≠ j)
    (ha : PlaneOrNonalgebraic (P.graph i) (P.p (i+1)))
    (hb : PlaneOrNonalgebraic (P.graph j) (P.p (j+1))) : action 6 P g = 0 := by
  by_contra hh
  have H : Six P g := ⟨h,hi,hh⟩
  have hl : FreePos P i := ha.resolve_right (H.nonlinear hn i hi')
  have hr : FreePos P j := hb.resolve_right (H.nonlinear hn j hj)
  have hs := (H.opposite hn hi' hj hl hr).resolve_left hne
  obtain ⟨Q,hq,hf⟩ := H.shift (i+5)
  exact hq.no_opposite hn (hf 1 (by decide) (by rwa [show (i+5+1)%6 = i by omega]))
    (hf 4 (by decide) (by rwa [show (i+5+4)%6 = j by omega]))

end Ivrii.Formal
