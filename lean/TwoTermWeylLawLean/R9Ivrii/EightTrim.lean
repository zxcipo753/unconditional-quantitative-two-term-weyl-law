module
public import TwoTermWeylLawLean.R9Ivrii.FreeThird
public import TwoTermWeylLawLean.R9Ivrii.UniqueNonalg

/-! # Obstructions on either side of a short cyclic cut -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc
variable {n q : ℕ} {P : Path n} {g : Motion n} {e a f k : Axes n} {b c d t : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)
local notation "ι" => algebraMap (R n) (PhaseFrac n)

variable {r s j : ℕ}

theorem Eight.shift (h : Eight P g) (r : ℕ) :
    ∃ Q, Eight Q g ∧ ∀ i < 8, FreePos Q i ↔ FreePos P ((r+i)%8) := by
  obtain ⟨F,rfl,hv,hs⟩ := h.slide
  have ht : Slides F g := ⟨hv,hs⟩
  refine ⟨F r,hv r,fun i hi => ?_⟩
  rw [← ht.free_mod (r+i)]
  unfold FreePos
  rw [ht.point r hi]

theorem Eight.trim (h : Eight P g) (hn : 1 ≤ n)
    (hr : r+s = 8) (hs : 1 ≤ s) (hs' : s ≤ 3) (hj : j+q ≤ r)
    (ha : s = 1 ∨ ∀ i, r ≤ i → i < 8 → ¬ FreePos P i)
    (hl : ∀ i < j, FreePos P i) (ht : ∀ i, j+q ≤ i → i < r → FreePos P i) :
    Recovers (P.back (j+q)) q := by
  have hv : Valid (r+s) P := hr.symm ▸ h.valid
  have hx : Recovers P r := by
    rcases ha with rfl|ha
    · obtain rfl : r = 7 := by omega
      obtain ⟨e,b,hb,hc,hj'⟩ := h.valid.full
      have hs₀ : Start P e b := ⟨hb,hc,hj'⟩
      exact ⟨e,b,hs₀,orientation_at_cut (PhaseFrac n) hn h.valid h.closes h.nonzero hs₀⟩
    exact recover_opposite hn hv (by rw [hr]; exact h.closes)
      (by rw [hr]; exact h.nonzero) hs hs' (fun i hi => h.nonlinear hn (r+i) (by omega))
      (fun i hi => ha (r+i) (by omega) (by omega))
  have hq := hv.prefix (by omega : r ≤ r+s)
  have hv' := (hq.prefix hj).back
  exact ((hx.trim hq hj ht).reverse (hq.prefix hj)).trim hv' (by omega : q ≤ j+q)
    (fun i hi hi' => by
      unfold FreePos
      rw [P.back_contact hi']
      exact hl _ (by omega))

theorem Eight.short (h : Eight P g) (hn : 1 ≤ n)
    (hr : r+s = 8) (hs : 1 ≤ s) (hs' : s ≤ 3) (hj : j+3 ≤ r)
    (ha : s = 1 ∨ ∀ i, r ≤ i → i < 8 → ¬ FreePos P i)
    (hl : ∀ i < j, FreePos P i) (ht : ∀ i, j+3 ≤ i → i < r → FreePos P i) : False := by
  obtain ⟨e,b,he,hy⟩ := h.trim hn hr hs hs' hj ha hl ht
  exact three_nonplanar hn (((h.valid.prefix (by omega : j+3 ≤ 8)).back).prefix
    (by omega : 3 ≤ j+3)) he (h.nonlinear hn (j+3-(1+1)) (by omega)) hy

theorem four_mixed_exclude (hn : 1 ≤ n) (h : Valid 4 P) (hx : Recovers P 4)
    (hp : ∀ i < 4, ¬ IsHyperplaneStep P i)
    (ha : ¬ FreePos P 0) (hd : ¬ FreePos P 3)
    (hm : (FreePos P 1 ∧ ¬ FreePos P 2) ∨ (¬ FreePos P 1 ∧ FreePos P 2)) : False := by
  have alg (i) (hi : i < 4) (hf : ¬ FreePos P i) :
      ¬ PlaneOrNonalgebraic (P.graph i) (P.p (i+1)) := fun he => he.elim hf (hp i hi)
  rcases hm with ⟨hb,hc⟩|⟨hb,hc⟩
  · refine free_third_exclude hn h.back (hx.reverse h) ?_ (hp 1 (by decide)) hb
      (alg 0 (by decide) ha)
    intro i hi
    interval_cases i
    · exact alg 3 (by decide) hd
    · exact alg 2 (by decide) hc
  refine free_third_exclude hn h hx ?_ (hp 2 (by decide)) hc (alg 3 (by decide) hd)
  intro i hi
  interval_cases i
  · exact alg 0 (by decide) ha
  · exact alg 1 (by decide) hb

theorem Eight.mixed (h : Eight P g) (hn : 1 ≤ n)
    (hr : r+s = 8) (hs : 1 ≤ s) (hs' : s ≤ 3) (hj : j+4 ≤ r)
    (ha : s = 1 ∨ ∀ i, r ≤ i → i < 8 → ¬ FreePos P i)
    (hl : ∀ i < j, FreePos P i) (ht : ∀ i, j+4 ≤ i → i < r → FreePos P i)
    (h0 : ¬ FreePos P j) (h3 : ¬ FreePos P (j+3))
    (hm : (FreePos P (j+1) ∧ ¬ FreePos P (j+2)) ∨ (¬ FreePos P (j+1) ∧ FreePos P (j+2))) :
    False := by
  have hv := ((h.valid.prefix (by omega : j+4 ≤ 8)).back).prefix (by omega : 4 ≤ j+4)
  have he (i) (hi : i < 4) : FreePos (P.back (j+4)) i ↔ FreePos P (j+(3-i)) := by
    unfold FreePos
    rw [P.back_contact (by omega : i < j+4),show j+4-(i+1) = j+(3-i) by omega]
  apply four_mixed_exclude hn hv (h.trim hn hr hs hs' hj ha hl ht)
  · intro i hi
    unfold IsHyperplaneStep
    rw [P.back_contact (by omega : i < j+4)]
    exact h.nonlinear hn _ (by omega)
  · exact fun hf => h3 ((he 0 (by decide)).mp hf)
  · exact fun hf => h0 ((he 3 (by decide)).mp hf)
  rw [he 1 (by decide),he 2 (by decide)]
  exact hm.elim (fun hh => .inr hh.symm) (fun hh => .inl hh.symm)

end Ivrii.Formal
