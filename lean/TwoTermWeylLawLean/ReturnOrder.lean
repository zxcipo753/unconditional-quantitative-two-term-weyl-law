module

public import TwoTermWeylLawLean.ReturnGerm

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl

variable {d q L : ℕ} {Ω : Set (V d)} {o : Orbit d} {z : State d}

/-- A return on the q-th flight forces the next transverse contact to
be the original first contact. The time of return is not fixed. -/
theorem Regular.next_same (h : Regular Ω z o) (ho : IsOpen Ω) {s : ℝ}
    (hi : s ∈ Ico (o.t q) (o.t (q+1))) (he : o.atFlight q s = z.1)
    (hv : o.u q = z.2.val) :
    o.y (q+1) = o.y 1 ∧ o.u (q+1) = o.u 1 := by
  have hline (t : ℝ) : o.atFlight q (s+t) = o.atFlight 0 t := by
    rw [h.initialLine,← he,← hv,Orbit.atFlight,Orbit.atFlight]
    module
  have hp := h.2.2.1
  have he₁ : o.atFlight 0 (o.t 1) = o.y 1 := by simpa using h.endpt 0
  have ht : o.t (q+1) = s + o.t 1 := by
    rcases lt_trichotomy (o.t (q+1)) (s + o.t 1) with hl|heq|hl
    · have ht' : o.t (q+1) - s ∈ Ioo (o.t 0) (o.t (0+1)) := by
        rw [zero_add]
        exact ⟨h.2.1.trans (sub_pos.mpr hi.2),by linarith⟩
      have ha := h.openFlight 0 _ ht'
      rw [← hline,add_sub_cancel, h.endpt] at ha
      exact (h.outside ho _ ha).elim
    · exact heq
    · have ha := h.openFlight q (s + o.t 1) ⟨lt_of_le_of_lt hi.1 (lt_add_of_pos_right _ hp),hl⟩
      rw [hline,he₁] at ha
      exact (h.outside ho _ ha).elim
  have hy : o.y (q+1) = o.y 1 := by rw [← h.endpt,ht,hline,he₁]
  exact ⟨hy,by rw [h.step,h.turn 1,sub_self,h.2.2.2.2.1,hv,hy]⟩

namespace Variation

def periodicRecords (Ω : Set (V d)) (q : ℕ) : Set (Logbook d) :=
  {x | ∃ (z : State d) (o : Orbit d) (s r : ℝ), Regular Ω z o ∧ 0 < r ∧
    s ∈ Ico (o.t q) (o.t (q+1)) ∧ o.atFlight q s = z.1 ∧ o.u q = z.2.val ∧
    x = recordPath z o r}

/-- The pointwise finite-order condition in outgoing coordinates
pulled back to interior position and nonzero velocity. -/
def Nonflat (Ω : Set (V d)) (q : ℕ) : Prop :=
  ∀ x ∈ periodicRecords Ω q, ∃ j : ℕ, 0 < j ∧ iteratedFDeriv ℝ j (sectionDefect Ω q x) x.1 ≠ 0

theorem records_germ (hΩ : Domain Ω) {x : Logbook d} (hx : x ∈ periodicRecords Ω q) :
    ContDiffAt ℝ ∞ (sectionDefect Ω q x) x.1 ∧
    ∀ᶠ y in 𝓝[periodicRecords Ω q] x, sectionDefect Ω q x y.1 = 0 := by
  apply defect_germ hΩ _ _ hx
  · rintro _ ⟨z,o,s,r,h,hr,_,_,_,rfl⟩
    exact record_history h hr _
  · rintro _ ⟨z,o,s,r,h,_,hi,he,hv,rfl⟩
    obtain ⟨hy,hu⟩ := h.next_same hΩ.2.2.1 hi he hv
    simp [recordPath,hy,hu]

theorem record_projection_null (hΩ : Domain Ω) (hn : Nonflat Ω q) :
    Impact.ambient d (Prod.fst '' periodicRecords Ω q) = 0 := by
  unfold Impact.ambient
  apply nonflat_projection (F := Phase d) _ continuous_fst
  intro x hx
  obtain ⟨j,_,hj⟩ := hn x hx
  obtain ⟨hd,he⟩ := records_germ hΩ hx
  exact ⟨sectionDefect Ω q x,j,hd.of_le (by simp),he,hj⟩

theorem section_null (hΩ : Domain Ω) (hn : Nonflat Ω q) (L : ℕ) :
    liouville Ω (nearSection Ω L 0 q) = 0 := by
  apply cone_null (BorelFlight.section_measurable hΩ.2.2.1 L q 0)
    (record_projection_null hΩ hn)
  rintro z ⟨o,h,s,_,_,hi,hg⟩ r hr _
  unfold gap at hg
  have hx : ‖o.atFlight q s - z.1‖ ≤ 0 := by linarith [norm_nonneg (o.u q - z.2.val)]
  have hv : ‖o.u q - z.2.val‖ ≤ 0 := by linarith [norm_nonneg (o.atFlight q s - z.1)]
  exact ⟨recordPath z o r,⟨z,o,s,r,h,hr,hi,sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm hx (norm_nonneg _))),sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm hv (norm_nonneg _))),rfl⟩,rfl⟩

end Variation

theorem theoremA_of_nonflat
    (h : ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω → ∀ q, 3 ≤ q → Variation.Nonflat Ω q) :
    TheoremA :=
  theoremA_iff_higher.mpr fun d Ω hΩ L q hq => Variation.section_null hΩ (h d Ω hΩ q hq) L

end Weyl
