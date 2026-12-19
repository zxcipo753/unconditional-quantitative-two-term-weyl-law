module

public import TwoTermWeylLawLean.CompleteRays

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl

variable {d L q : ℕ} {Ω : Set (V d)} {z : State d} {o : Orbit d}

theorem Regular.first_turn (h : Regular Ω z o) : o.u 1 ≠ z.2.val := by
  have ha := h.incidence 1
  rw [sub_self,h.2.2.2.2.1] at ha
  have ht := h.turn 1
  rw [sub_self,h.2.2.2.2.1] at ht
  intro he
  have hh := congrArg (fun v => ⟪v,normal Ω (o.y 1)⟫) ht
  simp only [he,reflect,inner_sub_left,real_inner_smul_left,h.unitNormal] at hh
  linarith

theorem spatial_one_null (hΩ : Domain Ω) : liouville Ω (spatial Ω 1) = 0 := by
  refine cone_null (spatial_measurable hΩ.2.2.1 1) (Variation.changed_null hΩ 1) ?_
  rintro z ⟨o,h,s,_,he⟩ r hr _
  exact ⟨Variation.recordPath z o r,Variation.record_loop h hr le_rfl he h.first_turn,rfl⟩

theorem Regular.two_retraces (h : Regular Ω z o) {s : ℝ}
    (hs : o.t 2 ≤ s) (hx : o.atFlight 2 s = z.1) (hv : o.u 2 = z.2.val) :
    ∃ t : ℝ, o.atFlight 1 t = z.1 := by
  have hy : o.y 1 = z.1 + o.t 1 • z.2.val := by
    rw [← h.initialLine]
    simpa using (h.endpt 0).symm
  have he : o.y 2 = o.y 1 + (o.t 2 - o.t 1) • o.u 1 := (h.endpt 1).symm
  rw [Orbit.atFlight,hv,he,hy] at hx
  let a := o.t 1 + (s - o.t 2)
  have ha : 0 < a := add_pos_of_pos_of_nonneg h.2.2.1 (sub_nonneg.mpr hs)
  let b := o.t 2 - o.t 1
  have hb : 0 < b := sub_pos.mpr (h.mono (by decide))
  have hsum : b • o.u 1 = -(a • z.2.val) := by
    have hzero : b • o.u 1 + a • z.2.val = 0 := by
      calc
        _ = z.1 + o.t 1 • z.2.val + (o.t 2 - o.t 1) • o.u 1 +
            (s - o.t 2) • z.2.val - z.1 := by unfold a b; module
        _ = 0 := sub_eq_zero.mpr hx
    exact eq_neg_of_add_eq_zero_left hzero
  have hba : b = a := by
    have hn := congrArg norm hsum
    simpa only [norm_smul,h.speed,norm_neg,Real.norm_eq_abs,abs_of_pos ha,abs_of_pos hb,
      show ‖z.2.val‖ = 1 by simp,mul_one] using hn
  have hu : o.u 1 = -z.2.val := by
    rw [hba,← smul_neg] at hsum
    exact smul_right_injective _ ha.ne' hsum
  refine ⟨o.t 1 + o.t 1,?_⟩
  rw [Orbit.atFlight,hy,hu]
  module

theorem small_period_null (hΩ : Domain Ω) (hq : q ∈ Icc 1 2) (L : ℕ) :
    liouville Ω (nearSection Ω L 0 q) = 0 := by
  apply cone_null (BorelFlight.section_measurable hΩ.2.2.1 L q 0)
    (Variation.changed_null hΩ 1)
  rintro z ⟨o,h,s,_,_,hi,hg⟩ r hr _
  unfold gap at hg
  have hx := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (by linarith [norm_nonneg (o.u q - z.2.val)] :
      ‖o.atFlight q s - z.1‖ ≤ 0) (norm_nonneg _)))
  have hv := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (by linarith [norm_nonneg (o.atFlight q s - z.1)] :
      ‖o.u q - z.2.val‖ ≤ 0) (norm_nonneg _)))
  have hh : q = 1 ∨ q = 2 := by rw [mem_Icc] at hq; omega
  rcases hh with rfl|rfl
  · exact (h.first_turn hv).elim
  · obtain ⟨t,ht⟩ := h.two_retraces hi.1 hx hv
    exact ⟨Variation.recordPath z o r,Variation.record_loop h hr le_rfl ht h.first_turn,rfl⟩

theorem theoremA_iff_higher : TheoremA ↔ ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
    ∀ L q : ℕ, 3 ≤ q → liouville Ω (nearSection Ω L 0 q) = 0 := by
  rw [theoremA_iff_regular]
  constructor
  · intro h d Ω hΩ L q hq
    apply measure_mono_null _ (h d Ω hΩ)
    rintro z ⟨o,ho,s,_,_,hi,hg⟩
    by_contra hn
    exact (gap_positive hΩ.2.2.1 ho hn q (by omega) s ⟨hi.1,hi.2.le⟩).not_ge hg
  · intro h d Ω hΩ
    have hi : {z | RegularReturn Ω z} ⊆ ⋃ L : ℕ, ⋃ q ∈ Icc 1 L, nearSection Ω L 0 q := by
      rintro z ⟨o,ho,q,hq,s,hs,hx,hv⟩
      obtain ⟨k,hk⟩ := exists_nat_gt s
      have hp := ho.2.2.1.trans_le ((ho.mono.monotone
        (by exact_mod_cast hq : (1 : ℤ) ≤ q)).trans hs.1)
      exact mem_iUnion.mpr ⟨max k q,mem_biUnion (mem_Icc.mpr ⟨hq,le_max_right _ _⟩)
        ⟨o,ho,s,hp,hk.le.trans (by exact_mod_cast le_max_left k q),hs,by simp [gap,hx,hv]⟩⟩
    refine measure_mono_null hi (measure_iUnion_null fun L =>
      measure_iUnion_null fun q => measure_iUnion_null fun hq => ?_)
    by_cases h₃ : 3 ≤ q
    · exact h d Ω hΩ L q h₃
    · exact small_period_null hΩ ⟨hq.1,by omega⟩ L

end Weyl
