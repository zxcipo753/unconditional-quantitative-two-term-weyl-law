module
public import TwoTermWeylLawLean.R9Ivrii.FiniteSection
public import Mathlib.Dynamics.Ergodic.Conservative

/-! ## Recurrence rules out summable flights, §18.3

The measurable self-map agrees with the genuine collision map at every
outgoing transverse state. The choice on its complement does not affect
an infinite regular itinerary. Invariance of the specified section
measure is a separate input to the last lemma. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace Ivrii

variable {d : ℕ} {Ω : Set (E d)} {z : State d}

def regularStep (Ω : Set (E d)) := {z | z ∈ sectionSpace Ω ∧ Transverse Ω z}

def regularMap (Ω : Set (E d)) : State d → State d := by
  classical
  exact (regularStep Ω).piecewise (B Ω) id

theorem regularMap_apply (hz : z ∈ sectionSpace Ω) (ht : Transverse Ω z) :
    regularMap Ω z = B Ω z := by
  classical
  simp [regularMap,Set.piecewise,show z ∈ regularStep Ω from ⟨hz,ht⟩]

theorem Domain.step_measurable (h : Domain ∞ Ω) : MeasurableSet (regularStep Ω) := by
  let U := interior {y | y ∈ sectionSpace Ω → Transverse Ω y}
  have he : regularStep Ω = sectionSpace Ω ∩ U := by
    ext y
    constructor
    · rintro ⟨hy,ht⟩
      obtain ⟨b,_,hb⟩ := ht.extension h hy
      exact ⟨hy,mem_interior_iff_mem_nhds.mpr (hb.mono fun _ h' hs => (h' hs).1)⟩
    · rintro ⟨hy,hU⟩
      have hh : y ∈ {w | w ∈ sectionSpace Ω → Transverse Ω w} := interior_subset hU
      exact ⟨hy,hh hy⟩
  rw [he]
  exact h.section_measurable.inter isOpen_interior.measurableSet

theorem Domain.collision_continuous (h : Domain ∞ Ω) : ContinuousOn (B Ω) (regularStep Ω) := by
  rintro y ⟨hy,ht⟩
  obtain ⟨b,hb,hb'⟩ := ht.extension h hy
  apply hb.continuousAt.continuousWithinAt.congr_of_eventuallyEq
  · filter_upwards [mem_nhdsWithin_of_mem_nhds hb', self_mem_nhdsWithin] with z hz h'
    exact (hz h'.1).2.symm
  · exact (hb'.self_of_nhds hy).2.symm

theorem Domain.regularMap_measurable (h : Domain ∞ Ω) : Measurable (regularMap Ω) := by
  classical
  exact h.collision_continuous.measurable_piecewise continuous_id.continuousOn h.step_measurable

theorem Accumulates.tail (ha : Accumulates Ω z) : Accumulates Ω (B Ω z) := by
  obtain ⟨ht,hs⟩ := ha
  constructor
  · intro i
    rw [← Function.iterate_succ_apply]
    exact ht _
  · simpa only [Function.iterate_succ_apply] using (summable_nat_add_iff 1).mpr hs

theorem Accumulates.regular (ha : Accumulates Ω z) (hz : z ∈ sectionSpace Ω) (k : ℕ) :
    Regular Ω k z := ⟨hz,fun i _ => ha.1 i⟩

theorem Accumulates.iterate (ha : Accumulates Ω z) (h : Domain ∞ Ω)
    (hz : z ∈ sectionSpace Ω) (k : ℕ) : (regularMap Ω)^[k] z = (B Ω)^[k] z := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    exact regularMap_apply ((ha.regular hz k).section h) (ha.1 k)

theorem Accumulates.nonrecurrent (ha : Accumulates Ω z)
    (h : Domain ∞ Ω) (hz : z ∈ sectionSpace Ω) :
    ¬∀ s ∈ 𝓝 z, ∃ᶠ n in atTop, (regularMap Ω)^[n] z ∈ s := by
  intro hr
  have ht : Transverse Ω z := ha.1 0
  obtain ⟨τ,hτ,he,hu⟩ := ht.roof h hz
  let δ := flight Ω z / 2
  have hd : 0 < δ := half_pos ht.1.positive
  have hd' : δ < τ z := he.symm ▸ half_lt_self ht.1.positive
  have hf := hr _ (inter_mem hu (hτ.continuousAt.preimage_mem_nhds (lt_mem_nhds hd')))
  have hs : ∀ᶠ n in atTop, flight Ω ((B Ω)^[n] z) < δ :=
    ha.2.tendsto_atTop_zero.eventually (gt_mem_nhds hd)
  obtain ⟨n,⟨hn,hδ⟩,hn'⟩ := (hf.and_eventually hs).exists
  rw [ha.iterate h hz n] at hn hδ
  have hh : δ < τ ((B Ω)^[n] z) := hδ
  rw [(hn ((ha.regular hz n).section h)).1] at hh
  exact not_lt_of_ge hh.le hn'

def accumulatingSection (Ω : Set (E d)) :=
  {z | z ∈ sectionSpace Ω ∧ Accumulates Ω z}

theorem accumulatingSection_null (h : Domain ∞ Ω)
    (hm : Conservative (regularMap Ω) (sectionMeasure Ω)) :
    sectionMeasure Ω (accumulatingSection Ω) = 0 := by
  have hh : ∀ᵐ z ∂sectionMeasure Ω, z ∉ accumulatingSection Ω := by
    filter_upwards [hm.ae_frequently_mem_of_mem_nhds] with z hz
    exact fun ha => ha.2.nonrecurrent h ha.1 hz
  simp only [ae_iff,not_not] at hh
  exact hh

theorem accumulatingSection_null_of_invariant (h : Domain ∞ Ω)
    (hi : (sectionMeasure Ω).map (regularMap Ω) = sectionMeasure Ω) :
    sectionMeasure Ω (accumulatingSection Ω) = 0 := by
  have hm : MeasurePreserving (regularMap Ω) (sectionMeasure Ω) (sectionMeasure Ω) :=
    ⟨h.regularMap_measurable,hi⟩
  let _ := h.section_finite
  exact accumulatingSection_null h hm.conservative

end Ivrii
