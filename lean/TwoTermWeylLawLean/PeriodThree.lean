module

public import TwoTermWeylLawLean.TriangleDomains
public import TwoTermWeylLawLean.TriangleFull

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl

open Variation

variable {d : ℕ} {Ω : Set (V d)}

namespace Triangle

/-- Remove the first-order exceptional projection twice. On the first
stratum the curvature identity holds. On the second it can be
differentiated with respect to the incoming velocity at fixed A. -/
theorem no_second_stratum (hΩ : Domain Ω) {x : Logbook d}
    (hx : x ∈ strata Prod.fst (periodicRecords Ω 3) 2) : False := by
  let S := periodicRecords Ω 3
  let T := strata Prod.fst S 1
  have h₁ : x ∈ T := hx.1
  have hxS : x ∈ S := h₁.1
  obtain ⟨F,hc,he⟩ := local_chart hΩ hxS
  have hxC := hc.self_of_nhds
  have hst : T ⊆ S := strata_sub _ _ 1
  have hid : ∀ᶠ y in 𝓝[T] x, identityAt Ω (F y.1) := by
    filter_upwards [self_mem_nhdsWithin,continuous_fst.continuousWithinAt.eventually hc,
      (eventually_eventually_nhdsWithin.mpr he).filter_mono (nhdsWithin_mono x hst)]
        with y hy hyC hyE
    exact full_curvature hΩ (hst hy) hy.2 hyE hyC
  obtain ⟨_,s,t,j,ha,hv⟩ := realize hΩ hxS h₁.2 he hxC 0 (normal Ω (F x.1).A)
    (inner_zero_right _)
  have hr := (he.self_of_nhdsWithin hxS).1
  have hd := t.curvature_derivative hΩ hr hx.2 hid ha hv
  exact breaks hΩ hr (hid.self_of_nhdsWithin h₁) j hv hd

theorem records_null (hΩ : Domain Ω) :
    Impact.ambient d (Prod.fst '' periodicRecords Ω 3) = 0 := by
  unfold Impact.ambient
  refine measure_mono_null ?_ (strata_exception ((volume : Measure (V d)).prod volume) Prod.fst
    (periodicRecords Ω 3) 2)
  exact image_mono fun _ hy => ⟨hy,fun hh => no_second_stratum hΩ hh⟩

end Triangle

/-- Period-three nullity in every dimension, with no convexity, curvature
sign or nonflatness assumption. -/
theorem period_three_null (hΩ : Domain Ω) (L : ℕ) :
    liouville Ω (nearSection Ω L 0 3) = 0 := by
  apply cone_null (BorelFlight.section_measurable hΩ.2.2.1 L 3 0) (Triangle.records_null hΩ)
  rintro z ⟨o,h,s,_,_,hi,hg⟩ r hr _
  unfold gap at hg
  have hx : ‖o.atFlight ((3 : ℕ) : ℤ) s - z.1‖ ≤ 0 := by
    linarith [norm_nonneg (o.u ((3 : ℕ) : ℤ) - z.2.val)]
  have hv : ‖o.u ((3 : ℕ) : ℤ) - z.2.val‖ ≤ 0 := by
    linarith [norm_nonneg (o.atFlight ((3 : ℕ) : ℤ) s - z.1)]
  exact ⟨recordPath z o r,⟨z,o,s,r,h,hr,hi,sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm hx (norm_nonneg _))),sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm hv (norm_nonneg _))),rfl⟩,rfl⟩

theorem theoremA_iff_four_up : TheoremA ↔ ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
    ∀ L q : ℕ, 4 ≤ q → liouville Ω (nearSection Ω L 0 q) = 0 := by
  rw [theoremA_iff_higher]
  constructor
  · exact fun h d Ω hΩ L q hq => h d Ω hΩ L q (by omega)
  · intro h d Ω hΩ L q hq
    rcases hq.eq_or_lt with he|hlt
    · subst q
      exact period_three_null hΩ L
    · exact h d Ω hΩ L q hlt

end Weyl
