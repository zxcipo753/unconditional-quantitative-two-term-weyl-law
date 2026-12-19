module

public import TwoTermWeylLawLean.FlowPrefix

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Impact

variable {d : ℕ} {Ω : Set (V d)} {T : ℝ}

/-- Estimate preimages by pulling a Borel test set back along terminal
free lines, cutting off at the closure of the domain before the pullback. -/
theorem flow_le (hΩ : Domain Ω) (ht : 0 ≤ T) {H : Set (State d)} (hm : MeasurableSet H) :
    liouville Ω (flow Ω T ⁻¹' H) ≤ liouville Ω H := by
  have ho := hΩ.2.2.1
  let K := H ∩ (closure Ω ×ˢ univ)
  have hk : MeasurableSet K := hm.inter (isClosed_closure.measurableSet.prod MeasurableSet.univ)
  have hc : Measurable (coast T : State d → State d) := by unfold coast; fun_prop
  have hz : entire d (singular Ω) = 0 := by
    have h := ordinary_null hΩ
    rw [liouville_eq,Measure.restrict_apply (BorelFlight.singular_measurable ho),
      inter_eq_left.mpr (show singular Ω ⊆ Ω ×ˢ univ from fun _ h => ⟨h.1,mem_univ _⟩)] at h
    exact h
  have hs : (flow Ω T ⁻¹' H) ∩ (Ω ×ˢ univ) ⊆
      singular Ω ∪ ⋃ n, entryLines Ω T (coast T ⁻¹' K) n := by
    rintro z ⟨hh,hx,_⟩
    by_cases hr : ∃ o, Regular Ω z o
    · obtain ⟨o,hr⟩ := hr
      obtain ⟨w,hw⟩ := reaches hr T
      obtain ⟨hy,n,a,hp,hl,he⟩ := hw.transit ht
      have hmem : w ∈ H := hw.eval ho ▸ (show flow Ω T z ∈ H from hh)
      refine Or.inr (mem_iUnion.mpr ⟨n,(z,a),⟨hp,hl,?_⟩,rfl⟩)
      change coast T (baseLine a) ∈ K
      exact he.symm ▸ (show w ∈ K from ⟨hmem,hy,mem_univ _⟩)
    exact Or.inl ⟨hx,hr⟩
  rw [liouville_eq,Measure.restrict_apply (flow_measurable ho T hm)]
  refine (measure_mono hs).trans ((measure_union_le _ _).trans ?_)
  rw [hz,zero_add]
  refine (transit_le hΩ T (hc hk)).trans ?_
  rw [coast_measure T hk,← liouville_eq]
  exact le_of_eq (closure_eq hΩ hm)

theorem forward_preserving (hΩ : Domain Ω) (ht : 0 ≤ T) :
    MeasurePreserving (flow Ω T) (liouville Ω) (liouville Ω) := by
  have : IsFiniteMeasure (liouville Ω) := finite_liouville hΩ.2.2.2.1
  have hm := flow_measurable hΩ.2.2.1 T
  refine ⟨hm,Measure.eq_of_le_of_measure_univ_eq (Measure.le_iff.mpr ?_) ?_⟩
  · intro H hH
    rw [Measure.map_apply hm hH]
    exact flow_le hΩ ht hH
  · rw [Measure.map_apply hm MeasurableSet.univ,preimage_univ]

theorem regular_ae (hΩ : Domain Ω) : ∀ᵐ z ∂liouville Ω, ∃ o, Regular Ω z o := by
  have hi : ∀ᵐ z ∂liouville Ω, z ∈ Ω ×ˢ univ := by
    rw [liouville_eq]
    exact ae_restrict_mem (hΩ.2.2.1.measurableSet.prod MeasurableSet.univ)
  have he : ∀ᵐ z ∂liouville Ω, z ∉ singular Ω :=
    ae_iff.mpr (by simpa only [not_not,Set.ofPred_mem_eq] using ordinary_null hΩ)
  filter_upwards [hi,he] with z hz hn
  by_contra h
  exact hn ⟨hz.1,h⟩

end Impact
end Weyl
