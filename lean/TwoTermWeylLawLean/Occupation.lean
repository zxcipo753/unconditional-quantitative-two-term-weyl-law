module

public import TwoTermWeylLawLean.FlowVolume

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Impact

variable {d : ℕ} {Ω : Set (V d)} {J : Set ℝ} {H : Set (State d)}

/-- Time spent in H during J, including the case of an exact impact. -/
def occupation (Ω : Set (V d)) (J : Set ℝ) (H : Set (State d)) (z : State d) : ℝ≥0∞ :=
  (volume.restrict J) {t | flow Ω t z ∈ H}

theorem occupation_measurable (ho : IsOpen Ω) (J : Set ℝ) (hm : MeasurableSet H) :
    Measurable (occupation Ω J H) :=
  measurable_measure_prodMk_left (ν := volume.restrict J) (flow_joint ho hm)

theorem mean_occupation (hΩ : Domain Ω) (J : Set ℝ) (hm : MeasurableSet H) :
    (∫⁻ z, occupation Ω J H z ∂liouville Ω) = liouville Ω H * volume J := by
  have : IsFiniteMeasure (liouville Ω) := finite_liouville hΩ.2.2.2.1
  have hs := flow_joint hΩ.2.2.1 hm
  rw [show (∫⁻ z, occupation Ω J H z ∂liouville Ω) =
    ((liouville Ω).prod (volume.restrict J))
      ((fun p : State d × ℝ => flow Ω p.2 p.1) ⁻¹' H) from (Measure.prod_apply hs).symm,
    Measure.prod_apply_symm hs]
  have he : ∀ t : ℝ, liouville Ω (flow Ω t ⁻¹' H) = liouville Ω H :=
    fun t => (flow_preserving hΩ t).measure_preimage hm.nullMeasurableSet
  exact (lintegral_congr he).trans (by rw [lintegral_const,Measure.restrict_apply_univ])

/-- The exceptional set need not be Borel. A measurable superlevel
set of occupation time bounds its outer measure. -/
theorem visit_bound (hΩ : Domain Ω) (hm : MeasurableSet H) (A B a : ℝ)
    {E : Set (State d)} (hv : ∀ z ∈ E, ∃ s ∈ Icc A B, ∀ t ∈ Icc s (s+a), flow Ω t z ∈ H) :
    ENNReal.ofReal a * liouville Ω E ≤ liouville Ω H * ENNReal.ofReal (B+a-A) := by
  let J := Icc A (B+a)
  have hs : E ⊆ {z | ENNReal.ofReal a ≤ occupation Ω J H z} := by
    intro z hz
    obtain ⟨s,hs,ht⟩ := hv z hz
    have he : volume (Icc s (s+a)) = ENNReal.ofReal a := by
      rw [Real.volume_Icc,add_sub_cancel_left]
    change ENNReal.ofReal a ≤ (volume.restrict J) {t | flow Ω t z ∈ H}
    rw [← he,Measure.restrict_apply' measurableSet_Icc]
    exact measure_mono fun t h => ⟨ht t h,hs.1.trans h.1,h.2.trans (by gcongr; exact hs.2)⟩
  refine (mul_le_mul_right (measure_mono hs) _).trans
    ((mul_meas_ge_le_lintegral (occupation_measurable hΩ.2.2.1 J hm) _).trans ?_)
  rw [mean_occupation hΩ _ hm,show volume J = _ from Real.volume_Icc]

end Impact
end Weyl
