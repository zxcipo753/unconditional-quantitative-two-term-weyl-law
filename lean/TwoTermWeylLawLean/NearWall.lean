module

public import TwoTermWeylLawLean.UniformTube
public import TwoTermWeylLawLean.Equator

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Collar

variable {d : ℕ} {Ω : Set (V d)} {r C a b : ℝ} {M : ℝ≥0∞}

def incidence (Ω : Set (V d)) (z : State d) := |⟪normal Ω z.1,z.2.val⟫|

def thin (Ω : Set (V d)) (a b : ℝ) : Set (State d) :=
  {z | sd Ω z.1 ≤ a ∧ incidence Ω z ≤ b}

theorem thin_measurable (Ω : Set (V d)) (a b : ℝ) : MeasurableSet (thin Ω a b) := by
  have hi : Measurable (incidence Ω) :=
    (((BorelFlight.measurable_normal Ω).comp measurable_fst).inner (𝕜 := ℝ)
      (measurable_subtypeVal.comp measurable_snd)).abs
  unfold thin
  rw [Set.ofPred_and]
  exact (measurableSet_le ((sd_cont Ω).measurable.comp measurable_fst) measurable_const).inter
    (measurableSet_le hi measurable_const)

theorem initial_loss (h : Bounds Ω r C M) (ha : 0 ≤ a) (hr : a ≤ r) :
    liouville Ω {z | sd Ω z.1 ≤ a} ≤
      (M * directions d univ) * ENNReal.ofReal a := by
  have he : {z : State d | sd Ω z.1 ≤ a} ∩ (Ω ×ˢ univ) = layer Ω a ×ˢ univ := by
    ext z
    exact ⟨fun hh => ⟨⟨hh.2.1,hh.1⟩,hh.2.2⟩,fun hh => ⟨hh.1.2,hh.1.1,hh.2⟩⟩
  have : IsFiniteMeasure (directions d) := by unfold directions; infer_instance
  have hm : MeasurableSet {z : State d | sd Ω z.1 ≤ a} :=
    measurableSet_le ((sd_cont Ω).measurable.comp measurable_fst) measurable_const
  rw [Impact.liouville_eq,Measure.restrict_apply hm,
    he,Impact.entire,Measure.prod_prod,mul_right_comm]
  exact mul_le_mul_left (h.volume_le a ha hr) _

theorem thin_volume (hΩ : Domain Ω) (h : Bounds Ω r C M) :
    ∃ F : ℝ≥0∞, F ≠ ⊤ ∧ ∀ a b : ℝ, 0 ≤ a → a ≤ r → 0 ≤ b →
      liouville Ω (thin Ω a b) ≤ F * ENNReal.ofReal a * ENNReal.ofReal b := by
  obtain ⟨D,hD,hd⟩ := direction_bound d
  have : IsFiniteMeasure (directions d) := by unfold directions; infer_instance
  refine ⟨M * D,ENNReal.mul_ne_top h.finite hD,?_⟩
  intro a b ha hr hb
  let A := thin Ω a b ∩ (Ω ×ˢ univ)
  have hm := thin_measurable Ω a b
  have hm' : MeasurableSet A := hm.inter (hΩ.2.2.1.measurableSet.prod MeasurableSet.univ)
  rw [Impact.liouville_eq,Measure.restrict_apply hm,Impact.entire,Measure.prod_apply hm']
  refine le_trans (b := ∫⁻ x, (layer Ω a).indicator (fun _ => D * ENNReal.ofReal b) x ∂volume)
    (lintegral_mono ?_) ?_
  · intro x
    change directions d (Prod.mk x ⁻¹' A) ≤ (layer Ω a).indicator _ x
    by_cases hx : x ∈ layer Ω a
    · rw [indicator_of_mem hx]
      have hn := unit_inside hΩ.2.2.1 (exterior_nonempty hΩ) hx.1
        (h.smooth _ (subset_closure hx.1) (hx.2.trans hr)).1
      exact (measure_mono (show Prod.mk x ⁻¹' A ⊆ belt (normal Ω x) b from
        fun _ hy => hy.1.2)).trans (hd _ hn b hb)
    · rw [indicator_of_notMem hx,show Prod.mk x ⁻¹' A = ∅ from
        eq_empty_iff_forall_notMem.mpr fun _ hy => hx ⟨hy.2.1,hy.1.1⟩,measure_empty]
  · rw [lintegral_indicator (layer_measurable hΩ.2.2.1 a),lintegral_const,
      Measure.restrict_apply_univ]
    exact (mul_le_mul_right (h.volume_le _ ha hr) _).trans_eq (by ac_rfl)

end Collar
end Weyl
