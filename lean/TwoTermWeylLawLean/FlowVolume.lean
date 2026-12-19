module

public import TwoTermWeylLawLean.ForwardVolume
public import TwoTermWeylLawLean.Rebase

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Impact

variable {d : ℕ} {Ω : Set (V d)} {T : ℝ}

theorem interior_ae (hΩ : Domain Ω) : ∀ᵐ z ∂liouville Ω, z.1 ∈ Ω := by
  filter_upwards [regular_ae hΩ] with _ h
  exact h.choose_spec.1

theorem flow_inverse (hΩ : Domain Ω)
    (hp : MeasurePreserving (flow Ω T) (liouville Ω) (liouville Ω)) :
    (flow Ω (-T)) ∘ (flow Ω T) =ᵐ[liouville Ω] id := by
  filter_upwards [regular_ae hΩ,hp.quasiMeasurePreserving.ae (interior_ae hΩ)] with z hz hx
  obtain ⟨o,h⟩ := hz
  rw [Function.comp_apply,flow_add hΩ.2.2.1 h hx,add_neg_cancel,flow_zero hΩ.2.2.1 h,id_eq]

/-- Invariance for either sign of time. The composition argument
discards only states at the wall at the intermediate time. -/
theorem flow_preserving (hΩ : Domain Ω) (t : ℝ) :
    MeasurePreserving (flow Ω t) (liouville Ω) (liouville Ω) := by
  rcases le_total 0 t with ht|ht
  · exact forward_preserving hΩ ht
  have g := forward_preserving hΩ (neg_nonneg.mpr ht)
  have hm := flow_measurable hΩ.2.2.1 t
  have hh := flow_inverse hΩ g
  rw [neg_neg] at hh
  refine ⟨hm,?_⟩
  calc
    _ = ((liouville Ω).map (flow Ω (-t))).map (flow Ω t) := by rw [g.map_eq]
    _ = liouville Ω := by rw [Measure.map_map hm g.measurable,Measure.map_congr hh,Measure.map_id]

theorem flow_add_ae (hΩ : Domain Ω) (t : ℝ) :
    ∀ᵐ z ∂liouville Ω, ∀ s, flow Ω s (flow Ω t z) = flow Ω (t+s) z := by
  filter_upwards [regular_ae hΩ,(flow_preserving hΩ t).quasiMeasurePreserving.ae
    (interior_ae hΩ)] with z hz hx
  exact flow_add hΩ.2.2.1 hz.choose_spec hx

theorem fixed_hit_null (hΩ : Domain Ω) (t : ℝ) :
    liouville Ω {z | ∃ o, Regular Ω z o ∧ ∃ i, o.t i = t} = 0 := by
  apply measure_mono_null _ (ae_iff.mp
    ((flow_preserving hΩ t).quasiMeasurePreserving.ae (interior_ae hΩ)))
  rintro z ⟨o,h,i,rfl⟩
  have he := (Prod.mk.inj (flow_at hΩ.2.2.1 h (T := o.t i) (i := i)
    ⟨le_rfl,h.mono (by omega)⟩).symm).1
  rw [Orbit.atFlight,sub_self,zero_smul,add_zero] at he
  exact fun hx => h.outside hΩ.2.2.1 i (he.symm ▸ hx)

end Impact
end Weyl
