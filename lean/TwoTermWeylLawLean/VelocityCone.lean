module

public import TwoTermWeylLawLean.BorelWeight

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl

variable {d : ℕ} {Ω : Set (V d)}

open scoped Pointwise

/-- Transfer an ambient null set to unit-speed data when each affected
direction contributes a whole radial interval to the ambient set. -/
theorem cone_null {S : Set (State d)} {T : Set (Phase d)}
    (hS : MeasurableSet S)
    (hT : ((volume : Measure (V d)).prod volume) T = 0)
    (hs : ∀ z ∈ S, ∀ r : ℝ, 0 < r → r < 1 → (z.1,r • z.2.val) ∈ T) :
    liouville Ω S = 0 := by
  let : IsFiniteMeasure (directions d) := by unfold directions; infer_instance
  rw [liouville,Measure.prod_apply hS]
  have hb := Measure.measure_ae_null_of_prod_null (μ := volume) (ν := volume) (s := T) hT
  refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans (by simp)
  filter_upwards [ae_restrict_of_ae (s := Ω) hb] with x hx
  let A := Prod.mk x ⁻¹' S
  have hm : MeasurableSet A := hS.preimage measurable_prodMk_left
  have hi : Ioo (0 : ℝ) 1 • (Subtype.val '' A) ⊆ Prod.mk x ⁻¹' T := by
    rintro _ ⟨r,hr,_,⟨v,hv,rfl⟩,rfl⟩
    exact hs (x,v) hv r hr.1 hr.2
  change (volume : Measure (V d)).toSphere A = 0
  rw [Measure.toSphere_apply' _ hm,measure_mono_null hi hx,mul_zero]

end Weyl
