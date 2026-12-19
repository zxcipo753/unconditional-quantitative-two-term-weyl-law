module
public import TwoTermWeylLawLean.R9Ivrii.Grazing
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! ## Surface-null sets and cylinders, §18.3

The Hausdorff measures used here are unnormalized. Only absolute
continuity of the flat top-dimensional measures is required. -/

public section
noncomputable section
open Filter Set MeasureTheory TopologicalSpace
open scoped Topology ContDiff ENNReal RealInnerProductSpace
namespace Ivrii

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] {S : Set X} {r : ℝ} {f : X → Y}

omit [MeasurableSpace X] [BorelSpace X] [NormedSpace ℝ Y] in
theorem null_image_local (h : ∀ x ∈ S, ∃ U ∈ 𝓝[S] x, μH[r] (f '' U) = 0) :
    μH[r] (f '' S) = 0 := by
  choose! U hU hu using h
  obtain ⟨s,hs,hc,he⟩ := countable_cover_nhdsWithin hU
  apply measure_mono_null (image_mono (f := f) he)
  simp only [image_iUnion]
  let _ := hc.to_subtype
  simpa only [iUnion_subtype] using
    (show μH[r] (⋃ i : s, f '' U i) = 0 from measure_iUnion_null fun i => hu i (hs i.2))

theorem smooth_image_null (hr : 0 ≤ r) (hs : μH[r] S = 0)
    (hf : ∀ x ∈ S, ContDiffAt ℝ 1 f x) : μH[r] (f '' S) = 0 := by
  apply null_image_local
  intro x hx
  obtain ⟨K,V,hv,hl⟩ := (hf x hx).hasStrictFDerivAt_fderiv one_ne_zero |>.exists_lipschitzOnWith
  refine ⟨S ∩ V,inter_mem_nhdsWithin S hv,?_⟩
  apply nonpos_iff_eq_zero.mp
  apply ((hl.mono (show S ∩ V ⊆ V from inter_subset_right)).hausdorffMeasure_image_le hr).trans
  rw [measure_mono_null inter_subset_left hs,mul_zero]

theorem null_cylinder {k : ℕ} {s : Set (E k)} (hs : μH[(k : ℝ)] s = 0) :
    μH[((k+1 : ℕ) : ℝ)] (s ×ˢ (univ : Set ℝ)) = 0 := by
  let μ : Measure (E k) := μH[Module.finrank ℝ (E k)]
  let ν : Measure (E k × ℝ) := μH[Module.finrank ℝ (E k × ℝ)]
  have ha : ν ≪ μ.prod (volume : Measure ℝ) := Measure.absolutelyContinuous_isAddHaarMeasure _ _
  have hs' : μ s = 0 := by simpa only [μ,finrank_euclideanSpace_fin] using hs
  have hh : ν (s ×ˢ (univ : Set ℝ)) = 0 := ha (by rw [Measure.prod_prod,hs',zero_mul])
  simpa only [ν,Module.finrank_prod,finrank_euclideanSpace_fin,Module.finrank_self] using hh

variable {d : ℕ} {Ω : Set (E d)}

theorem Domain.flux_continuous (h : Domain ∞ Ω) :
    ContinuousOn (fun z => ⟪normal Ω (pos z),vel z⟫) {z | pos z ∈ frontier Ω} :=
  (h.normal_differentiable.continuousOn.comp pos_smooth.continuous.continuousOn
    (fun _ hx => hx)).inner vel_smooth.continuous.continuousOn

theorem Domain.section_measurable (h : Domain ∞ Ω) : MeasurableSet (sectionSpace Ω) := by
  obtain ⟨U,hu,he⟩ := continuousOn_iff'.mp h.flux_continuous (Ioi 0) isOpen_Ioi
  have hc : IsClosed {z : State d | pos z ∈ frontier Ω} :=
    isClosed_frontier.preimage pos_smooth.continuous
  have hv : IsClosed {z : State d | ‖vel z‖ = 1} :=
    isClosed_eq vel_smooth.continuous.norm continuous_const
  have heq : sectionSpace Ω =
      (U ∩ {z : State d | pos z ∈ frontier Ω}) ∩ {z : State d | ‖vel z‖ = 1} := by
    rw [← he]
    ext z
    change (_ ∧ _ ∧ _) ↔ ((_ ∧ _) ∧ _)
    tauto
  rw [heq]
  exact (hu.measurableSet.inter hc.measurableSet).inter hv.measurableSet

theorem Domain.section_surface_null (h : Domain ∞ Ω) {T : Set (State d)}
    (ht : T ⊆ sectionSpace Ω) (hs : sectionMeasure Ω T = 0) :
    μH[((2*d-2 : ℕ) : ℝ)] T = 0 := by
  let μ : Measure (State d) := μH[((2*d-2 : ℕ) : ℝ)]
  let m := μ.restrict (sectionSpace Ω)
  let ρ := fun z => ENNReal.ofReal ⟪normal Ω (pos z),vel z⟫
  have hc : ContinuousOn ρ (sectionSpace Ω) :=
    ENNReal.continuous_ofReal.comp_continuousOn (h.flux_continuous.mono
      (show sectionSpace Ω ⊆ {z | pos z ∈ frontier Ω} from fun _ hz => hz.1))
  have ha : m ≪ m.withDensity ρ := withDensity_absolutelyContinuous'
    (hc.aemeasurable h.section_measurable) (by
      filter_upwards [ae_restrict_mem h.section_measurable] with z hz
      exact (ENNReal.ofReal_pos.mpr hz.2.2).ne')
  have he : μ.restrict (sectionSpace Ω) T = 0 := ha hs
  rwa [Measure.restrict_apply' h.section_measurable,inter_eq_self_of_subset_left ht] at he

end Ivrii
