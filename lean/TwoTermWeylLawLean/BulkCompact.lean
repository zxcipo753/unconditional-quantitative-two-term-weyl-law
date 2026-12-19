module

public import TwoTermWeylLawLean.BulkPatch

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace

namespace Weyl.Boundary
open Dirichlet

variable {d : ℕ} {Ω : Set (V d)}

theorem bulk_limit (hΩ : Domain Ω) [CompleteSpace (bulk Ω)] (u : ℕ → bulk Ω)
    (hu : ∀ n, ‖u n‖ ≤ 2)
    (hw : ∀ z : bulk Ω, Tendsto (fun n => ⟪z,u n⟫) atTop (𝓝 0)) :
    Tendsto (fun n => inc Ω (u n)) atTop (𝓝 0) := by
  let f := fun n x => ‖inc Ω (u n) x‖^2
  have hi (n) : Integrable (f n) (dx Ω) := (Lp.memLp _).norm.integrable_sq
  let P := fun S : Set (V d) => Tendsto (fun n => ∫ x in S, f n x ∂dx Ω) atTop (𝓝 0)
  have hm {S T} (hs : S ⊆ T) (h : P T) : P S :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun n => integral_nonneg fun _ => sq_nonneg _) (fun n =>
        integral_mono_measure (Measure.restrict_mono hs le_rfl)
          (Eventually.of_forall fun _ => sq_nonneg _) (hi n).restrict)
  have ha : P (closure Ω) := by
    refine hΩ.2.2.2.1.isCompact_closure.induction_on (p := P) ?_
      (fun _ _ h g => hm h g) ?_ ?_
    · simp [P]
    · intro S T hS hT
      have h := hS.add hT
      rw [zero_add] at h
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
        (fun n => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_)
      rw [← integral_add_measure (hi n).restrict (hi n).restrict]
      exact integral_mono_measure (Measure.restrict_union_le _ _)
        (Eventually.of_forall fun _ => sq_nonneg _) ((hi n).restrict.add_measure (hi n).restrict)
    · intro y hy
      obtain ⟨U,hU,hsub,h⟩ := patch_limit hΩ u hu hw hy
      obtain ⟨V,hV,h'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hU
      refine ⟨V,mem_nhdsWithin_of_mem_nhds hV,?_⟩
      unfold P dx
      simp only [Measure.restrict_restrict' hΩ.2.2.1.measurableSet]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
        (fun n => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_)
      exact setIntegral_mono_set (by
        exact (hi n).mono_measure (Measure.restrict_mono hsub le_rfl))
        (Eventually.of_forall fun _ => sq_nonneg _) h'.eventuallySubset
  unfold P at ha
  have he (n) : (∫ x in closure Ω, f n x ∂dx Ω) = ‖inc Ω (u n)‖^2 := by
    have hme : (dx Ω).restrict (closure Ω) = dx Ω := by
      unfold dx
      rw [Measure.restrict_restrict' hΩ.2.2.1.measurableSet,inter_eq_right.mpr subset_closure]
    rw [hme]
    exact L2_sq _
  simp_rw [he] at ha
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa using ha.sqrt

/-- Rellich compactness in the weak graph with unrestricted boundary trace. -/
theorem compact_inc (hΩ : Domain Ω) : IsCompactOperator (inc Ω) := by
  have := finite_dx hΩ.2.2.2.1
  have := (bulk_closed hΩ).completeSpace_coe
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  have : SecondCountableTopology (Space Ω) := by infer_instance
  have : SecondCountableTopology (Data Ω) := by infer_instance
  have : SecondCountableTopology (bulk Ω) := by infer_instance
  apply (isCompactOperator_iff_image_closedBall_subset_compact _ one_pos).mpr
  refine ⟨_,isCompact_iff_isSeqCompact.mpr ?_,Subset.rfl⟩
  intro x hx
  choose u hu he using hx
  have hu' (n : ℕ) : ‖u n‖ ≤ 1 := by simpa using hu n
  obtain ⟨v,hv,k,hk,h⟩ := weak_subseq hu'
  refine ⟨inc Ω v,⟨v,by simpa using hv,rfl⟩,k,hk,?_⟩
  have hs : Tendsto (fun n => inc Ω (u (k n) - v)) atTop (𝓝 0) := by
    apply bulk_limit hΩ
    · intro n
      exact (norm_sub_le _ _).trans (by linarith [hu' (k n)])
    · intro z
      simpa only [inner_sub_right,sub_self] using (h z).sub_const ⟪z,v⟫
  have he' (n : ℕ) : inc Ω (u n) = x n := he n
  simp only [map_sub,he'] at hs
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Function.comp_def] using hs.norm)

end Weyl.Boundary
