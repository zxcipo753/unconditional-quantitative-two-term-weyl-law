module

public import TwoTermWeylLawLean.SpecGate

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Impact

open Function

variable {X E : Type} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X]
  [BorelSpace X] [TopologicalSpace E] [T2Space E] [MeasurableSpace E] [BorelSpace E]

/-- Disjointize a countable relative cover before using injectivity of
the terminal map. This permits a different chart near every impact. -/
theorem local_image_le_mul {S : Set X} {f g : X → E} (μ : Measure E) (C : ℝ≥0∞)
    (hs : MeasurableSet S) (hg : Continuous g) (hj : InjOn g S)
    (h : ∀ x ∈ S, ∃ U ∈ 𝓝[S] x, ∀ D ⊆ U, MeasurableSet D → μ (f '' D) ≤ C * μ (g '' D)) :
    μ (f '' S) ≤ C * μ (g '' S) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl|⟨x₀,h₀⟩
  · simp
  have hx : ∀ x ∈ S, ∃ U : Set X, U ∈ 𝓝[S] x ∧ U ⊆ S ∧ MeasurableSet U ∧
      ∀ D ⊆ U, MeasurableSet D → μ (f '' D) ≤ C * μ (g '' D) := by
    intro x hxs
    obtain ⟨V,hV,hD⟩ := h x hxs
    obtain ⟨W,hW,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hV
    refine ⟨interior W ∩ S,by rw [inter_comm]; exact inter_mem_nhdsWithin _ (interior_mem_nhds.mpr hW),
      inter_subset_right,isOpen_interior.measurableSet.inter hs,?_⟩
    exact fun D hd => hD D (hd.trans ((inter_subset_inter interior_subset (Subset.refl S)).trans hsub))
  choose! U hU hsub hm hle using hx
  obtain ⟨T,hT,hTc,hcov⟩ := countable_cover_nhdsWithin hU
  have ht : T.Nonempty := by
    obtain ⟨x,hx⟩ := mem_iUnion.mp (hcov h₀)
    obtain ⟨ht,_⟩ := mem_iUnion.mp hx
    exact ⟨x,ht⟩
  obtain ⟨a,ha⟩ := hTc.exists_eq_range ht
  have hat (n : ℕ) : a n ∈ S := hT (ha.symm ▸ mem_range_self n)
  let D := disjointed (fun n => U (a n))
  have hd (n : ℕ) : D n ⊆ U (a n) := disjointed_subset _ _
  have hds (n : ℕ) := (hd n).trans (hsub _ (hat n))
  have hdm (n : ℕ) : MeasurableSet (D n) := MeasurableSet.disjointed (fun j => hm _ (hat j)) n
  have hdU : ⋃ n, D n = S := by
    apply Subset.antisymm (iUnion_subset hds)
    have he : ⋃ n, D n = ⋃ n, U (a n) := iSup_disjointed _
    rw [he]
    simpa only [ha,biUnion_range] using hcov
  have hdis : Pairwise (Disjoint on (fun i => g '' D i)) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    have hyx := hj (hds _ hy) (hds _ hx) he
    subst y
    exact disjoint_left.mp (disjoint_disjointed (fun n => U (a n)) hij) hx hy
  calc
    μ (f '' S) = μ (⋃ n, f '' D n) := by rw [← image_iUnion,hdU]
    _ ≤ ∑' n, μ (f '' D n) := measure_iUnion_le _
    _ ≤ ∑' n, C * μ (g '' D n) := tsum_le_tsum fun n => hle _ (hat n) _ (hd n) (hdm n)
    _ = C * μ (⋃ n, g '' D n) := by
      rw [ENNReal.tsum_mul_left,measure_iUnion hdis (fun n =>
        (hdm n).image_of_continuousOn_injOn hg.continuousOn (hj.mono (hds n)))]
    _ = C * μ (g '' S) := by rw [← image_iUnion,hdU]

theorem local_image_le {S : Set X} {f g : X → E} (μ : Measure E)
    (hs : MeasurableSet S) (hg : Continuous g) (hj : InjOn g S)
    (h : ∀ x ∈ S, ∃ U ∈ 𝓝[S] x, ∀ D ⊆ U, MeasurableSet D → μ (f '' D) ≤ μ (g '' D)) :
    μ (f '' S) ≤ μ (g '' S) := by
  simpa only [one_mul] using local_image_le_mul (f := f) μ 1 hs hg hj (by simpa only [one_mul])

theorem area_le {d : ℕ} {T : Set (Phase d)} {F : Phase d → Phase d}
    (hm : MeasurableSet T) {C : ℝ≥0∞}
    (h : ∀ p ∈ T, DifferentiableAt ℝ F p ∧ ENNReal.ofReal |(fderiv ℝ F p).det| ≤ C) :
    ((volume : Measure (V d)).prod volume) (F '' T) ≤
      C * ((volume : Measure (V d)).prod volume) T := by
  let μ : Measure (Phase d) := (volume : Measure (V d)).prod volume
  refine (addHaar_image_le_lintegral_abs_det_fderiv μ hm
    (fun p hp => (h p hp).1.hasFDerivAt.hasFDerivWithinAt)).trans ?_
  have hle : (∫⁻ p in T, ENNReal.ofReal |(fderiv ℝ F p).det| ∂μ) ≤ ∫⁻ _ in T, C ∂μ := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hm] with p hp
    exact (h p hp).2
  simpa using hle

end Impact
end Weyl
