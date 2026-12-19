module

public import TwoTermWeylLawLean.TraceStrip

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Boundary
open Dirichlet

variable {n : ℕ} {Ω K : Set (V (n+1))} {i : Fin (n+1)}

theorem dual_estimate (hΩ : Domain Ω) (hk : IsCompact K) (hj : InjOn (proj i) K)
    {f : Func (n+1)} (hf : MemLp f 2 ((area Ω).restrict K))
    {D : ℝ} (hd : 0 ≤ D)
    (h : ∀ g : Plane n → ℂ, ContDiff ℝ ∞ g →
      ‖∫ x in K, f x * conj (g (proj i x)) ∂area Ω‖ ^ 2 ≤
        D * ∫ x in K, ‖g (proj i x)‖ ^ 2 ∂area Ω) :
    (∫ x in K, ‖f x‖ ^ 2 ∂area Ω) ≤ D := by
  let μ := (area Ω).restrict K
  let ν := μ.map (proj i)
  have := area_finite hΩ
  have : IsFiniteMeasure μ := by unfold μ; infer_instance
  have : IsFiniteMeasure ν := by unfold ν; infer_instance
  let p := fun x : K => proj i x
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk
  have hp : Topology.IsClosedEmbedding p :=
    ((proj i).continuous.comp continuous_subtypeVal).isClosedEmbedding
      (fun x z h => Subtype.ext (hj x.property z.property h))
  obtain ⟨w,hw,he⟩ := hp.measurableEmbedding.exists_measurable_extend
    (hf.aestronglyMeasurable.measurable_mk.comp measurable_subtypeVal) (fun _ => ⟨0⟩)
  have hae : f =ᵐ[μ] w ∘ proj i := by
    refine hf.aestronglyMeasurable.ae_eq_mk.trans ?_
    filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
    exact (congrFun he ⟨x,hx⟩).symm
  have hmp : MeasurePreserving (proj i) μ ν := ⟨(proj i).continuous.measurable,rfl⟩
  have hw' : MemLp w 2 ν := (memLp_map_measure_iff hw.aestronglyMeasurable
    hmp.measurable.aemeasurable).mpr (hf.ae_eq hae)
  let T := Lp.compMeasurePreserving (E := ℂ) (p := 2) (proj i) hmp
  have ht : Continuous T := (Lp.isometry_compMeasurePreserving hmp).continuous
  let u := hf.toLp f
  have ht' : T (hw'.toLp w) = u := by
    apply Lp.ext
    refine (Lp.coeFn_compMeasurePreserving _ _).trans ?_
    exact ((hmp.quasiMeasurePreserving.ae_eq_comp hw'.coeFn_toLp).trans hae.symm).trans
      hf.coeFn_toLp.symm
  let S := {v : Lp ℂ 2 ν | ‖⟪T v,u⟫‖^2 ≤ D * ‖T v‖^2}
  have hs : IsClosed S := isClosed_le
    ((ht.inner continuous_const).norm.pow 2) (continuous_const.mul (ht.norm.pow 2))
  have hall (v : Lp ℂ 2 ν) : v ∈ S := by
    refine closure_minimal ?_ hs (Lp.dense_hasCompactSupport_contDiff (by norm_num : (2:ℝ≥0∞) ≠ ⊤) v)
    rintro z ⟨g,hg,_,hg'⟩
    have hg'' : ⇑(T z) =ᵐ[μ] g ∘ proj i :=
      (Lp.coeFn_compMeasurePreserving z hmp).trans (hmp.quasiMeasurePreserving.ae_eq_comp hg)
    have hsq : ‖T z‖ ^ 2 = ∫ x in K, ‖g (proj i x)‖ ^ 2 ∂area Ω := by
      rw [← L2_sq]
      exact integral_congr_ae (hg''.mono fun _ hz => congrArg (fun c : ℂ => ‖c‖ ^ 2) hz)
    have hin : ⟪T z,u⟫ = ∫ x in K, f x * conj (g (proj i x)) ∂area Ω := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hg'',hf.coeFn_toLp] with x hx hu
      change hf.toLp f x * conj (T z x) = _
      rw [hx,hu]; rfl
    change ‖⟪T z,u⟫‖^2 ≤ D * ‖T z‖^2
    rw [hsq,hin]
    exact h g hg'
  have hu : ‖⟪T (hw'.toLp w),u⟫‖^2 ≤ D * ‖T (hw'.toLp w)‖^2 := hall _
  rw [ht',inner_self_eq_norm_sq_to_K] at hu
  have he' : (∫ x in K, ‖f x‖ ^ 2 ∂area Ω) = ‖u‖^2 := by
    rw [← L2_sq]
    exact integral_congr_ae (hf.coeFn_toLp.symm.mono fun _ hz => congrArg (fun c : ℂ => ‖c‖ ^ 2) hz)
  rw [he']
  rw [norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),sq (‖u‖^2)] at hu
  rcases eq_or_lt_of_le (sq_nonneg ‖u‖) with heq|hp
  · exact heq.symm.le.trans hd
  exact le_of_mul_le_mul_right hu hp

end Weyl.Boundary
