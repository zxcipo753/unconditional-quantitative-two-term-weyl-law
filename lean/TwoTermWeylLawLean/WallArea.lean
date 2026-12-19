module

public import TwoTermWeylLawLean.Eikonal
public import TwoTermWeylLawLean.Transverse

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped RealInnerProductSpace ENNReal Topology

namespace Weyl
namespace Boundary

variable {d : ℕ} {Ω : Set (V d)} {y : V d}

theorem graph_patch (hΩ : Domain Ω) (hy : y ∈ frontier Ω) :
    ∃ U ∈ 𝓝 y, ∀ x ∈ frontier Ω ∩ U, ∀ z ∈ frontier Ω ∩ U,
      dist x z ≤ 2 * dist (tang (normal Ω y) x) (tang (normal Ω y) z) := by
  have hd := (hΩ.2.2.2.2 y hy).hasStrictFDerivAt_fderiv (by simp)
  have he := hd.isLittleO.bound (by norm_num : (0:ℝ) < 1/2)
  rw [nhds_prod_eq] at he
  obtain ⟨U,hU,V,hV,h⟩ := mem_prod_iff.mp he
  refine ⟨U ∩ V,inter_mem hU hV,fun x hx z hz => ?_⟩
  have hv : |⟪x-z,normal Ω y⟫| ≤ 1/2 * ‖x-z‖ := by
    have hh := h (show (x,z) ∈ U ×ˢ V from ⟨hx.2.1,hz.2.2⟩)
    rw [real_inner_comm,Variation.normal_eval]
    simpa only [mem_ofPred_eq,sd_boundary hx.1,sd_boundary hz.1,sub_zero,zero_sub,
      Real.norm_eq_abs] using hh
  rw [dist_eq_norm,dist_eq_norm]
  have ha : x-z = (tang (normal Ω y) x - tang (normal Ω y) z) +
      ⟪x-z,normal Ω y⟫ • normal Ω y := by
    rw [tang,tang,inner_sub_left,sub_smul]
    abel
  have hh := norm_add_le (tang (normal Ω y) x - tang (normal Ω y) z)
    (⟪x-z,normal Ω y⟫ • normal Ω y)
  rw [← ha,norm_smul,Real.norm_eq_abs,normal_norm hΩ hy,mul_one] at hh
  linarith

theorem patch_finite (hΩ : Domain Ω) (hy : y ∈ frontier Ω) :
    ∃ U : Set (V d), IsOpen U ∧ y ∈ U ∧
      Measure.hausdorffMeasure ((d-1:ℕ):ℝ) (frontier Ω ∩ U) < ⊤ := by
  let N := normal Ω y
  have hn : ‖N‖ = 1 := normal_norm hΩ hy
  let P := (Submodule.span ℝ ({N} : Set (V d)))ᗮ
  have hdim : Module.finrank ℝ P = d-1 := by
    have : Fact (Module.finrank ℝ (V d) = (d-1)+1) :=
      ⟨by rw [finrank_euclideanSpace_fin]; have := hΩ.1; omega⟩
    exact Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) (v := N) (n := d-1)
      (norm_ne_zero_iff.mp (by rw [hn]; norm_num))
  let f : V d → P := fun x => ⟨tang N x,by
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    rw [tang,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hn]
    ring⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    unfold tang
    fun_prop
  obtain ⟨U,hU,h⟩ := graph_patch hΩ hy
  obtain ⟨V,hVU,hV,hyV⟩ := _root_.mem_nhds_iff.mp hU
  let S := frontier Ω ∩ V
  have he (x) (hx : x ∈ S) (z) (hz : z ∈ S) : dist x z ≤ 2 * dist (f x) (f z) :=
    h x ⟨hx.1,hVU hx.2⟩ z ⟨hz.1,hVU hz.2⟩
  have hj : InjOn f S := by
    intro x hx z hz heq
    have hh := he x hx z hz
    rw [heq,dist_self,mul_zero] at hh
    exact dist_eq_zero.mp (le_antisymm hh dist_nonneg)
  have hl : LipschitzOnWith 2 (Function.invFunOn f S) (f '' S) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x,hx,rfl⟩ _ ⟨z,hz,rfl⟩
    rw [hj.leftInvOn_invFunOn hx,hj.leftInvOn_invFunOn hz]
    simpa using he x hx z hz
  refine ⟨V,hV,hyV,?_⟩
  have hbound := hl.hausdorffMeasure_image_le (d := (Module.finrank ℝ P : ℝ)) (by positivity)
  rw [hj.invFunOn_image Subset.rfl,ENNReal.rpow_natCast] at hbound
  rw [← hdim]
  refine hbound.trans_lt (ENNReal.mul_lt_top (by finiteness) ?_)
  exact (measure_mono (image_mono (show S ⊆ closure Ω from fun _ hx => hx.1.1))).trans_lt
    (hΩ.2.2.2.1.isCompact_closure.image hf).measure_lt_top

end Boundary

theorem area_finite {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω) :
    IsFiniteMeasure (area Ω) := by
  have hc := hΩ.2.2.2.1.isCompact_closure.of_isClosed_subset isClosed_frontier
    frontier_subset_closure
  choose U ho hu hm using fun y : frontier Ω => Boundary.patch_finite hΩ y.property
  obtain ⟨F,hF⟩ := hc.elim_finite_subcover U ho fun y hy =>
    mem_iUnion.mpr ⟨⟨y,hy⟩,hu ⟨y,hy⟩⟩
  have hh : frontier Ω ⊆ ⋃ y ∈ (F : Set (frontier Ω)), frontier Ω ∩ U y := by
    intro y hy
    obtain ⟨x,hx,hxy⟩ := mem_iUnion₂.mp (hF hy)
    exact mem_iUnion₂.mpr ⟨x,hx,hy,hxy⟩
  constructor
  rw [area,smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((measure_mono hh).trans_lt (measure_biUnion_lt_top F.finite_toSet fun i _ => hm i))

end Weyl
