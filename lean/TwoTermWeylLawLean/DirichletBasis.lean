module

public import TwoTermWeylLawLean.CompactBasis
public import TwoTermWeylLawLean.DirichletSmooth
public import TwoTermWeylLawLean.DirichletCompact

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric FourierTransform
open scoped ContDiff Topology ENNReal ComplexConjugate

namespace Weyl.Dirichlet

variable {d : ℕ} {Ω : Set (V d)}

open scoped ComplexInnerProductSpace
open ContinuousLinearMap

theorem infinite_space (hΩ : Domain Ω) : ¬ FiniteDimensional ℂ (Space Ω) := by
  have ho := hΩ.2.2.1
  have := finite_dx hΩ.2.2.2.1
  have : NeZero d := ⟨by have := hΩ.1; omega⟩
  have hInf : Ω.Infinite := fun h => ho.measure_ne_zero volume hΩ.2.1 (h.measure_zero volume)
  have : Infinite Ω := hInf.to_subtype
  obtain ⟨U,hi,hu,hd⟩ := exists_seq_infinite_isOpen_pairwise_disjoint Ω
  let A := fun n => Subtype.val '' U n
  have ha (n) : IsOpen (A n) := ho.isOpenMap_subtypeVal _ (hu n)
  have hm (n) := (ha n).measurableSet
  have hp (n) : 0 < (dx Ω).real (A n) := by
    have hs : A n ⊆ Ω := Subtype.coe_image_subset _ _
    apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    rw [dx, Measure.restrict_apply (hm n), inter_eq_self_of_subset_left hs]
    exact (ha n).measure_ne_zero volume ((hi n).nonempty.image _)
  let v := fun n => indicatorConstLp 2 (hm n) (measure_ne_top (dx Ω) _) (1 : ℂ)
  intro h
  apply Module.Finite.not_linearIndependent_of_infinite (R := ℂ) v
  rw [linearIndependent_iff']
  intro s a h i his
  have hh := congrArg (inner ℂ (v i)) h
  rw [inner_sum,inner_zero_right,Finset.sum_eq_single_of_mem i his] at hh
  · rw [inner_smul_right] at hh
    unfold v at hh
    rw [L2.inner_indicatorConstLp_one_indicatorConstLp_one,inter_self] at hh
    exact (mul_eq_zero.mp hh).resolve_right (Complex.ofReal_ne_zero.mpr (hp i).ne')
  · intro j _ hj
    have he : Disjoint (A i) (A j) :=
      Set.disjoint_image_of_injective Subtype.val_injective (hd hj.symm)
    unfold v
    rw [inner_smul_right,L2.inner_indicatorConstLp_one_indicatorConstLp_one,
      disjoint_iff_inter_eq_empty.mp he]
    simp

def resolvent (Ω : Set (V d)) : Space Ω →L[ℂ] Space Ω :=
  (incl Ω).comp (incl Ω).adjoint

theorem resolvent_inner (x y : Space Ω) :
    ⟪x,resolvent Ω y⟫ = ⟪(incl Ω).adjoint x,(incl Ω).adjoint y⟫ :=
  (adjoint_inner_left (incl Ω) ((incl Ω).adjoint y) x).symm

theorem resolvent_symm (Ω : Set (V d)) : (resolvent Ω).IsSymmetric := by
  intro x y
  change ⟪incl Ω ((incl Ω).adjoint x),y⟫ = ⟪x,resolvent Ω y⟫
  rw [← adjoint_inner_right,resolvent_inner]

theorem resolvent_injective (hΩ : Domain Ω) : Function.Injective (resolvent Ω) := by
  intro x y h
  have hz : resolvent Ω (x-y) = 0 := by rw [map_sub,h,sub_self]
  have h0 : (incl Ω).adjoint (x-y) = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ), ← resolvent_inner,hz,inner_zero_right]
  apply sub_eq_zero.mp
  apply incl_total hΩ
  intro v
  rw [← adjoint_inner_right,h0,inner_zero_right]

theorem realize (hΩ : Domain Ω) {x : Space Ω} (hx : ‖x‖ = 1) {c : ℂ}
    (he : resolvent Ω x = c • x) :
    ∃ v, ScalarMode Ω (frontier Ω) 0 (‖resolvent Ω x‖⁻¹ - 1) v ∧ v.f =ᵐ[dx Ω] x := by
  have hn : resolvent Ω x ≠ 0 := by
    intro h
    have hz := resolvent_injective hΩ (h.trans (map_zero (resolvent Ω)).symm)
    simp [hz] at hx
  have hp := norm_pos_iff.mpr hn
  have hc : c = ((‖(incl Ω).adjoint x‖ ^ 2 : ℝ) : ℂ) := by
    have h := resolvent_inner x x
    rw [he,inner_smul_right,inner_self_eq_norm_sq_to_K,hx,inner_self_eq_norm_sq_to_K] at h
    simpa [Complex.ofReal_pow] using h
  have hr : (‖resolvent Ω x‖ : ℂ) = c := by
    rw [he,norm_smul,hx,mul_one,hc,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  let u := (‖resolvent Ω x‖⁻¹ : ℂ) • (incl Ω).adjoint x
  have hu : incl Ω u = x := by
    rw [show u = _ from rfl,map_smul]
    change (‖resolvent Ω x‖⁻¹ : ℂ) • resolvent Ω x = x
    conv_lhs => arg 2; rw [he]
    rw [← hr,smul_smul,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne'),one_smul]
  have hw : WeakMode Ω (‖resolvent Ω x‖⁻¹ - 1) u := by
    intro v
    rw [hu]
    unfold u
    rw [Complex.ofReal_sub,Complex.ofReal_one,sub_add_cancel,Complex.ofReal_inv,
      ← adjoint_inner_right]
    exact inner_smul_right v ((incl Ω).adjoint x) (‖resolvent Ω x‖ : ℂ)⁻¹
  obtain ⟨v,hv,hv'⟩ := smooth_mode hΩ hw
  rw [hu] at hv'
  exact ⟨v,hv,hv'⟩

theorem basis (hΩ : Domain Ω) : ∃ S, BasisFor Ω (frontier Ω) 0 S := by
  have hc : IsCompactOperator (resolvent Ω) :=
    (compact_incl hΩ.2.2.1 hΩ.2.2.2.1).comp_clm (incl Ω).adjoint
  obtain ⟨e,he,ht,hc',hl⟩ := compact_basis (infinite_space hΩ) hc
    (resolvent_symm Ω) (resolvent_injective hΩ)
  let r := fun i => ‖resolvent Ω (e i)‖
  have hp (i : ℕ) : 0 < r i := by
    apply norm_pos_iff.mpr
    intro h
    exact he.ne_zero i (resolvent_injective hΩ (h.trans (map_zero _).symm))
  choose v hv hv' using fun i => realize hΩ (he.1 i) (hc' i).choose_spec
  refine ⟨⟨fun i => (r i)⁻¹ - 1, v⟩,hv,?_,?_,?_⟩
  · intro i j
    change pair Ω (v i).f (v j).f = _
    rw [pair_congr (hv' i) (hv' j),← inner_pair,orthonormal_iff_ite.mp he]
    simp only [eq_comm]
  · intro f hf h
    have hz : hf.toLp f = 0 := by
      apply ht
      intro i
      rw [inner_pair,pair_congr hf.coeFn_toLp (hv' i).symm]
      exact h i
    exact hf.coeFn_toLp.symm.trans (by rw [hz]; exact Lp.coeFn_zero _ _ _)
  · have h0 : Tendsto r atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using hl.norm,Eventually.of_forall hp⟩
    exact (tendsto_inv_nhdsGT_zero.comp h0).atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))

end Weyl.Dirichlet
