module

public import TwoTermWeylLawLean.DirichletBasis

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal NNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Boundary
open Dirichlet ContinuousLinearMap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ}

theorem coercive_equiv (A : H →L[ℂ] H) (hs : A.IsSymmetric)
    (hc : ∀ x, ‖x‖^2 ≤ 2 * ⟪x,A x⟫.re) :
    ∃ B : H →L[ℂ] H, ∀ x, A (B x) = x := by
  have ha' (x y) : ⟪A x,y⟫ = ⟪x,A y⟫ := hs x y
  have hh (x) : ‖x‖ ≤ 2 * ‖A x‖ := by
    rcases (norm_nonneg x).eq_or_lt with he | hp
    · rw [← he]; positivity
    apply le_of_mul_le_mul_left _ hp
    rw [← sq,mul_left_comm]
    exact (hc x).trans (mul_le_mul_of_nonneg_left
      ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)) (by norm_num))
  have ha : AntilipschitzWith 2 A := AntilipschitzWith.of_le_mul_dist fun x y => by
    rw [dist_eq_norm,dist_eq_norm,← map_sub]; simpa using hh (x-y)
  have hr : IsClosed (LinearMap.range A.toLinearMap : Set H) :=
    ha.isClosed_range A.uniformContinuous
  have := hr.completeSpace_coe
  have he : (LinearMap.range A.toLinearMap)ᗮ = ⊥ := by
    refine bot_unique fun x hx => (Submodule.mem_bot _).mpr (ha.injective ?_)
    rw [map_zero,← inner_self_eq_zero (𝕜 := ℂ),ha']
    exact inner_eq_zero_symm.mp ((LinearMap.range A.toLinearMap).inner_right_of_mem_orthogonal
      (show A (A x) ∈ LinearMap.range A.toLinearMap from ⟨_,rfl⟩) hx)
  have hsur : Function.Surjective A := LinearMap.range_eq_top.mp
    (Submodule.orthogonal_eq_bot_iff.mp he)
  let E := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr ha.injective)
    (LinearMap.range_eq_top.mpr hsur)
  exact ⟨E.symm.toContinuousLinearMap,E.apply_symm_apply⟩

def ModeBasis (Ω : Set (V d)) (P : ℝ → Field d → Prop) (S : Spectrum d) : Prop :=
  (∀ j, P (S.μ j) (S.φ j)) ∧
  (∀ i j, pair Ω (S.φ i).f (S.φ j).f = if i = j then 1 else 0) ∧
  (∀ f, MemLp f 2 (dx Ω) → (∀ j, pair Ω f (S.φ j).f = 0) → ∀ᵐ x ∂dx Ω, f x = 0) ∧
  Tendsto S.μ atTop atTop

/-- A coercive form represented on its graph Hilbert space yields a
complete basis once the weak eigenvectors have smooth representatives. -/
theorem mode_basis {P : ℝ → Field d → Prop} (hΩ : Domain Ω) (J : H →L[ℂ] Space Ω)
    (hJ : IsCompactOperator J) (ht : ∀ x, (∀ v, ⟪J v,x⟫ = 0) → x = 0)
    (A : H →L[ℂ] H) (hs : A.IsSymmetric) (hc : ∀ x, ‖x‖^2 ≤ 2 * ⟪x,A x⟫.re)
    (a : ℝ)
    (hmode : ∀ μ : ℝ, ∀ u : H, (∀ v, ⟪v,A u⟫ = ((μ+a : ℝ) : ℂ) * ⟪J v,J u⟫) →
      ∃ v, P μ v ∧ v.f =ᵐ[dx Ω] J u) :
    ∃ S, ModeBasis Ω P S := by
  obtain ⟨B,hB⟩ := coercive_equiv A hs hc
  have ha' (x y) : ⟪A x,y⟫ = ⟪x,A y⟫ := hs x y
  let L := B.comp J.adjoint
  let T := J.comp L
  have hL (x) : A (L x) = J.adjoint x := hB _
  have he (x y) : ⟪L x,A (L y)⟫ = ⟪T x,y⟫ := by
    rw [hL,adjoint_inner_right]; rfl
  have hsym : T.IsSymmetric := by
    intro x y
    change ⟪T x,y⟫ = ⟪x,T y⟫
    rw [← he,← ha',hL,adjoint_inner_left]; rfl
  have hin : Function.Injective T := by
    intro x y h
    have hz : T (x-y) = 0 := by rw [map_sub,h,sub_self]
    have hh := hc (L (x-y))
    rw [he,hz,inner_zero_left,Complex.zero_re,mul_zero] at hh
    have hl : L (x-y) = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (L (x-y))])
    apply sub_eq_zero.mp
    apply ht
    intro v
    rw [← adjoint_inner_right,← hL,hl,map_zero,inner_zero_right]
  have hk : IsCompactOperator T := hJ.comp_clm L
  obtain ⟨e,ho,htot,heig,hl⟩ := compact_basis (infinite_space hΩ) hk hsym hin
  let r := fun i => ‖T (e i)‖
  have hp (i : ℕ) : 0 < r i := by
    apply norm_pos_iff.mpr
    intro h
    exact ho.ne_zero i (hin (h.trans (map_zero _).symm))
  have hrep (i) : ∃ v, P ((r i)⁻¹ - a) v ∧ v.f =ᵐ[dx Ω] e i := by
    obtain ⟨c,hc'⟩ := heig i
    have hr : (r i : ℂ) = c := by
      have h := he (e i) (e i)
      rw [hc',inner_smul_left,inner_self_eq_norm_sq_to_K,ho.1 i] at h
      simp only [RCLike.ofReal_one,one_pow,mul_one] at h
      have hreal := inner_conj_symm (𝕜 := ℂ) (A (L (e i))) (L (e i))
      rw [ha',h] at hreal
      simp only [starRingEnd_self_apply] at hreal
      have hpos := hc (L (e i))
      rw [h] at hpos
      have hval : c = (c.re : ℂ) := by
        have hh := congrArg Complex.im hreal
        rw [Complex.conj_im] at hh
        refine Complex.ext ?_ ?_
        · rfl
        rw [Complex.ofReal_im]; linarith
      have hnon : 0 ≤ c.re := by
        rw [Complex.conj_re] at hpos
        nlinarith [sq_nonneg ‖L (e i)‖]
      unfold r
      rw [hc',norm_smul,ho.1 i,mul_one]
      conv_lhs => rw [hval,Complex.norm_real,Real.norm_of_nonneg hnon]
      exact hval.symm
    let u := (r i : ℂ)⁻¹ • L (e i)
    have hu : J u = e i := by
      unfold u
      rw [map_smul,show J (L (e i)) = T (e i) from rfl,hc',← hr,smul_smul,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hp i).ne'),one_smul]
    have hw (v) : ⟪v,A u⟫ = ((((r i)⁻¹ - a) + a : ℝ) : ℂ) * ⟪J v,J u⟫ := by
      rw [hu,sub_add_cancel,Complex.ofReal_inv]
      unfold u
      rw [map_smul,hL,← adjoint_inner_right]
      exact inner_smul_right _ _ _
    obtain ⟨v,hv,hv'⟩ := hmode _ u hw
    rw [hu] at hv'
    exact ⟨v,hv,hv'⟩
  choose v hv hv' using hrep
  refine ⟨⟨fun i => (r i)⁻¹ - a, v⟩,hv,?_,?_,?_⟩
  · intro i j
    change pair Ω (v i).f (v j).f = _
    rw [pair_congr (hv' i) (hv' j),← inner_pair,orthonormal_iff_ite.mp ho]
    simp only [eq_comm]
  · intro f hf h
    have hz : hf.toLp f = 0 := by
      apply htot
      intro i
      rw [inner_pair,pair_congr hf.coeFn_toLp (hv' i).symm]
      exact h i
    exact hf.coeFn_toLp.symm.trans (by rw [hz]; exact Lp.coeFn_zero _ _ _)
  · have h0 : Tendsto r atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using hl.norm,Eventually.of_forall hp⟩
    exact (tendsto_inv_nhdsGT_zero.comp h0).atTop_add (tendsto_const_nhds (x := -a))

/-- A coercive form represented on its graph Hilbert space yields a
complete gate basis once the weak eigenvectors have smooth representatives. -/
theorem form_basis (hΩ : Domain Ω) (J : H →L[ℂ] Space Ω)
    (hJ : IsCompactOperator J) (ht : ∀ x, (∀ v, ⟪J v,x⟫ = 0) → x = 0)
    (A : H →L[ℂ] H) (hs : A.IsSymmetric) (hc : ∀ x, ‖x‖^2 ≤ 2 * ⟪x,A x⟫.re)
    (a : ℝ)
    (hmode : ∀ μ : ℝ, ∀ u : H, (∀ v, ⟪v,A u⟫ = ((μ+a : ℝ) : ℂ) * ⟪J v,J u⟫) →
      ∃ v, ScalarMode Ω D σ μ v ∧ v.f =ᵐ[dx Ω] J u) :
    ∃ S, BasisFor Ω D σ S := by
  exact mode_basis (P := ScalarMode Ω D σ) hΩ J hJ ht A hs hc a hmode

end Weyl.Boundary
