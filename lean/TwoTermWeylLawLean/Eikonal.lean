module

public import TwoTermWeylLawLean.Transverse

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl

variable {d : ℕ} {Ω : Set (V d)} {x y : V d}

theorem sd_inside (hx : x ∈ Ω) : sd Ω x = infDist x Ωᶜ := by
  rw [sd,infDist_zero_of_mem hx,sub_zero]

theorem sd_positive (ho : IsOpen Ω) (hc : Ωᶜ.Nonempty) :
    0 < sd Ω x ↔ x ∈ Ω := by
  constructor
  · intro h
    by_contra hx
    rw [sd,infDist_zero_of_mem (show x ∈ Ωᶜ from hx),zero_sub] at h
    exact (neg_nonpos.mpr infDist_nonneg).not_gt h
  · intro hx
    rw [sd_inside hx,← infDist_pos_iff_notMem_closure hc,ho.isClosed_compl.closure_eq]
    exact not_not.mpr hx

/-- An interior nearest point gives an upper supporting quadratic for
the squared distance. Differentiability suffices for equality of the
gradients, with no uniqueness assumption on nearest points. -/
theorem unit_inside (ho : IsOpen Ω) (hc : Ωᶜ.Nonempty) (hx : x ∈ Ω)
    (hd : DifferentiableAt ℝ (sd Ω) x) : ‖normal Ω x‖ = 1 := by
  obtain ⟨y,hy,he⟩ := ho.isClosed_compl.exists_infDist_eq_dist hc x
  have hs := (sd_positive ho hc).mpr hx
  have heq : sd Ω x = ‖x - y‖ := by rw [sd_inside hx,he,dist_eq_norm]
  have hm : IsLocalMax (fun z => sd Ω z ^ 2 - ‖z - y‖ ^ 2) x := by
    filter_upwards [ho.mem_nhds hx] with z hz
    have hle : sd Ω z ≤ ‖z - y‖ := by
      rw [sd_inside hz,← dist_eq_norm]
      exact infDist_le_dist_of_mem hy
    rw [heq,sub_self]
    exact sub_nonpos.mpr (pow_le_pow_left₀ ((sd_positive ho hc).mpr hz).le hle _)
  have hD := hm.hasFDerivAt_eq_zero
    ((hd.hasFDerivAt.pow 2).sub (((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y).norm_sq))
  have hgrad : sd Ω x • gradient (sd Ω) x = x - y := by
    apply ext_inner_right ℝ
    intro w
    have hh := DFunLike.congr_fun hD w
    change ((2 : ℕ) • sd Ω x ^ (2-1 : ℕ)) * fderiv ℝ (sd Ω) x w -
      (2 : ℕ) • ⟪x-y,w⟫ = (0 : ℝ) at hh
    rw [real_inner_smul_left,inner_gradient_left]
    norm_num at hh
    linarith
  have hnorm := congrArg norm hgrad
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs,← heq] at hnorm
  rw [normal,norm_neg]
  exact mul_left_cancel₀ hs.ne' (hnorm.trans (mul_one _).symm)

theorem outside_frontier (ho : IsOpen Ω) (hy : y ∈ frontier Ω) : y ∉ Ω := by
  simpa only [ho.interior_eq] using hy.2

/-- Boundary eikonal identity derived from the signed distance in Domain. -/
theorem normal_norm (hΩ : Domain Ω) (hy : y ∈ frontier Ω) : ‖normal Ω y‖ = 1 := by
  have ho := hΩ.2.2.1
  have hc : Ωᶜ.Nonempty := ⟨y,outside_frontier ho hy⟩
  have hd : ContDiffAt ℝ 1 (sd Ω) y := (hΩ.2.2.2.2 y hy).of_le (by simp)
  have : (𝓝[Ω] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hy.1
  have he : ∀ᶠ x in 𝓝[Ω] y, ‖normal Ω x‖ = 1 := by
    filter_upwards [self_mem_nhdsWithin,(hd.eventually (by simp)).filter_mono
      nhdsWithin_le_nhds] with x hx h
    exact unit_inside ho hc hx (h.differentiableAt one_ne_zero)
  exact tendsto_nhds_unique ((normal_continuous hΩ hy).norm.continuousWithinAt (s := Ω))
    (tendsto_const_nhds.congr' (he.mono fun _ h => h.symm))

theorem normal_self (hΩ : Domain Ω) (hy : y ∈ frontier Ω) :
    ⟪normal Ω y,normal Ω y⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq,normal_norm hΩ hy,one_pow]

theorem reflect_norm (hΩ : Domain Ω) (hy : y ∈ frontier Ω) (v : V d) :
    ‖reflect (normal Ω y) v‖ = ‖v‖ := by
  have he := inner_reflect (normal Ω y) v
  rw [normal_self hΩ hy,sub_self,mul_zero,add_zero,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

end Weyl
