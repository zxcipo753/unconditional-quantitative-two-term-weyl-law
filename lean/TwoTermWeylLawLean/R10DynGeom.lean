module

public import TwoTermWeylLawLean.R10GaussDiv
public import TwoTermWeylLawLean.R10DynSchwartz
public import TwoTermWeylLawLean.R9Majorants
public import Mathlib.Analysis.Calculus.ImplicitContDiff

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal BigOperators

namespace Weyl.Dyn

open Dirichlet Boundary MeasureId GaussDiv

variable {d n : ℕ}

/-! ## Section 1: Householder orthogonal frames and smooth local normal frames -/

/-- Householder reflection across the hyperplane orthogonal to `w ≠ 0` as a `LinearIsometryEquiv`. -/
def householder (w : V d) (hw : w ≠ 0) : V d ≃ₗᵢ[ℝ] V d where
  toFun x := x - (2 * inner ℝ x w / ‖w‖ ^ 2) • w
  invFun x := x - (2 * inner ℝ x w / ‖w‖ ^ 2) • w
  map_add' x y := by
    rw [inner_add_left, mul_add, add_div, add_smul]
    abel
  map_smul' c x := by
    rw [inner_smul_left, conj_trivial, smul_sub, smul_smul]
    congr 1
    simp only [RingHom.id_apply]
    congr 1
    ring
  left_inv x := by
    dsimp only
    have hwn : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    rw [inner_sub_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
    have hcoef : 2 * (inner ℝ x w - 2 * inner ℝ x w / ‖w‖ ^ 2 * ‖w‖ ^ 2) / ‖w‖ ^ 2 =
        -(2 * inner ℝ x w / ‖w‖ ^ 2) := by
      field_simp [hwn]; ring
    rw [hcoef, neg_smul, sub_neg_eq_add, sub_add_cancel]
  right_inv x := by
    dsimp only
    have hwn : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    rw [inner_sub_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
    have hcoef : 2 * (inner ℝ x w - 2 * inner ℝ x w / ‖w‖ ^ 2 * ‖w‖ ^ 2) / ‖w‖ ^ 2 =
        -(2 * inner ℝ x w / ‖w‖ ^ 2) := by
      field_simp [hwn]; ring
    rw [hcoef, neg_smul, sub_neg_eq_add, sub_add_cancel]
  norm_map' x := by
    have hwn : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    have hsq : ‖x - (2 * inner ℝ x w / ‖w‖ ^ 2) • w‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      field_simp [hwn]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem householder_apply (w : V d) (hw : w ≠ 0) (x : V d) :
    householder w hw x = x - (2 * inner ℝ x w / ‖w‖ ^ 2) • w := rfl

theorem householder_symm_apply (w : V d) (hw : w ≠ 0) (x : V d) :
    (householder w hw).symm x = x - (2 * inner ℝ x w / ‖w‖ ^ 2) • w := rfl

/-- Householder reflection along `u - v` maps unit vector `u` to unit vector `v`. -/
theorem householder_apply_unit {u v : V d} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hne : u ≠ v) :
    householder (u - v) (sub_ne_zero.mpr hne) u = v := by
  have hw0 : u - v ≠ 0 := sub_ne_zero.mpr hne
  have hwn : ‖u - v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw0)
  rw [householder_apply]
  have hnorm : ‖u - v‖ ^ 2 = 2 - 2 * inner ℝ u v := by
    rw [norm_sub_sq_real, hu, hv]; ring
  have hin : inner ℝ u (u - v) = 1 - inner ℝ u v := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hu]; ring
  have hcoef : 2 * inner ℝ u (u - v) / ‖u - v‖ ^ 2 = 1 := by
    rw [hin, hnorm]
    have hne' : 2 - 2 * inner ℝ u v ≠ 0 := hnorm ▸ hwn
    have h1ne : 1 - inner ℝ u v ≠ 0 := by intro h0; apply hne'; linarith
    field_simp [hne', h1ne]
  rw [hcoef, one_smul, sub_sub_cancel]

/-- Orthonormal frame `Q : V (n + 1) ≃ₗᵢ[ℝ] V (n + 1)` sending unit vector `v` to `axis (Fin.last n)`. -/
def unitFrame (v : V (n + 1)) (_hv : ‖v‖ = 1) : V (n + 1) ≃ₗᵢ[ℝ] V (n + 1) := by
  classical
  exact if h : v = axis (Fin.last n) then LinearIsometryEquiv.refl ℝ (V (n + 1))
  else householder (v - axis (Fin.last n)) (sub_ne_zero.mpr h)

theorem unitFrame_apply_self (v : V (n + 1)) (hv : ‖v‖ = 1) :
    unitFrame v hv v = axis (Fin.last n) := by
  unfold unitFrame
  split_ifs with h
  · simpa using h
  · exact householder_apply_unit hv (by simp [axis]) h

/-- In dimension `n + 1 ≥ 2`, every unit vector admits an orthogonal unit vector. -/
theorem exists_unit_orth (hn : 1 ≤ n) (v : V (n + 1)) (hv : ‖v‖ = 1) :
    ∃ u : V (n + 1), ‖u‖ = 1 ∧ inner ℝ u v = 0 := by
  let e₀ : V (n + 1) := axis (0 : Fin (n + 1))
  let e₁ : V (n + 1) := axis (Fin.last n)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, axis]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁, axis]
  have h0ne : (0 : Fin (n + 1)) ≠ Fin.last n := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have horth01 : inner ℝ e₁ e₀ = 0 := by
    simp [e₀, e₁, axis, EuclideanSpace.inner_single_right, h0ne.symm]
  let c : ℝ := inner ℝ e₀ v
  have hc_le : c ^ 2 ≤ 1 := by
    have h1 := abs_real_inner_le_norm e₀ v
    rw [he₀, hv, mul_one] at h1
    nlinarith [sq_abs c, abs_nonneg c]
  by_cases hlt : c ^ 2 < 1
  · let w : V (n + 1) := e₀ - c • v
    have hw_sq : ‖w‖ ^ 2 = 1 - c ^ 2 := by
      dsimp only [w]
      rw [norm_sub_sq_real, he₀, norm_smul, hv, mul_one, Real.norm_eq_abs, sq_abs,
        inner_smul_right]
      dsimp only [c]; ring
    have hw_pos : 0 < ‖w‖ := by
      by_contra h0
      have hw0 : ‖w‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg w)
      rw [hw0, zero_pow (by decide : 2 ≠ 0)] at hw_sq
      linarith
    refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
    · rw [inner_smul_left, conj_trivial]
      have hwv : inner ℝ w v = 0 := by
        dsimp only [w, c]
        rw [inner_sub_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, hv]
        ring
      rw [hwv, mul_zero]
  · have hc_eq : c ^ 2 = 1 := le_antisymm hc_le (not_lt.mp hlt)
    have hv_eq : v = c • e₀ := by
      have hsq : ‖v - c • e₀‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hv, norm_smul, he₀, mul_one, Real.norm_eq_abs, sq_abs,
          inner_smul_right, real_inner_comm e₀ v]
        change 1 ^ 2 - 2 * (c * c) + c ^ 2 = 0
        linarith
      have h0 : ‖v - c • e₀‖ = 0 := sq_eq_zero_iff.mp hsq
      exact sub_eq_zero.mp (norm_eq_zero.mp h0)
    refine ⟨e₁, he₁, ?_⟩
    rw [hv_eq, inner_smul_right, horth01, mul_zero]

/-- **Smooth Local Orthonormal Frame Family**: near any unit vector `v₀ ∈ S^n` (`n ≥ 1`), there
exists a family of linear isometries `Q v` sending `v ↦ axis (Fin.last n)` for unit `v` in
`ball v₀ (1 / 2)` such that BOTH `(v, x) ↦ Q v x` and `(v, x) ↦ (Q v).symm x` are `C^∞` on
`ball v₀ (1 / 2) ×ˢ univ`! -/
theorem smooth_unitFrame_nbhd (hn : 1 ≤ n) (v₀ : V (n + 1)) (hv₀ : ‖v₀‖ = 1) :
    ∃ Q : V (n + 1) → V (n + 1) ≃ₗᵢ[ℝ] V (n + 1),
      (∀ v, ‖v‖ = 1 → v ∈ ball v₀ (1 / 2) → Q v v = axis (Fin.last n)) ∧
      ContDiffOn ℝ ∞ (fun p : V (n + 1) × V (n + 1) => Q p.1 p.2) (ball v₀ (1 / 2) ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun p : V (n + 1) × V (n + 1) => (Q p.1).symm p.2) (ball v₀ (1 / 2) ×ˢ univ) := by
  classical
  obtain ⟨u₀, hu₀, horth⟩ := exists_unit_orth hn v₀ hv₀
  let H₀ : V (n + 1) ≃ₗᵢ[ℝ] V (n + 1) := unitFrame u₀ hu₀
  have hdist0 : 1 < ‖v₀ - u₀‖ := by
    have hsq : ‖v₀ - u₀‖ ^ 2 = 2 := by
      rw [norm_sub_sq_real, hv₀, hu₀, real_inner_comm u₀ v₀, horth]; ring
    nlinarith [norm_nonneg (v₀ - u₀)]
  have hne_ball : ∀ v ∈ ball v₀ (1 / 2), v ≠ u₀ := fun v hv heq => by
    rw [mem_ball, dist_eq_norm] at hv
    have htri : ‖v₀ - u₀‖ ≤ ‖v - v₀‖ := by
      rw [← heq, norm_sub_rev]
    linarith
  let Q : V (n + 1) → V (n + 1) ≃ₗᵢ[ℝ] V (n + 1) := fun v =>
    if h : v ≠ u₀ then (householder (v - u₀) (sub_ne_zero.mpr h)).trans H₀ else H₀
  have hQ_eq : ∀ v ∈ ball v₀ (1 / 2), ∀ x : V (n + 1),
      Q v x = H₀ (x - (2 * inner ℝ x (v - u₀) / ‖v - u₀‖ ^ 2) • (v - u₀)) := fun v hv x => by
    have hne := hne_ball v hv
    dsimp only [Q]
    split_ifs
    simp [householder_apply]
  have hQ_symm_eq : ∀ v ∈ ball v₀ (1 / 2), ∀ x : V (n + 1),
      (Q v).symm x = H₀.symm x - (2 * inner ℝ (H₀.symm x) (v - u₀) / ‖v - u₀‖ ^ 2) • (v - u₀) := fun v hv x => by
    have hne := hne_ball v hv
    dsimp only [Q]
    split_ifs
    simp [householder_symm_apply]
  have hopen : IsOpen (ball v₀ (1 / 2) ×ˢ (univ : Set (V (n + 1)))) :=
    isOpen_ball.prod isOpen_univ
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro v hv hvb
    have hne := hne_ball v hvb
    have hQv : Q v = (householder (v - u₀) (sub_ne_zero.mpr hne)).trans H₀ := by
      dsimp only [Q]
      split_ifs
      rfl
    rw [hQv, LinearIsometryEquiv.trans_apply, householder_apply_unit hv hu₀ hne]
    exact unitFrame_apply_self u₀ hu₀
  · -- Smoothness of (v, x) ↦ Q v x on ball v₀ (1/2) ×ˢ univ
    have hcd_raw : ContDiffOn ℝ ∞ (fun p : V (n + 1) × V (n + 1) =>
        H₀ (p.2 - (2 * inner ℝ p.2 (p.1 - u₀) / ‖p.1 - u₀‖ ^ 2) • (p.1 - u₀)))
        (ball v₀ (1 / 2) ×ˢ univ) := by
      have hw : ContDiff ℝ ∞ (fun p : V (n + 1) × V (n + 1) => p.1 - u₀) :=
        contDiff_fst.sub contDiff_const
      have hnum : ContDiff ℝ ∞ (fun p : V (n + 1) × V (n + 1) => 2 * inner ℝ p.2 (p.1 - u₀)) :=
        contDiff_const.mul (contDiff_snd.inner ℝ hw)
      have hden : ContDiff ℝ ∞ (fun p : V (n + 1) × V (n + 1) => ‖p.1 - u₀‖ ^ 2) :=
        hw.norm_sq ℝ
      have hdiv : ContDiffOn ℝ ∞ (fun p : V (n + 1) × V (n + 1) =>
          2 * inner ℝ p.2 (p.1 - u₀) / ‖p.1 - u₀‖ ^ 2) (ball v₀ (1 / 2) ×ˢ univ) :=
        hnum.contDiffOn.div hden.contDiffOn fun p hp =>
          pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hne_ball p.1 hp.1)))
      exact H₀.toContinuousLinearEquiv.contDiff.comp_contDiffOn
        (contDiff_snd.contDiffOn.sub (hdiv.smul hw.contDiffOn))
    exact hcd_raw.congr fun p hp => hQ_eq p.1 hp.1 p.2
  · -- Smoothness of (v, x) ↦ (Q v).symm x on ball v₀ (1/2) ×ˢ univ
    have hcd_raw : ContDiffOn ℝ ∞ (fun p : V (n + 1) × V (n + 1) =>
        H₀.symm p.2 - (2 * inner ℝ (H₀.symm p.2) (p.1 - u₀) / ‖p.1 - u₀‖ ^ 2) • (p.1 - u₀))
        (ball v₀ (1 / 2) ×ˢ univ) := by
      have hw : ContDiff ℝ ∞ (fun p : V (n + 1) × V (n + 1) => p.1 - u₀) :=
        contDiff_fst.sub contDiff_const
      have hH2 : ContDiff ℝ ∞ (fun p : V (n + 1) × V (n + 1) => H₀.symm p.2) :=
        H₀.symm.toContinuousLinearEquiv.contDiff.comp contDiff_snd
      have hnum : ContDiff ℝ ∞ (fun p : V (n + 1) × V (n + 1) => 2 * inner ℝ (H₀.symm p.2) (p.1 - u₀)) :=
        contDiff_const.mul (hH2.inner ℝ hw)
      have hden : ContDiff ℝ ∞ (fun p : V (n + 1) × V (n + 1) => ‖p.1 - u₀‖ ^ 2) :=
        hw.norm_sq ℝ
      have hdiv : ContDiffOn ℝ ∞ (fun p : V (n + 1) × V (n + 1) =>
          2 * inner ℝ (H₀.symm p.2) (p.1 - u₀) / ‖p.1 - u₀‖ ^ 2) (ball v₀ (1 / 2) ×ˢ univ) :=
        hnum.contDiffOn.div hden.contDiffOn fun p hp =>
          pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hne_ball p.1 hp.1)))
      exact hH2.contDiffOn.sub (hdiv.smul hw.contDiffOn)
    exact hcd_raw.congr fun p hp => hQ_symm_eq p.1 hp.1 p.2

/-! ## Section 2: Uniform two-sided smooth collar and exact nearest-point retraction -/

/-- Exact nearest-point boundary retraction `π(x) = x + sd Ω x • normal Ω x`. -/
def retract (Ω : Set (V d)) (x : V d) : V d :=
  x + sd Ω x • normal Ω x

theorem retract_frontier {Ω : Set (V d)} {y : V d} (hy : y ∈ frontier Ω) :
    retract Ω y = y := by
  unfold retract
  rw [sd_boundary hy, zero_smul, add_zero]

/-- On any point where `sd Ω` is differentiable, `retract Ω x` lands on `frontier Ω` and
`‖normal Ω x‖ = 1`! -/
theorem retract_mem_frontier_and_unit {Ω : Set (V d)} (hΩ : Domain Ω) {x : V d}
    (hd : DifferentiableAt ℝ (sd Ω) x) :
    retract Ω x ∈ frontier Ω ∧ ‖normal Ω x‖ = 1 := by
  have ho : IsOpen Ω := hΩ.2.2.1
  have hc : Ωᶜ.Nonempty := Collar.exterior_nonempty hΩ
  by_cases hxΩ : x ∈ Ω
  · -- Interior case: identical to `unit_inside`
    obtain ⟨y, hy, he⟩ := ho.isClosed_compl.exists_infDist_eq_dist hc x
    have hs : 0 < sd Ω x := (sd_positive ho hc).mpr hxΩ
    have heq : sd Ω x = ‖x - y‖ := by rw [sd_inside hxΩ, he, dist_eq_norm]
    have hm : IsLocalMax (fun z => sd Ω z ^ 2 - ‖z - y‖ ^ 2) x := by
      filter_upwards [ho.mem_nhds hxΩ] with z hz
      have hle : sd Ω z ≤ ‖z - y‖ := by
        rw [sd_inside hz, ← dist_eq_norm]
        exact infDist_le_dist_of_mem hy
      rw [heq, sub_self]
      exact sub_nonpos.mpr (pow_le_pow_left₀ ((sd_positive ho hc).mpr hz).le hle _)
    have hD := hm.hasFDerivAt_eq_zero
      ((hd.hasFDerivAt.pow 2).sub (((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y).norm_sq))
    have hgrad : sd Ω x • gradient (sd Ω) x = x - y := by
      apply ext_inner_right ℝ
      intro w
      have hh := DFunLike.congr_fun hD w
      change ((2 : ℕ) • sd Ω x ^ (2 - 1 : ℕ)) * fderiv ℝ (sd Ω) x w -
        (2 : ℕ) • inner ℝ (x - y) w = (0 : ℝ) at hh
      rw [real_inner_smul_left, inner_gradient_left]
      norm_num at hh
      linarith
    have hret : retract Ω x = y := by
      unfold retract normal
      rw [smul_neg, ← sub_eq_add_neg, hgrad, sub_sub_cancel]
    have hy_fr : y ∈ frontier Ω := by
      rw [ho.frontier_eq]
      refine ⟨mem_closure_iff.mpr fun U hU hyU => ?_, hy⟩
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU y hyU
      let t : ℝ := min (1 / 2) (δ / (2 * ‖x - y‖))
      have hxy_pos : 0 < ‖x - y‖ := heq ▸ hs
      have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
      have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      let z : V d := y + t • (x - y)
      have hzU : z ∈ U := hball (by
        rw [mem_ball, dist_eq_norm, show z - y = t • (x - y) by simp [z],
          norm_smul, Real.norm_of_nonneg ht_pos.le]
        have ht2 : t ≤ δ / (2 * ‖x - y‖) := min_le_right _ _
        have h1 := mul_le_mul_of_nonneg_right ht2 hxy_pos.le
        rw [div_mul_eq_mul_div, mul_div_assoc, show ‖x - y‖ / (2 * ‖x - y‖) = 1 / 2 by
          field_simp [hxy_pos.ne']] at h1
        linarith)
      have hzΩ : z ∈ Ω := by
        by_contra hzc
        have hle : sd Ω x ≤ dist x z := by
          rw [sd_inside hxΩ]; exact infDist_le_dist_of_mem hzc
        have hxz : dist x z = (1 - t) * ‖x - y‖ := by
          rw [dist_eq_norm, show x - z = (1 - t) • (x - y) by simp [z, sub_smul]; abel,
            norm_smul, Real.norm_of_nonneg (by linarith)]
        rw [hxz, heq] at hle
        nlinarith
      exact ⟨z, hzU, hzΩ⟩
    exact ⟨hret ▸ hy_fr, unit_inside ho hc hxΩ hd⟩
  · by_cases hxcl : x ∈ closure Ω
    · -- Frontier case
      have hy : x ∈ frontier Ω := by rw [ho.frontier_eq]; exact ⟨hxcl, hxΩ⟩
      exact ⟨by rw [retract_frontier hy]; exact hy, normal_norm hΩ hy⟩
    · -- Exterior case: `x ∉ closure Ω`, so `sd Ω x = -infDist x Ω < 0`
      have hne_cl : (closure Ω).Nonempty := hΩ.2.1.closure
      obtain ⟨y, hy, he⟩ := isClosed_closure.exists_infDist_eq_dist hne_cl x
      have hsd_neg : ∀ z ∉ closure Ω, sd Ω z = -infDist z (closure Ω) := fun z hz => by
        have hzc : z ∈ Ωᶜ := fun h => hz (subset_closure h)
        rw [sd, infDist_zero_of_mem hzc, zero_sub, Metric.infDist_closure]
      have hs_eq : sd Ω x = -‖x - y‖ := by
        rw [hsd_neg x hxcl, he, dist_eq_norm]
      have hxy_pos : 0 < ‖x - y‖ := by
        rw [← dist_eq_norm, dist_pos]
        intro hxy; exact hxcl (hxy ▸ hy)
      have hs_neg : sd Ω x < 0 := by linarith
      have hm : IsLocalMax (fun z => sd Ω z ^ 2 - ‖z - y‖ ^ 2) x := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxcl] with z hz
        have hle : infDist z (closure Ω) ≤ ‖z - y‖ := by
          rw [← dist_eq_norm]; exact infDist_le_dist_of_mem hy
        have hsq_le : sd Ω z ^ 2 ≤ ‖z - y‖ ^ 2 := by
          rw [hsd_neg z hz, neg_sq]
          exact pow_le_pow_left₀ infDist_nonneg hle 2
        rw [hs_eq, neg_sq, sub_self]
        exact sub_nonpos.mpr hsq_le
      have hD := hm.hasFDerivAt_eq_zero
        ((hd.hasFDerivAt.pow 2).sub (((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y).norm_sq))
      have hgrad : sd Ω x • gradient (sd Ω) x = x - y := by
        apply ext_inner_right ℝ
        intro w
        have hh := DFunLike.congr_fun hD w
        change ((2 : ℕ) • sd Ω x ^ (2 - 1 : ℕ)) * fderiv ℝ (sd Ω) x w -
          (2 : ℕ) • inner ℝ (x - y) w = (0 : ℝ) at hh
        rw [real_inner_smul_left, inner_gradient_left]
        norm_num at hh
        linarith
      have hret : retract Ω x = y := by
        unfold retract normal
        rw [smul_neg, ← sub_eq_add_neg, hgrad, sub_sub_cancel]
      have hnorm : ‖normal Ω x‖ = 1 := by
        have h1 := congrArg norm hgrad
        rw [norm_smul, Real.norm_eq_abs, abs_of_neg hs_neg, hs_eq, neg_neg] at h1
        rw [normal, norm_neg]
        exact mul_left_cancel₀ hxy_pos.ne' (h1.trans (mul_one _).symm)
      have hy_fr : y ∈ frontier Ω := by
        rw [ho.frontier_eq]
        refine ⟨hy, fun hyΩ => ?_⟩
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp ho y hyΩ
        let t : ℝ := min (1 / 2) (δ / (2 * ‖x - y‖))
        have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
        have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        let z : V d := y + t • (x - y)
        have hzΩ : z ∈ Ω := hball (by
          rw [mem_ball, dist_eq_norm, show z - y = t • (x - y) by simp [z],
            norm_smul, Real.norm_of_nonneg ht_pos.le]
          have ht2 : t ≤ δ / (2 * ‖x - y‖) := min_le_right _ _
          have h1 := mul_le_mul_of_nonneg_right ht2 hxy_pos.le
          rw [div_mul_eq_mul_div, mul_div_assoc, show ‖x - y‖ / (2 * ‖x - y‖) = 1 / 2 by
            field_simp [hxy_pos.ne']] at h1
          linarith)
        have hle : infDist x (closure Ω) ≤ dist x z := infDist_le_dist_of_mem (subset_closure hzΩ)
        have hxz : dist x z = (1 - t) * ‖x - y‖ := by
          rw [dist_eq_norm, show x - z = (1 - t) • (x - y) by simp [z, sub_smul]; abel,
            norm_smul, Real.norm_of_nonneg (by linarith)]
        rw [he, dist_eq_norm, hxz] at hle
        nlinarith
      exact ⟨hret ▸ hy_fr, hnorm⟩

/-- Helper: `|sd Ω z| ≤ ‖z - y‖` for any `y ∈ frontier Ω`. -/
private theorem abs_sd_le_norm_sub_frontier {Ω : Set (V d)} (hΩ : Domain Ω)
    {y : V d} (hy : y ∈ frontier Ω) (z : V d) : |sd Ω z| ≤ ‖z - y‖ := by
  have hyc : y ∈ Ωᶜ := fun h => hy.2 (by rwa [hΩ.2.2.1.interior_eq])
  by_cases hz : z ∈ Ω
  · rw [sd_inside hz, abs_of_nonneg infDist_nonneg, ← dist_eq_norm]
    exact infDist_le_dist_of_mem hyc
  · rw [sd, infDist_zero_of_mem (show z ∈ Ωᶜ from hz), zero_sub, abs_neg, abs_of_nonneg infDist_nonneg,
      ← dist_eq_norm]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨w, hwΩ, hwy⟩ := Metric.mem_closure_iff.mp hy.1 ε hε
    calc infDist z Ω ≤ dist z w := infDist_le_dist_of_mem hwΩ
      _ ≤ dist z y + dist y w := dist_triangle z y w
      _ ≤ dist z y + ε := by linarith

/-- Helper: `sd Ω z = 0 ↔ z ∈ frontier Ω` for any `Domain Ω`. -/
private theorem sd_eq_zero_iff_frontier {Ω : Set (V d)} (hΩ : Domain Ω) (z : V d) :
    sd Ω z = 0 ↔ z ∈ frontier Ω := by
  have ho := hΩ.2.2.1
  have hc := Collar.exterior_nonempty hΩ
  constructor
  · intro hz
    have hnotO : z ∉ Ω := fun h => ((sd_positive ho hc).mpr h).ne' hz
    have hcl : z ∈ closure Ω := by
      by_contra hnc
      have hpos : 0 < infDist z Ω := (infDist_pos_iff_notMem_closure hΩ.2.1).mp hnc
      have hz0 : infDist z Ωᶜ = 0 := infDist_zero_of_mem hnotO
      unfold sd at hz; linarith
    exact ⟨hcl, by rwa [ho.interior_eq]⟩
  · exact sd_boundary

/-- Helper: `normal Ω` is CONSTANT along the retraction segment `s ↦ x + s • normal Ω x`! -/
private theorem normal_retract_eq {Ω : Set (V d)} (hΩ : Domain Ω) {r₂ : ℝ}
    (hc2 : ∀ z : V d, |sd Ω z| ≤ r₂ → ContDiffAt ℝ 2 (sd Ω) z)
    {x : V d} (hx : |sd Ω x| ≤ r₂) :
    normal Ω (retract Ω x) = normal Ω x := by
  by_cases hs0 : sd Ω x = 0
  · simp [retract, hs0]
  have hret_x := retract_mem_frontier_and_unit hΩ ((hc2 x hx).differentiableAt (by norm_num))
  let γ : ℝ → V d := fun s => x + s • normal Ω x
  have hγ_sd_le : ∀ s ∈ uIcc (0 : ℝ) (sd Ω x), |sd Ω (γ s)| ≤ r₂ := fun s hs => by
    have hle : |sd Ω (γ s)| ≤ ‖γ s - retract Ω x‖ :=
      abs_sd_le_norm_sub_frontier hΩ hret_x.1 (γ s)
    have hdiff : γ s - retract Ω x = (s - sd Ω x) • normal Ω x := by
      simp only [γ, retract]; module
    rw [hdiff, norm_smul, hret_x.2, mul_one, Real.norm_eq_abs] at hle
    have habs : |s - sd Ω x| ≤ |sd Ω x| := by
      rcases le_or_gt 0 (sd Ω x) with hpos | hneg
      · rw [uIcc_of_le hpos] at hs
        rw [abs_of_nonpos (by linarith [hs.2]), abs_of_nonneg hpos]; linarith [hs.1]
      · rw [uIcc_of_ge hneg.le] at hs
        rw [abs_of_nonneg (by linarith [hs.1]), abs_of_neg hneg]; linarith [hs.2]
    exact hle.trans (habs.trans hx)
  let g : ℝ → ℝ := fun s => 1 - inner ℝ (normal Ω (γ s)) (normal Ω x)
  have hg_nn : ∀ s ∈ uIcc (0 : ℝ) (sd Ω x), 0 ≤ g s := fun s hs => by
    have hret_s := retract_mem_frontier_and_unit hΩ ((hc2 (γ s) (hγ_sd_le s hs)).differentiableAt (by norm_num))
    have hcs := (le_abs_self _).trans (abs_real_inner_le_norm (normal Ω (γ s)) (normal Ω x))
    rw [hret_s.2, hret_x.2, mul_one] at hcs
    dsimp only [g]; linarith
  have hg_cont : ContinuousOn g (uIcc (0 : ℝ) (sd Ω x)) := fun s hs => by
    have hsd_cd : ContDiffAt ℝ 2 (sd Ω) (γ s) := hc2 (γ s) (hγ_sd_le s hs)
    have hnorm_cont : ContinuousAt (normal Ω) (γ s) := by
      have heq : normal Ω = fun z => -gradient (sd Ω) z := by ext z; simp [normal]
      rw [heq]
      exact ((InnerProductSpace.toDual ℝ (V d)).symm.toContinuousLinearEquiv.continuous.continuousAt.comp
        (hsd_cd.continuousAt_fderiv (by norm_num))).neg
    have hγ_cont : ContinuousAt γ s := (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    exact (continuousAt_const.sub ((hnorm_cont.comp hγ_cont).inner continuousAt_const)).continuousWithinAt
  have hftc : (∫ s in (0 : ℝ)..(sd Ω x), g s) = 0 := by
    have hd : ∀ s ∈ uIcc (0 : ℝ) (sd Ω x),
        HasDerivAt (fun r => r + sd Ω (γ r)) (g s) s := fun s hs => by
      have hγ_d : HasDerivAt γ (normal Ω x) s := by
        simpa [γ] using ((hasDerivAt_id s).smul_const (normal Ω x)).const_add x
      have hsd_d : HasFDerivAt (sd Ω) (fderiv ℝ (sd Ω) (γ s)) (γ s) :=
        ((hc2 (γ s) (hγ_sd_le s hs)).differentiableAt (by norm_num)).hasFDerivAt
      have hcomp := (hasDerivAt_id s).add (hsd_d.comp_hasDerivAt s hγ_d)
      refine hcomp.congr_deriv ?_
      have hev := Variation.normal_eval Ω (γ s) (normal Ω x)
      dsimp only [g]; linarith
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hg_cont.intervalIntegrable)
    rw [hval]
    have h0 : γ 0 = x := by simp [γ]
    have h1 : γ (sd Ω x) = retract Ω x := rfl
    rw [h0, h1, sd_boundary hret_x.1]
    ring
  -- Continuous nonnegative g on uIcc 0 (sd Ω x) with integral 0 must vanish at sd Ω x!
  have hg_end : g (sd Ω x) = 0 := by
    by_contra hne
    have hpos : 0 < g (sd Ω x) := lt_of_le_of_ne (hg_nn (sd Ω x) right_mem_uIcc) (Ne.symm hne)
    have hcont_at : ContinuousWithinAt g (uIcc (0 : ℝ) (sd Ω x)) (sd Ω x) := hg_cont _ right_mem_uIcc
    have hev := hcont_at.eventually (lt_mem_nhds (half_lt_self hpos))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
    rcases lt_or_gt_of_ne hs0 with hneg | hgt
    · -- sd Ω x < 0: ∫_{sd Ω x}^0 g = 0, positive on [sd Ω x, sd Ω x + δ]
      let δ : ℝ := min (ε / 2) (-(sd Ω x) / 2)
      have hδ : 0 < δ := lt_min (by positivity) (by linarith)
      have hle1 : sd Ω x + δ ≤ 0 := by have : δ ≤ -(sd Ω x) / 2 := min_le_right _ _; linarith
      have hint1 : IntervalIntegrable g volume (sd Ω x) (sd Ω x + δ) :=
        (hg_cont.mono (by rw [uIcc_of_ge hneg.le, uIcc_of_le (by linarith)]; exact Icc_subset_Icc_right hle1)).intervalIntegrable
      have hint2 : IntervalIntegrable g volume (sd Ω x + δ) 0 :=
        (hg_cont.mono (by rw [uIcc_of_ge hneg.le, uIcc_of_le hle1]; exact Icc_subset_Icc_left (by linarith))).intervalIntegrable
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
      rw [intervalIntegral.integral_symm 0 (sd Ω x), hftc, neg_zero] at hsplit
      have hpart1 : (g (sd Ω x) / 2) * δ ≤ ∫ s in (sd Ω x)..(sd Ω x + δ), g s := by
        have hc_int : (∫ _s in (sd Ω x)..(sd Ω x + δ), g (sd Ω x) / 2) = (g (sd Ω x) / 2) * δ := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        rw [← hc_int]
        refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hint1 fun s hs => ?_
        have hmem : s ∈ uIcc (0 : ℝ) (sd Ω x) := by rw [uIcc_of_ge hneg.le]; exact ⟨hs.1, hs.2.trans hle1⟩
        have hdist : s ∈ ball (sd Ω x) ε := by
          rw [mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
          have : δ ≤ ε / 2 := min_le_left _ _; linarith [hs.2]
        exact (hball ⟨hdist, hmem⟩).le
      have hpart2 : 0 ≤ ∫ s in (sd Ω x + δ)..0, g s :=
        intervalIntegral.integral_nonneg hle1 fun s hs =>
          hg_nn s (by rw [uIcc_of_ge hneg.le]; exact ⟨by linarith [hs.1], hs.2⟩)
      nlinarith
    · -- 0 < sd Ω x: ∫_0^{sd Ω x} g = 0, positive on [sd Ω x - δ, sd Ω x]
      let δ : ℝ := min (ε / 2) (sd Ω x / 2)
      have hδ : 0 < δ := lt_min (by positivity) (by linarith)
      have hge0 : 0 ≤ sd Ω x - δ := by have : δ ≤ sd Ω x / 2 := min_le_right _ _; linarith
      have hint1 : IntervalIntegrable g volume 0 (sd Ω x - δ) :=
        (hg_cont.mono (by rw [uIcc_of_le hgt.le, uIcc_of_le hge0]; exact Icc_subset_Icc_right (by linarith))).intervalIntegrable
      have hint2 : IntervalIntegrable g volume (sd Ω x - δ) (sd Ω x) :=
        (hg_cont.mono (by rw [uIcc_of_le hgt.le, uIcc_of_le (by linarith)]; exact Icc_subset_Icc_left hge0)).intervalIntegrable
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
      rw [hftc] at hsplit
      have hpart1 : 0 ≤ ∫ s in (0 : ℝ)..(sd Ω x - δ), g s :=
        intervalIntegral.integral_nonneg hge0 fun s hs =>
          hg_nn s (by rw [uIcc_of_le hgt.le]; exact ⟨hs.1, by linarith [hs.2]⟩)
      have hpart2 : (g (sd Ω x) / 2) * δ ≤ ∫ s in (sd Ω x - δ)..(sd Ω x), g s := by
        have hc_int : (∫ _s in (sd Ω x - δ)..(sd Ω x), g (sd Ω x) / 2) = (g (sd Ω x) / 2) * δ := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        rw [← hc_int]
        refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hint2 fun s hs => ?_
        have hmem : s ∈ uIcc (0 : ℝ) (sd Ω x) := by rw [uIcc_of_le hgt.le]; exact ⟨hge0.trans hs.1, hs.2⟩
        have hdist : s ∈ ball (sd Ω x) ε := by
          rw [mem_ball, Real.dist_eq, abs_of_nonpos (by linarith [hs.2])]
          have : δ ≤ ε / 2 := min_le_left _ _; linarith [hs.1]
        exact (hball ⟨hdist, hmem⟩).le
      nlinarith
  -- From inner (normal Ω (retract Ω x)) (normal Ω x) = 1 and both unit norms, deduce equality!
  have hinner1 : inner ℝ (normal Ω (retract Ω x)) (normal Ω x) = 1 := by
    change 1 - inner ℝ (normal Ω (retract Ω x)) (normal Ω x) = 0 at hg_end; linarith
  have hnorm_y : ‖normal Ω (retract Ω x)‖ = 1 := normal_norm hΩ hret_x.1
  have hsq : ‖normal Ω (retract Ω x) - normal Ω x‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hnorm_y, hret_x.2, hinner1]; ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-- Helper: `insertV (Fin.last n)` as a `C^∞` continuous linear map on `V n × ℝ`. -/
def insertLastCLM (n : ℕ) : (V n × ℝ) →L[ℝ] V (n + 1) where
  toFun p := insertV (Fin.last n) p.1 p.2
  map_add' p q := insertV_add (Fin.last n) p.1 q.1 p.2 q.2
  map_smul' c p := insertV_smul (Fin.last n) c p.1 p.2
  cont := continuous_insertV (Fin.last n)

/-- Projection `projV (Fin.last n)` as a continuous linear map of norm `≤ 1`. -/
def projLastCLM (n : ℕ) : V (n + 1) →L[ℝ] V n :=
  LinearMap.mkContinuous
    { toFun := projV (Fin.last n)
      map_add' := fun x y => by ext j; simp [projV]
      map_smul' := fun c x => by ext j; simp [projV] }
    1 (fun x => by
      rw [one_mul]
      have hsq : ‖projV (Fin.last n) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
        have hsub : ∑ j : Fin n, ‖projV (Fin.last n) x j‖ ^ 2 =
            ∑ j : Fin n, ‖x j.castSucc‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hsuc : (Fin.last n).succAbove j = j.castSucc := congrFun Fin.succAbove_last j
          simp only [projV, hsuc]
        rw [hsub]
        linarith [sq_nonneg ‖x (Fin.last n)‖]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq)

theorem norm_projLastCLM_le (n : ℕ) (x : V (n + 1)) : ‖projLastCLM n x‖ ≤ ‖x‖ := by
  have hsq : ‖projLastCLM n x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    change ‖projV (Fin.last n) x‖ ^ 2 ≤ ‖x‖ ^ 2
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    have hsub : ∑ j : Fin n, ‖projV (Fin.last n) x j‖ ^ 2 = ∑ j : Fin n, ‖x j.castSucc‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsuc : (Fin.last n).succAbove j = j.castSucc := congrFun Fin.succAbove_last j
      simp only [projV, hsuc]
    rw [hsub]; linarith [sq_nonneg ‖x (Fin.last n)‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

@[simp]
theorem insertLastCLM_apply (u : V n) (s : ℝ) :
    insertLastCLM n (u, s) = insertV (Fin.last n) u s := rfl

theorem insertLast_norm_sq (u : V n) (s : ℝ) :
    ‖insertV (Fin.last n) u s‖ ^ 2 = ‖u‖ ^ 2 + s ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  have hlast : ‖insertV (Fin.last n) u s (Fin.last n)‖ ^ 2 = s ^ 2 := by
    rw [insertV_apply_self, Real.norm_eq_abs, sq_abs]
  rw [hlast]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsuc : (Fin.last n).succAbove j = j.castSucc := congrFun Fin.succAbove_last j
  rw [← hsuc, insertV_apply_succAbove]

theorem insertLast_inner (u₁ u₂ : V n) (s₁ s₂ : ℝ) :
    inner ℝ (insertV (Fin.last n) u₁ s₁) (insertV (Fin.last n) u₂ s₂) =
      inner ℝ u₁ u₂ + s₁ * s₂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc]
  have hlast : inner ℝ (insertV (Fin.last n) u₁ s₁ (Fin.last n)) (insertV (Fin.last n) u₂ s₂ (Fin.last n)) =
      s₁ * s₂ := by
    rw [insertV_apply_self, insertV_apply_self, real_inner_eq_re_inner]; simp [mul_comm]
  rw [hlast]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsuc : (Fin.last n).succAbove j = j.castSucc := congrFun Fin.succAbove_last j
  rw [← hsuc, insertV_apply_succAbove, insertV_apply_succAbove]

/-- Factored Step 1 of the tubular bootstrap: smooth local boundary graph `φy` at `y ∈ frontier Ω`
with `φy 0 = 0`, `fderiv ℝ φy 0 = 0`, and `sd Ω (y + Qy.symm (insertLast u s)) = 0 ↔ φy u = s` near `(0, 0)`. -/
private theorem tubular_graph_of_frontier_succ {Ω : Set (V (n + 1))} (hΩ : Domain Ω)
    {y : V (n + 1)} (hy_fr : y ∈ frontier Ω)
    (Qy : V (n + 1) ≃ₗᵢ[ℝ] V (n + 1)) (hQy_n : Qy (-normal Ω y) = axis (Fin.last n)) :
    ∃ φy : V n → ℝ, φy 0 = 0 ∧ ContDiffAt ℝ ∞ φy 0 ∧ fderiv ℝ φy 0 = 0 ∧
      ∀ᶠ v : V n × ℝ in 𝓝 (0, 0),
        sd Ω (y + Qy.symm (insertLastCLM n v)) = 0 ↔ φy v.1 = v.2 := by
  let Fy : V n × ℝ → ℝ := fun p => sd Ω (y + Qy.symm (insertLastCLM n p))
  have hsd_y_cd : ContDiffAt ℝ ∞ (sd Ω) y := hΩ.2.2.2.2 y hy_fr
  have hFy_0 : Fy (0, 0) = 0 := by
    dsimp only [Fy]
    have h0 : insertLastCLM n ((0 : V n), (0 : ℝ)) = 0 := map_zero _
    rw [h0, map_zero, add_zero]; exact sd_boundary hy_fr
  have hFy_cd : ContDiffAt ℝ ∞ Fy (0, 0) := by
    have hpt : ContDiffAt ℝ ∞ (fun p : V n × ℝ => y + Qy.symm (insertLastCLM n p)) (0, 0) :=
      contDiffAt_const.add (Qy.symm.toContinuousLinearMap.contDiff.comp (insertLastCLM n).contDiff).contDiffAt
    have hval0 : y + Qy.symm (insertLastCLM n ((0 : V n), (0 : ℝ))) = y := by
      have h0 : insertLastCLM n ((0 : V n), (0 : ℝ)) = 0 := map_zero _
      rw [h0, map_zero, add_zero]
    change ContDiffAt ℝ ∞ (sd Ω ∘ fun p : V n × ℝ => y + Qy.symm (insertLastCLM n p)) (0, 0)
    exact ContDiffAt.comp (0, 0) (by rw [hval0]; exact hsd_y_cd) hpt
  have hQy_symm_last : Qy.symm (axis (Fin.last n)) = -normal Ω y := by
    rw [← hQy_n, LinearIsometryEquiv.symm_apply_apply]
  have hFy_ds0 : fderiv ℝ Fy (0, 0) (0, 1) = 1 := by
    have hline : HasDerivAt (fun s : ℝ => y + Qy.symm (insertLastCLM n (0, s))) (-normal Ω y) 0 := by
      have heq : (fun s : ℝ => y + Qy.symm (insertLastCLM n (0, s))) = fun s => y + s • (-normal Ω y) := by
        funext s
        have h1 : insertLastCLM n ((0 : V n), s) = s • axis (Fin.last n) := by
          ext k
          rcases Fin.eq_self_or_eq_succAbove (Fin.last n) k with rfl | ⟨j, rfl⟩
          · simp [axis, insertV_apply_self, EuclideanSpace.single]
          · rw [insertLastCLM_apply, insertV_apply_succAbove]
            simp [axis, EuclideanSpace.single]
        rw [h1, map_smul, hQy_symm_last]
      rw [heq]; simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (-normal Ω y)).const_add y
    have h1 : HasDerivAt (fun s : ℝ => Fy (0, s)) (fderiv ℝ (sd Ω) y (-normal Ω y)) 0 := by
      have hd : HasFDerivAt (sd Ω) (fderiv ℝ (sd Ω) y) (y + Qy.symm (insertLastCLM n ((0 : V n), (0 : ℝ)))) := by
        have h0 : insertLastCLM n ((0 : V n), (0 : ℝ)) = 0 := map_zero _
        rw [h0, map_zero, add_zero]; exact (hsd_y_cd.differentiableAt (by simp)).hasFDerivAt
      exact hd.comp_hasDerivAt 0 hline
    have h2 : HasDerivAt (fun s : ℝ => Fy (0, s)) (fderiv ℝ Fy (0, 0) (0, 1)) 0 :=
      (hFy_cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_const (0 : ℝ) (0 : V n)).prodMk (hasDerivAt_id' (0 : ℝ)))
    rw [h2.unique h1, map_neg]
    have h3 := Variation.normal_eval Ω y (normal Ω y)
    have h4 := normal_self hΩ hy_fr
    linarith
  have hinv_F : (fderiv ℝ Fy (0, 0) ∘L ContinuousLinearMap.inr ℝ (V n) ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.refl ℝ ℝ, ContinuousLinearMap.ext fun r => ?_⟩
    change r = fderiv ℝ Fy (0, 0) (0, r)
    rw [show ((0 : V n), r) = r • ((0 : V n), (1 : ℝ)) by simp, map_smul, hFy_ds0, smul_eq_mul, mul_one]
  have hp_ne : (∞ : ℕ∞ω) ≠ 0 := by simp
  let φy : V n → ℝ := hFy_cd.implicitFunction hp_ne hinv_F
  have hφy_0 : φy 0 = 0 := hFy_cd.implicitFunction_apply_self hp_ne hinv_F
  have hφy_cd : ContDiffAt ℝ ∞ φy 0 := hFy_cd.contDiffAt_implicitFunction hp_ne hinv_F
  have hφy_iff : ∀ᶠ v : V n × ℝ in 𝓝 (0, 0), Fy v = 0 ↔ φy v.1 = v.2 := by
    filter_upwards [hFy_cd.eventually_apply_eq_iff_implicitFunction hp_ne hinv_F] with v hv
    rwa [hFy_0] at hv
  have hφy_d0 : fderiv ℝ φy 0 = 0 := by
    have hFy_du : ∀ w : V n, fderiv ℝ Fy (0, 0) (w, 0) = 0 := fun w => by
      have hline : HasDerivAt (fun r : ℝ => y + Qy.symm (insertLastCLM n (r • w, 0)))
          (Qy.symm (insertV (Fin.last n) w 0)) 0 := by
        have heq : (fun r : ℝ => y + Qy.symm (insertLastCLM n (r • w, 0))) =
            fun r => y + r • Qy.symm (insertV (Fin.last n) w 0) := by
          funext r
          rw [insertLastCLM_apply, ← map_smul]
          congr 2
          simpa using insertV_smul (Fin.last n) r w 0
        rw [heq]; simpa using ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add y
      have h1 : HasDerivAt (fun r : ℝ => Fy (r • w, 0)) (fderiv ℝ (sd Ω) y (Qy.symm (insertV (Fin.last n) w 0))) 0 := by
        have hd : HasFDerivAt (sd Ω) (fderiv ℝ (sd Ω) y) (y + Qy.symm (insertLastCLM n (((0 : ℝ) • w), (0 : ℝ)))) := by
          rw [zero_smul, show insertLastCLM n ((0 : V n), (0 : ℝ)) = 0 from map_zero _, map_zero, add_zero]
          exact (hsd_y_cd.differentiableAt (by simp)).hasFDerivAt
        exact hd.comp_hasDerivAt 0 hline
      have hline2 : HasDerivAt (fun r : ℝ => (r • w, (0 : ℝ))) (w, (0 : ℝ)) 0 := by
        have hsm : HasDerivAt (fun r : ℝ => r • w) w 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
        exact hsm.prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
      have hFy_d0' : HasFDerivAt Fy (fderiv ℝ Fy (0, 0)) ((fun r : ℝ => (r • w, (0 : ℝ))) 0) := by
        dsimp only; rw [zero_smul]; exact (hFy_cd.differentiableAt (by simp)).hasFDerivAt
      have h2 : HasDerivAt (fun r : ℝ => Fy (r • w, 0)) (fderiv ℝ Fy (0, 0) (w, 0)) 0 :=
        HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => (r • w, (0 : ℝ))) 0 hFy_d0' hline2
      rw [h2.unique h1]
      have hneval := Variation.normal_eval Ω y (Qy.symm (insertV (Fin.last n) w 0))
      have horth : inner ℝ (normal Ω y) (Qy.symm (insertV (Fin.last n) w 0)) = 0 := by
        have h1 := Qy.inner_map_map (-normal Ω y) (Qy.symm (insertV (Fin.last n) w 0))
        rw [hQy_n, Qy.apply_symm_apply, inner_neg_left] at h1
        have h2 : inner ℝ (axis (Fin.last n)) (insertV (Fin.last n) w 0) = 0 := by
          rw [axis, EuclideanSpace.inner_single_left]; simp [insertV_apply_self]
        linarith
      linarith
    have hev0 : (fun u : V n => Fy (u, φy u)) =ᶠ[𝓝 (0 : V n)] fun _ => 0 := by
      have hcont : ContinuousAt (fun u => (u, φy u)) 0 := continuousAt_id.prodMk hφy_cd.continuousAt
      have hiff' : ∀ᶠ v : V n × ℝ in 𝓝 ((0 : V n), φy 0), Fy v = 0 ↔ φy v.1 = v.2 := by
        rwa [hφy_0]
      filter_upwards [hcont.eventually hiff'] with u hu
      exact hu.mpr rfl
    have hFy_at0 : HasFDerivAt Fy (fderiv ℝ Fy (0, 0)) ((0 : V n), φy 0) := by
      rw [hφy_0]; exact (hFy_cd.differentiableAt (by simp)).hasFDerivAt
    have hcomp := hFy_at0.comp (0 : V n)
      ((hasFDerivAt_id (0 : V n)).prodMk (hφy_cd.differentiableAt (by simp)).hasFDerivAt)
    have h0' : fderiv ℝ (fun u => Fy (u, φy u)) 0 = 0 := by
      rw [hev0.fderiv_eq]; simp
    ext w
    have hw := congrArg (fun L => L w) (hcomp.fderiv.symm.trans h0')
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply] at hw
    change fderiv ℝ Fy (0, 0) (w, fderiv ℝ φy 0 w) = 0 at hw
    have hsplit : ((w, fderiv ℝ φy 0 w) : V n × ℝ) = (w, 0) + (fderiv ℝ φy 0 w) • ((0 : V n), (1 : ℝ)) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, hFy_du w, hFy_ds0, smul_eq_mul, mul_one, zero_add] at hw
    exact hw
  exact ⟨φy, hφy_0, hφy_cd, hφy_d0, hφy_iff⟩

private theorem contDiffAt_sub_fst_snd {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → E} {x : E} {y : F} (hf : ContDiffAt ℝ ∞ f y) :
    ContDiffAt ℝ ∞ (fun q : E × F => f q.2 - q.1) (x, y) :=
  (hf.comp (x, y) contDiff_snd.contDiffAt).sub contDiff_fst.contDiffAt

private theorem fderiv_sub_fst_inr {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → E} {x : E} {y : F} (hf : DifferentiableAt ℝ f y) :
    fderiv ℝ (fun q : E × F => f q.2 - q.1) (x, y) ∘L ContinuousLinearMap.inr ℝ E F = fderiv ℝ f y := by
  have hG : HasFDerivAt (fun q : E × F => f q.2 - q.1)
      ((fderiv ℝ f y).comp (ContinuousLinearMap.snd ℝ E F) - ContinuousLinearMap.fst ℝ E F) (x, y) :=
    (hf.hasFDerivAt.comp (x, y) hasFDerivAt_snd).sub hasFDerivAt_fst
  rw [hG.fderiv]
  ext p
  change fderiv ℝ f y p - 0 = fderiv ℝ f y p
  exact sub_zero _

/-- Factored Step 2 of the tubular bootstrap: derivative `DE(0, s₀)` of the tubular map
`E(u, s) = z(u) - s • normal Ω (z u)` is injective, hence `D_2 (E q.2 - q.1)` is invertible! -/
private theorem tubular_map_invertible_succ {Ω : Set (V (n + 1))} (hΩ : Domain Ω)
    {C_N s₀ : ℝ} (hCN : 0 ≤ C_N)
    {y x : V (n + 1)} (hCN_y : ‖fderiv ℝ (normal Ω) y‖ ≤ C_N) (hs₀_CN : |s₀| * C_N ≤ 1 / 4)
    (hy_fr : y ∈ frontier Ω)
    (Qy : V (n + 1) ≃ₗᵢ[ℝ] V (n + 1)) (hQy_n : Qy (-normal Ω y) = axis (Fin.last n))
    {φy : V n → ℝ} (hφy_0 : φy 0 = 0) (hφy_cd : ContDiffAt ℝ ∞ φy 0) (hφy_d0 : fderiv ℝ φy 0 = 0) :
    let z : V n → V (n + 1) := fun u => y + Qy.symm (insertLastCLM n (u, φy u))
    let E : V n × ℝ → V (n + 1) := fun p => z p.1 - p.2 • normal Ω (z p.1)
    let G : V (n + 1) × (V n × ℝ) → V (n + 1) := fun q => E q.2 - q.1
    ContDiffAt ℝ ∞ G (x, (0, s₀)) ∧
      (fderiv ℝ G (x, (0, s₀)) ∘L ContinuousLinearMap.inr ℝ (V (n + 1)) (V n × ℝ)).IsInvertible := by
  intro z E G
  have hsd_y_cd : ContDiffAt ℝ ∞ (sd Ω) y := hΩ.2.2.2.2 y hy_fr
  have hQy_symm_last : Qy.symm (axis (Fin.last n)) = -normal Ω y := by
    rw [← hQy_n, LinearIsometryEquiv.symm_apply_apply]
  have hz_0 : z 0 = y := by
    simp only [z, hφy_0, show insertLastCLM n ((0 : V n), (0 : ℝ)) = 0 from map_zero _, map_zero, add_zero]
  have hz_cd : ContDiffAt ℝ ∞ z 0 :=
    contDiffAt_const.add ((Qy.symm.toContinuousLinearMap.contDiff.comp (insertLastCLM n).contDiff).contDiffAt.comp 0
      (contDiffAt_id.prodMk hφy_cd))
  have hnorm_y_cd : ContDiffAt ℝ ∞ (normal Ω) y := by
    have heq : normal Ω = fun w => -gradient (sd Ω) w := by ext w; simp [normal]
    rw [heq]
    exact ((InnerProductSpace.toDual ℝ (V (n + 1))).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp y
      (hsd_y_cd.fderiv_right (by simp))).neg
  have hE_cd : ContDiffAt ℝ ∞ E (0, s₀) := by
    have hnorm_z : ContDiffAt ℝ ∞ (normal Ω) (z ((0 : V n), s₀).1) := by rw [hz_0]; exact hnorm_y_cd
    exact (hz_cd.comp ((0 : V n), s₀) contDiff_fst.contDiffAt).sub
      (contDiff_snd.contDiffAt.smul (hnorm_z.comp ((0 : V n), s₀)
        (hz_cd.comp ((0 : V n), s₀) contDiff_fst.contDiffAt)))
  have hG_cd : ContDiffAt ℝ ∞ G (x, (0, s₀)) :=
    contDiffAt_sub_fst_snd hE_cd
  refine ⟨hG_cd, ?_⟩
  let L0 : (V n × ℝ) ≃L[ℝ] V (n + 1) :=
    (ContinuousLinearEquiv.ofContinuousLinearMap (insertLastCLM n)
      ((projLastCLM n).prod (EuclideanSpace.proj (Fin.last n)))
      (ContinuousLinearMap.ext fun v => by
        ext k
        rcases Fin.eq_self_or_eq_succAbove (Fin.last n) k with rfl | ⟨j, rfl⟩
        · simp [insertLastCLM, insertV_apply_self]
        · change (insertV (Fin.last n) (projV (Fin.last n) v) (v (Fin.last n))) ((Fin.last n).succAbove j) = _
          rw [insertV_apply_succAbove]; rfl)
      (ContinuousLinearMap.ext fun ⟨u, s⟩ => by
        refine Prod.ext ?_ ?_
        · ext j
          change (insertV (Fin.last n) u s) ((Fin.last n).succAbove j) = u j
          rw [insertV_apply_succAbove]
        · simp [insertLastCLM, insertV_apply_self])).trans Qy.symm.toContinuousLinearEquiv
  have hL0_apply : ∀ p : V n × ℝ, L0 p = Qy.symm (insertV (Fin.last n) p.1 p.2) := fun _ => rfl
  have hDz0 : fderiv ℝ z 0 = L0.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (V n) ℝ) := by
    have hd : HasFDerivAt z (Qy.symm.toContinuousLinearMap.comp
        ((insertLastCLM n).comp ((ContinuousLinearMap.id ℝ (V n)).prod (fderiv ℝ φy 0)))) 0 :=
      (Qy.symm.toContinuousLinearMap.hasFDerivAt.comp 0
        ((insertLastCLM n).hasFDerivAt.comp 0
          ((hasFDerivAt_id (0 : V n)).prodMk (hφy_cd.differentiableAt (by simp)).hasFDerivAt))).const_add y
    rw [hd.fderiv, hφy_d0]; ext w; rfl
  have hDE0 : ∀ p : V n × ℝ, fderiv ℝ E (0, s₀) p =
      L0 p - s₀ • fderiv ℝ (normal Ω) y (L0 (p.1, 0)) := fun p => by
    have hz1 : HasFDerivAt (fun q : V n × ℝ => z q.1)
        ((fderiv ℝ z 0).comp (ContinuousLinearMap.fst ℝ (V n) ℝ)) (0, s₀) :=
      HasFDerivAt.comp (g := z) (f := Prod.fst) ((0 : V n), s₀)
        (hz_cd.differentiableAt (by simp)).hasFDerivAt hasFDerivAt_fst
    have hny_at : HasFDerivAt (normal Ω) (fderiv ℝ (normal Ω) y) (z ((0 : V n), s₀).1) := by
      rw [hz_0]; exact (hnorm_y_cd.differentiableAt (by simp)).hasFDerivAt
    have hn1 : HasFDerivAt (fun q : V n × ℝ => normal Ω (z q.1))
        ((fderiv ℝ (normal Ω) y).comp ((fderiv ℝ z 0).comp (ContinuousLinearMap.fst ℝ (V n) ℝ))) (0, s₀) :=
      HasFDerivAt.comp (g := normal Ω) (f := fun q : V n × ℝ => z q.1) ((0 : V n), s₀) hny_at hz1
    have hsm := hasFDerivAt_snd.smul hn1
    have hE_d := hz1.sub hsm
    have hE_eq : E = (fun q : V n × ℝ => z q.1) - ((Prod.snd : V n × ℝ → ℝ) • fun q : V n × ℝ => normal Ω (z q.1)) := rfl
    rw [hE_eq, hE_d.fderiv]
    change fderiv ℝ z 0 p.1 - (s₀ • fderiv ℝ (normal Ω) y (fderiv ℝ z 0 p.1) + p.2 • normal Ω (z 0)) = _
    rw [hz_0, hDz0, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
    have hL0_split : L0 (p.1, 0) - p.2 • normal Ω y = L0 p := by
      rw [hL0_apply, hL0_apply]
      have : p.2 • (-normal Ω y) = Qy.symm (p.2 • axis (Fin.last n)) := by
        rw [map_smul, hQy_symm_last]
      rw [sub_eq_add_neg, ← smul_neg, this, ← map_add]
      congr 1; ext k
      rcases Fin.eq_self_or_eq_succAbove (Fin.last n) k with rfl | ⟨j, rfl⟩
      · simp [axis, insertV_apply_self, EuclideanSpace.single]
      · rw [PiLp.add_apply, insertV_apply_succAbove, insertV_apply_succAbove]
        simp [axis, EuclideanSpace.single]
    change L0 (p.1, 0) - (s₀ • fderiv ℝ (normal Ω) y (L0 (p.1, 0)) + p.2 • normal Ω y) =
      L0 p - s₀ • fderiv ℝ (normal Ω) y (L0 (p.1, 0))
    rw [← hL0_split]; abel
  have hDE_inj : Function.Injective (fderiv ℝ E (0, s₀)) := by
    intro p₁ p₂ heq
    have h0 : fderiv ℝ E (0, s₀) (p₁ - p₂) = 0 := by rw [map_sub, heq, sub_self]
    have hnorm0 : ‖L0 (p₁ - p₂)‖ = 0 := by
      have hsub := hDE0 (p₁ - p₂)
      rw [h0] at hsub
      have heq' : L0 (p₁ - p₂) = s₀ • fderiv ℝ (normal Ω) y (L0 ((p₁ - p₂).1, 0)) := eq_of_sub_eq_zero hsub.symm
      have hproj_le : ‖L0 ((p₁ - p₂).1, 0)‖ ≤ ‖L0 (p₁ - p₂)‖ := by
        rw [hL0_apply, hL0_apply, Qy.symm.norm_map, Qy.symm.norm_map]
        have hsq1 := insertLast_norm_sq (p₁ - p₂).1 0
        have hsq2 := insertLast_norm_sq (p₁ - p₂).1 (p₁ - p₂).2
        have hsq_le : ‖insertV (Fin.last n) (p₁ - p₂).1 0‖ ^ 2 ≤ ‖insertV (Fin.last n) (p₁ - p₂).1 (p₁ - p₂).2‖ ^ 2 := by
          rw [hsq1, hsq2]; linarith [sq_nonneg (p₁ - p₂).2]
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_le
      have hle : ‖L0 (p₁ - p₂)‖ ≤ (1 / 4) * ‖L0 (p₁ - p₂)‖ := by
        conv_lhs => rw [heq']
        rw [norm_smul, Real.norm_eq_abs]
        have h1 : ‖fderiv ℝ (normal Ω) y (L0 ((p₁ - p₂).1, 0))‖ ≤ C_N * ‖L0 (p₁ - p₂)‖ :=
          ((fderiv ℝ (normal Ω) y).le_opNorm _).trans (mul_le_mul hCN_y hproj_le (norm_nonneg _) hCN)
        calc |s₀| * ‖fderiv ℝ (normal Ω) y (L0 ((p₁ - p₂).1, 0))‖
            ≤ |s₀| * (C_N * ‖L0 (p₁ - p₂)‖) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
          _ = (|s₀| * C_N) * ‖L0 (p₁ - p₂)‖ := by ring
          _ ≤ (1 / 4) * ‖L0 (p₁ - p₂)‖ := mul_le_mul_of_nonneg_right hs₀_CN (norm_nonneg _)
      linarith [norm_nonneg (L0 (p₁ - p₂))]
    exact sub_eq_zero.mp (L0.injective (by rw [map_zero]; exact norm_eq_zero.mp hnorm0))
  have hcomp_eq : fderiv ℝ G (x, (0, s₀)) ∘L ContinuousLinearMap.inr ℝ (V (n + 1)) (V n × ℝ) = fderiv ℝ E (0, s₀) :=
    fderiv_sub_fst_inr (hE_cd.differentiableAt (by simp))
  rw [hcomp_eq]
  let T : (V n × ℝ) →ₗ[ℝ] (V n × ℝ) := L0.symm.toLinearMap.comp (fderiv ℝ E (0, s₀)).toLinearMap
  have hT_inj : Function.Injective T := L0.symm.injective.comp hDE_inj
  let eT : (V n × ℝ) ≃ₗ[ℝ] (V n × ℝ) := LinearEquiv.ofInjectiveEndo T hT_inj
  let eT_clm : (V n × ℝ) →L[ℝ] (V n × ℝ) := L0.symm.toContinuousLinearMap.comp (fderiv ℝ E (0, s₀))
  let eT_inv : (V n × ℝ) →L[ℝ] (V n × ℝ) := eT.symm.toLinearMap.toContinuousLinearMap
  let eT_cle : (V n × ℝ) ≃L[ℝ] (V n × ℝ) := ContinuousLinearEquiv.ofContinuousLinearMap eT_clm eT_inv
    (ContinuousLinearMap.ext fun p => eT.apply_symm_apply p)
    (ContinuousLinearMap.ext fun p => eT.symm_apply_apply p)
  let eE : (V n × ℝ) ≃L[ℝ] V (n + 1) := eT_cle.trans L0
  refine ⟨eE, ContinuousLinearMap.ext fun p => ?_⟩
  change L0 (L0.symm (fderiv ℝ E (0, s₀) p)) = fderiv ℝ E (0, s₀) p
  exact L0.apply_symm_apply _

/-- **Tubular-Neighborhood `C^∞` Bootstrap (`d = n + 1`)**: from a uniform `C^2` collar with
bounded shape operator `‖fderiv (normal Ω)‖ ≤ C_N`, `sd Ω` is `ContDiffAt ℝ ∞` at EVERY point
of the shrunken collar `{|sd Ω x| ≤ r_c}` (`r_c = min (r₂ / 2) (1 / (4 C_N + 4))`)! -/
private theorem contDiffAt_infty_sd_collar_succ {Ω : Set (V (n + 1))} (hΩ : Domain Ω)
    {r₂ C_N : ℝ} (hr₂ : 0 < r₂) (hCN : 0 ≤ C_N)
    (hc2 : ∀ z : V (n + 1), |sd Ω z| ≤ r₂ → ContDiffAt ℝ 2 (sd Ω) z ∧ ‖fderiv ℝ (normal Ω) z‖ ≤ C_N)
    {x : V (n + 1)} (hx : |sd Ω x| ≤ min (r₂ / 2) (1 / (4 * C_N + 4))) :
    ContDiffAt ℝ ∞ (sd Ω) x := by
  have hx_r2 : |sd Ω x| ≤ r₂ := hx.trans ((min_le_left _ _).trans (by linarith))
  have hx_CN : |sd Ω x| * C_N ≤ 1 / 4 := by
    have h1 : |sd Ω x| ≤ 1 / (4 * C_N + 4) := hx.trans (min_le_right _ _)
    have hpos : (0 : ℝ) < 4 * C_N + 4 := by linarith
    have h2 : |sd Ω x| * (4 * C_N + 4) ≤ 1 := (le_div_iff₀ hpos).mp h1
    nlinarith [abs_nonneg (sd Ω x)]
  have hret_x := retract_mem_frontier_and_unit hΩ ((hc2 x hx_r2).1.differentiableAt (by norm_num))
  let y : V (n + 1) := retract Ω x
  have hy_fr : y ∈ frontier Ω := hret_x.1
  let s₀ : ℝ := sd Ω x
  have hny_eq : normal Ω y = normal Ω x := normal_retract_eq hΩ (fun z hz => (hc2 z hz).1) hx_r2
  have hx_tub : y - s₀ • normal Ω y = x := by
    change retract Ω x - sd Ω x • normal Ω (retract Ω x) = x
    rw [hny_eq, retract]; abel
  have hny_unit : ‖-normal Ω y‖ = 1 := by rw [norm_neg]; exact normal_norm hΩ hy_fr
  let Qy : V (n + 1) ≃ₗᵢ[ℝ] V (n + 1) := unitFrame (-normal Ω y) hny_unit
  have hQy_n : Qy (-normal Ω y) = axis (Fin.last n) := unitFrame_apply_self (-normal Ω y) hny_unit
  have hp_ne : (∞ : ℕ∞ω) ≠ 0 := by simp
  obtain ⟨φy, hφy_0, hφy_cd, hφy_d0, hφy_iff⟩ := tubular_graph_of_frontier_succ hΩ hy_fr Qy hQy_n
  let z : V n → V (n + 1) := fun u => y + Qy.symm (insertLastCLM n (u, φy u))
  have hz_0 : z 0 = y := by
    simp only [z, hφy_0, show insertLastCLM n ((0 : V n), (0 : ℝ)) = 0 from map_zero _, map_zero, add_zero]
  let E : V n × ℝ → V (n + 1) := fun p => z p.1 - p.2 • normal Ω (z p.1)
  have hE_0 : E (0, s₀) = x := by simp only [E, hz_0]; exact hx_tub
  let G : V (n + 1) × (V n × ℝ) → V (n + 1) := fun q => E q.2 - q.1
  have hG_0 : G (x, (0, s₀)) = 0 := by simp [G, hE_0]
  have hCN_y : ‖fderiv ℝ (normal Ω) y‖ ≤ C_N := (hc2 y (by rw [sd_boundary hy_fr, abs_zero]; exact hr₂.le)).2
  obtain ⟨hG_cd, hinv_G⟩ := tubular_map_invertible_succ hΩ hCN hCN_y hx_CN hy_fr Qy hQy_n
    hφy_0 hφy_cd hφy_d0
  let Ψ : V (n + 1) → V n × ℝ := hG_cd.implicitFunction hp_ne hinv_G
  have hΨ_cd : ContDiffAt ℝ ∞ Ψ x := hG_cd.contDiffAt_implicitFunction hp_ne hinv_G
  have hΨ_iff := hG_cd.eventually_apply_eq_iff_implicitFunction hp_ne hinv_G
  let u' : V (n + 1) → V n := fun x' => projV (Fin.last n) (Qy (retract Ω x' - y))
  have hret_cont_x : ContinuousAt (retract Ω) x := by
    have hsd_c : ContinuousAt (sd Ω) x := (hc2 x hx_r2).1.continuousAt
    have hnorm_c : ContinuousAt (normal Ω) x := by
      have heq : normal Ω = fun w => -gradient (sd Ω) w := by ext w; simp [normal]
      rw [heq]
      exact ((InnerProductSpace.toDual ℝ (V (n + 1))).symm.toContinuousLinearEquiv.continuous.continuousAt.comp
        ((hc2 x hx_r2).1.continuousAt_fderiv (by norm_num))).neg
    exact continuousAt_id.add (hsd_c.smul hnorm_c)
  have hu'_cont : ContinuousAt u' x := by
    have hp_c : Continuous (projV (Fin.last n)) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j =>
        PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) ((Fin.last n).succAbove j))
    exact hp_c.continuousAt.comp (Qy.continuous.continuousAt.comp (hret_cont_x.sub continuousAt_const))
  have hs'_cont : ContinuousAt (sd Ω) x := (hc2 x hx_r2).1.continuousAt
  have hev_eq : sd Ω =ᶠ[𝓝 x] fun x' => (Ψ x').2 := by
    have hq_cont : ContinuousAt (fun x' => (u' x', Qy (retract Ω x' - y) (Fin.last n))) x :=
      hu'_cont.prodMk ((PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).continuousAt.comp
        (Qy.continuous.continuousAt.comp (hret_cont_x.sub continuousAt_const)))
    have hu'x : u' x = 0 := by ext j; simp [u', y, projV]
    have hq_0 : (u' x, Qy (retract Ω x - y) (Fin.last n)) = (0, 0) := by
      simp [hu'x, y]
    have hG_cont : ContinuousAt (fun x' => (x', (u' x', sd Ω x'))) x :=
      continuousAt_id.prodMk (hu'_cont.prodMk hs'_cont)
    have hG_at : (x, (u' x, sd Ω x)) = (x, (0, s₀)) := by
      simp [hu'x, s₀]
    have hopen_r2 : ∀ᶠ x' in 𝓝 x, |sd Ω x'| < r₂ :=
      hs'_cont.abs.eventually (gt_mem_nhds (by linarith [hx.trans (min_le_left _ _)]))
    have hφy_iff_at : ∀ᶠ v : V n × ℝ in 𝓝 (u' x, Qy (retract Ω x - y) (Fin.last n)),
        sd Ω (y + Qy.symm (insertLastCLM n v)) = 0 ↔ φy v.1 = v.2 := by rwa [hq_0]
    have hΨ_iff_at : ∀ᶠ q : V (n + 1) × (V n × ℝ) in 𝓝 (x, (u' x, sd Ω x)),
        G q = G (x, (0, s₀)) ↔ Ψ q.1 = q.2 := by rwa [hG_at]
    filter_upwards [hopen_r2, hq_cont.eventually hφy_iff_at, hG_cont.eventually hΨ_iff_at]
      with x' hx' hφ' hΨ'
    have hret_x' := retract_mem_frontier_and_unit hΩ ((hc2 x' hx'.le).1.differentiableAt (by norm_num))
    have hdecomp : insertV (Fin.last n) (u' x') (Qy (retract Ω x' - y) (Fin.last n)) = Qy (retract Ω x' - y) := by
      ext k
      rcases Fin.eq_self_or_eq_succAbove (Fin.last n) k with rfl | ⟨j, rfl⟩
      · simp [insertV_apply_self]
      · rw [insertV_apply_succAbove]; rfl
    have hFy_x' : sd Ω (y + Qy.symm (insertLastCLM n (u' x', Qy (retract Ω x' - y) (Fin.last n)))) = 0 := by
      rw [insertLastCLM_apply, hdecomp, Qy.symm_apply_apply, add_sub_cancel]
      exact sd_boundary hret_x'.1
    have hs_eq_φ : φy (u' x') = Qy (retract Ω x' - y) (Fin.last n) := hφ'.mp hFy_x'
    have hz_eq_ret : z (u' x') = retract Ω x' := by
      dsimp only [z]; rw [insertLastCLM_apply, hs_eq_φ, hdecomp, Qy.symm_apply_apply, add_sub_cancel]
    have hE_eq_x' : E (u' x', sd Ω x') = x' := by
      dsimp only [E]
      rw [hz_eq_ret, normal_retract_eq hΩ (fun z hz => (hc2 z hz).1) hx'.le]
      simp [retract]
    rw [hG_0] at hΨ'
    have hG_x' : G (x', (u' x', sd Ω x')) = 0 := by simp [G, hE_eq_x']
    have hpair_eq : Ψ x' = (u' x', sd Ω x') := hΨ'.mp hG_x'
    rw [hpair_eq]
  exact (contDiff_snd.contDiffAt.comp x hΨ_cd).congr_of_eventuallyEq hev_eq

/-- **Uniform Two-Sided Smooth Collar**: for every `Domain Ω`, there is `r_c > 0` and uniform
`C^k` bounds `C_sd k` on `{|sd Ω x| ≤ r_c}` where `sd Ω` is `C^∞`, `‖normal Ω x‖ = 1`, and
`retract Ω x ∈ frontier Ω`! -/
theorem exists_smooth_collar {Ω : Set (V d)} (hΩ : Domain Ω) :
    ∃ (r_c : ℝ) (C_sd : ℕ → ℝ), 0 < r_c ∧ (∀ k, 0 ≤ C_sd k) ∧
      ∀ x : V d, |sd Ω x| ≤ r_c →
        ContDiffAt ℝ ∞ (sd Ω) x ∧ ‖normal Ω x‖ = 1 ∧ retract Ω x ∈ frontier Ω ∧
        (∀ k, ‖iteratedFDeriv ℝ k (sd Ω) x‖ ≤ C_sd k) := by
  cases d with
  | zero => exfalso; have := hΩ.1; omega
  | succ n =>
    have hfr_comp : IsCompact (frontier Ω) :=
      hΩ.2.2.2.1.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
    -- Step 1: Uniform C^2 collar via ContDiffAt.eventually at order 2 (where (2 : ℕ∞ω) ≠ ∞!)
    have hcov2 : ∀ y ∈ frontier Ω, ∃ r > 0, ∀ z ∈ ball y r, ContDiffAt ℝ 2 (sd Ω) z := fun y hy => by
      have hev : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ 2 (sd Ω) z :=
        ((hΩ.2.2.2.2 y hy).of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).eventually (by simp)
      exact Metric.mem_nhds_iff.mp hev
    choose r_y hr_pos hr_cd using fun y : frontier Ω => hcov2 y.1 y.2
    obtain ⟨I, hI⟩ := hfr_comp.elim_finite_subcover (fun y : frontier Ω => ball y.1 (r_y y / 2))
      (fun _ => isOpen_ball) (fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self (half_pos (hr_pos ⟨y, hy⟩))⟩)
    let r₂ : ℝ := if hI_ne : I.Nonempty then (I.inf' hI_ne fun y => r_y y / 2) / 2 else 1
    have hr₂_pos : 0 < r₂ := by
      dsimp only [r₂]
      split_ifs with hne
      · exact half_pos ((Finset.lt_inf'_iff hne).mpr fun y _ => half_pos (hr_pos y))
      · exact one_pos
    have hsd_c2 : ∀ x : V (n + 1), |sd Ω x| ≤ r₂ → ContDiffAt ℝ 2 (sd Ω) x := by
      intro x hx
      obtain ⟨y, hy, hxy⟩ := Analytic.exists_frontier_dist_le_abs_sd hΩ x
      obtain ⟨y₀, hy₀I, hyy₀⟩ := mem_iUnion₂.mp (hI hy)
      have hne : I.Nonempty := ⟨y₀, hy₀I⟩
      have hr₂_le : r₂ ≤ (r_y y₀ / 2) / 2 := by
        simp only [r₂, hne, ↓reduceDIte]
        have hinf := Finset.inf'_le (f := fun y => r_y y / 2) hy₀I
        linarith
      have hx_ball : x ∈ ball y₀.1 (r_y y₀) := by
        rw [mem_ball] at hyy₀ ⊢
        have hd1 : dist x y ≤ r₂ := by rw [dist_eq_norm]; exact hxy.trans hx
        linarith [dist_triangle x y y₀.1]
      exact hr_cd y₀ x hx_ball
    -- Uniform bound C_N on ‖fderiv (normal Ω)‖ on the compact C^2 collar K₂ = {|sd Ω x| ≤ r₂}
    let K₂ : Set (V (n + 1)) := {x : V (n + 1) | |sd Ω x| ≤ r₂}
    have hK₂_comp : IsCompact K₂ := by
      obtain ⟨R, hR⟩ := hΩ.2.2.2.1.subset_closedBall (0 : V (n + 1))
      have hK_cl : IsClosed K₂ := isClosed_le (Collar.sd_cont Ω).abs continuous_const
      refine (isCompact_closedBall (0 : V (n + 1)) (r₂ + R)).of_isClosed_subset hK_cl fun x hx => ?_
      obtain ⟨y, hy, hxy⟩ := Analytic.exists_frontier_dist_le_abs_sd hΩ x
      have hy' : y ∈ closedBall (0 : V (n + 1)) R :=
        closure_minimal hR isClosed_closedBall (frontier_subset_closure hy)
      rw [mem_closedBall] at hy' ⊢
      refine (dist_triangle x y 0).trans (add_le_add ?_ hy')
      rw [dist_eq_norm]; exact hxy.trans hx
    have hnorm_cd1 : ∀ x ∈ K₂, ContDiffAt ℝ 1 (normal Ω) x := fun x hx => by
      have heq : normal Ω = fun z => -gradient (sd Ω) z := by ext z; simp [normal]
      rw [heq]
      exact ((InnerProductSpace.toDual ℝ (V (n + 1))).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp x
        ((hsd_c2 x hx).fderiv_right (m := (1 : ℕ∞ω)) (by norm_num))).neg
    have hdn_cont : ContinuousOn (fun x => ‖fderiv ℝ (normal Ω) x‖) K₂ := fun x hx =>
      ((hnorm_cd1 x hx).continuousAt_fderiv one_ne_zero).norm.continuousWithinAt
    obtain ⟨CN_raw, hCN_raw⟩ := hK₂_comp.exists_bound_of_continuousOn hdn_cont
    let C_N : ℝ := max CN_raw 0
    have hCN_nn : 0 ≤ C_N := le_max_right _ _
    have hc2_all : ∀ z : V (n + 1), |sd Ω z| ≤ r₂ → ContDiffAt ℝ 2 (sd Ω) z ∧ ‖fderiv ℝ (normal Ω) z‖ ≤ C_N :=
      fun z hz => ⟨hsd_c2 z hz, by
        have h := hCN_raw z hz; rw [Real.norm_of_nonneg (norm_nonneg _)] at h; exact h.trans (le_max_left _ _)⟩
    -- Step 2: Bootstrap to ContDiffAt ℝ ∞ on r_c = min (r₂ / 2) (1 / (4 C_N + 4))!
    let r_c : ℝ := min (r₂ / 2) (1 / (4 * C_N + 4))
    have hr_c_pos : 0 < r_c := lt_min (half_pos hr₂_pos) (by positivity)
    have hsd_cd : ∀ x : V (n + 1), |sd Ω x| ≤ r_c → ContDiffAt ℝ ∞ (sd Ω) x := fun x hx =>
      contDiffAt_infty_sd_collar_succ hΩ hr₂_pos hCN_nn hc2_all hx
    -- Compactness of K = {|sd Ω x| ≤ r_c} gives uniform C^k bounds on iteratedFDeriv
    let K : Set (V (n + 1)) := {x : V (n + 1) | |sd Ω x| ≤ r_c}
    have hK_comp : IsCompact K := by
      have hsub : K ⊆ K₂ := fun x hx => by
        have h1 : |sd Ω x| ≤ r_c := hx
        have h2 : r_c ≤ r₂ / 2 := min_le_left _ _
        change |sd Ω x| ≤ r₂; linarith
      exact hK₂_comp.of_isClosed_subset (isClosed_le (Collar.sd_cont Ω).abs continuous_const) hsub
    have hcont_k : ∀ k : ℕ, ContinuousOn (fun x => ‖iteratedFDeriv ℝ k (sd Ω) x‖) K := fun k x hx =>
      (((hsd_cd x hx).iteratedFDeriv_right (m := 0) (i := k) (by simp)).continuousAt.norm).continuousWithinAt
    choose B hB using fun k => hK_comp.exists_bound_of_continuousOn (hcont_k k)
    refine ⟨r_c, fun k => max (B k) 0, hr_c_pos, fun k => le_max_right _ _, fun x hx => ?_⟩
    have hcd := hsd_cd x hx
    have hret := retract_mem_frontier_and_unit hΩ (hcd.differentiableAt (by simp))
    refine ⟨hcd, hret.2, hret.1, fun k => ?_⟩
    have h1 := hB k x hx
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left _ _)

/-! ## Section 3: Uniform `C^∞` local boundary graph atlas -/

/-- Local `C^∞` boundary graph chart centered at `y ∈ frontier Ω` with inward normal along `axis (Fin.last n)`. -/
structure BoundaryChart (Ω : Set (V (n + 1))) (y : V (n + 1)) where
  Q : V (n + 1) ≃ₗᵢ[ℝ] V (n + 1)
  hQ_normal : Q (-normal Ω y) = axis (Fin.last n)
  φ : V n → ℝ
  hφ_smooth : ContDiff ℝ ∞ φ
  hφ_zero : φ 0 = 0
  hφ_deriv : fderiv ℝ φ 0 = 0
  r : ℝ
  hr_pos : 0 < r
  hmem_Ω : ∀ u ∈ ball (0 : V n) r, ∀ s ∈ Ioo (-r) r,
    y + Q.symm (insertV (Fin.last n) u s) ∈ Ω ↔ φ u < s
  hmem_fr : ∀ u ∈ ball (0 : V n) r, ∀ s ∈ Ioo (-r) r,
    y + Q.symm (insertV (Fin.last n) u s) ∈ frontier Ω ↔ s = φ u
  hnormal : ∀ u ∈ ball (0 : V n) r,
    Q (-normal Ω (y + Q.symm (insertV (Fin.last n) u (φ u)))) =
      (Real.sqrt (1 + ‖gradient φ u‖ ^ 2))⁻¹ • insertV (Fin.last n) (-gradient φ u) 1

/-- Factored helper: exact inward-normal formula on any local smooth boundary graph! -/
private theorem boundaryChart_normal_of_graph {Ω : Set (V (n + 1))} (hΩ : Domain Ω)
    {y : V (n + 1)} {Qy : V (n + 1) ≃ₗᵢ[ℝ] V (n + 1)} {φy : V n → ℝ} {r_loc : ℝ}
    (hφ_cd : ContDiff ℝ ∞ φy)
    (hfr : ∀ u ∈ ball (0 : V n) r_loc, y + Qy.symm (insertV (Fin.last n) u (φy u)) ∈ frontier Ω)
    (hpos : ∀ u ∈ ball (0 : V n) r_loc,
      0 < fderiv ℝ (sd Ω) (y + Qy.symm (insertV (Fin.last n) u (φy u))) (Qy.symm (axis (Fin.last n))))
    {u : V n} (hu : u ∈ ball (0 : V n) r_loc) :
    Qy (-normal Ω (y + Qy.symm (insertV (Fin.last n) u (φy u)))) =
      (Real.sqrt (1 + ‖gradient φy u‖ ^ 2))⁻¹ • insertV (Fin.last n) (-gradient φy u) 1 := by
  let z : V n → V (n + 1) := fun v => y + Qy.symm (insertLastCLM n (v, φy v))
  have hz_fr : z u ∈ frontier Ω := hfr u hu
  have hsd_z_cd : ContDiffAt ℝ ∞ (sd Ω) (z u) := hΩ.2.2.2.2 (z u) hz_fr
  have hz_eq_0 : ∀ᶠ v in 𝓝 u, sd Ω (z v) = 0 := by
    filter_upwards [isOpen_ball.mem_nhds hu] with v hv
    exact sd_boundary (hfr v hv)
  have hz_diff : HasFDerivAt z
      (Qy.symm.toContinuousLinearMap.comp
        ((insertLastCLM n).comp ((ContinuousLinearMap.id ℝ (V n)).prod (fderiv ℝ φy u)))) u := by
    have hφ_d : HasFDerivAt φy (fderiv ℝ φy u) u := (hφ_cd.differentiable (by simp) u).hasFDerivAt
    have hpair : HasFDerivAt (fun v => (v, φy v))
        ((ContinuousLinearMap.id ℝ (V n)).prod (fderiv ℝ φy u)) u := (hasFDerivAt_id u).prodMk hφ_d
    exact (Qy.symm.toContinuousLinearMap.hasFDerivAt.comp u
      ((insertLastCLM n).hasFDerivAt.comp u hpair)).const_add y
  have hcomp_d : HasFDerivAt (fun v => sd Ω (z v))
      ((fderiv ℝ (sd Ω) (z u)).comp
        (Qy.symm.toContinuousLinearMap.comp
          ((insertLastCLM n).comp ((ContinuousLinearMap.id ℝ (V n)).prod (fderiv ℝ φy u))))) u :=
    (hsd_z_cd.differentiableAt (by simp)).hasFDerivAt.comp u hz_diff
  have hfderiv_zero : fderiv ℝ (fun v => sd Ω (z v)) u = 0 := by
    rw [Filter.EventuallyEq.fderiv_eq hz_eq_0]; simp
  have hchain_zero : ∀ w : V n,
      fderiv ℝ (sd Ω) (z u) (Qy.symm (insertV (Fin.last n) w (fderiv ℝ φy u w))) = 0 := fun w => by
    have h1 := congrArg (fun L => L w) (hcomp_d.fderiv.symm.trans hfderiv_zero)
    simpa [ContinuousLinearMap.comp_apply, insertLastCLM] using h1
  let ν : V (n + 1) := Qy (-normal Ω (z u))
  have hν_norm : ‖ν‖ = 1 := by
    dsimp only [ν]; rw [Qy.norm_map, norm_neg]; exact normal_norm hΩ hz_fr
  have hν_orth : ∀ w : V n,
      inner ℝ (projV (Fin.last n) ν) w + ν (Fin.last n) * inner ℝ (gradient φy u) w = 0 := fun w => by
    have h1 := hchain_zero w
    have hsd_inner : fderiv ℝ (sd Ω) (z u) (Qy.symm (insertV (Fin.last n) w (fderiv ℝ φy u w))) =
        inner ℝ (-normal Ω (z u)) (Qy.symm (insertV (Fin.last n) w (fderiv ℝ φy u w))) := by
      rw [inner_neg_left]; linarith [Variation.normal_eval Ω (z u) (Qy.symm (insertV (Fin.last n) w (fderiv ℝ φy u w)))]
    rw [hsd_inner] at h1
    have hiso : inner ℝ (-normal Ω (z u)) (Qy.symm (insertV (Fin.last n) w (fderiv ℝ φy u w))) =
        inner ℝ ν (insertV (Fin.last n) w (fderiv ℝ φy u w)) := by
      dsimp only [ν]
      have := Qy.inner_map_map (-normal Ω (z u)) (Qy.symm (insertV (Fin.last n) w (fderiv ℝ φy u w)))
      rw [Qy.apply_symm_apply] at this; exact this.symm
    rw [hiso] at h1
    have hν_eq : ν = insertV (Fin.last n) (projV (Fin.last n) ν) (ν (Fin.last n)) := by
      ext k
      rcases Fin.eq_self_or_eq_succAbove (Fin.last n) k with rfl | ⟨j, rfl⟩
      · simp [insertV_apply_self]
      · rw [insertV_apply_succAbove]; rfl
    have hgrad : fderiv ℝ φy u w = inner ℝ (gradient φy u) w := by rw [inner_gradient_left]
    rw [hν_eq, insertLast_inner, hgrad] at h1
    exact h1
  have hν_tan : projV (Fin.last n) ν = -(ν (Fin.last n)) • gradient φy u := by
    have h0 : projV (Fin.last n) ν + ν (Fin.last n) • gradient φy u = 0 := by
      refine ext_inner_right ℝ fun w => ?_
      rw [inner_add_left, inner_smul_left, conj_trivial, inner_zero_left]
      exact hν_orth w
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h0
  have hν_last_pos : 0 < ν (Fin.last n) := by
    have h1 : ν (Fin.last n) = inner ℝ ν (axis (Fin.last n)) := by
      rw [axis, EuclideanSpace.inner_single_right]; simp
    rw [h1]
    have hiso : inner ℝ ν (axis (Fin.last n)) =
        inner ℝ (-normal Ω (z u)) (Qy.symm (axis (Fin.last n))) := by
      dsimp only [ν]
      have := Qy.inner_map_map (-normal Ω (z u)) (Qy.symm (axis (Fin.last n)))
      rw [Qy.apply_symm_apply] at this; exact this
    rw [hiso, inner_neg_left]
    have hev := Variation.normal_eval Ω (z u) (Qy.symm (axis (Fin.last n)))
    have hp : 0 < fderiv ℝ (sd Ω) (z u) (Qy.symm (axis (Fin.last n))) := hpos u hu
    linarith
  have hν_sq : ν (Fin.last n) ^ 2 * (1 + ‖gradient φy u‖ ^ 2) = 1 := by
    have hν_eq : ν = insertV (Fin.last n) (projV (Fin.last n) ν) (ν (Fin.last n)) := by
      ext k
      rcases Fin.eq_self_or_eq_succAbove (Fin.last n) k with rfl | ⟨j, rfl⟩
      · simp [insertV_apply_self]
      · rw [insertV_apply_succAbove]; rfl
    have hnsq : ‖ν‖ ^ 2 = ‖projV (Fin.last n) ν‖ ^ 2 + ν (Fin.last n) ^ 2 := by
      conv_lhs => rw [hν_eq]
      exact insertLast_norm_sq _ _
    rw [hν_norm, one_pow, hν_tan, norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs] at hnsq
    linarith
  have hν_last_val : ν (Fin.last n) = (Real.sqrt (1 + ‖gradient φy u‖ ^ 2))⁻¹ := by
    have hpos_s : 0 < Real.sqrt (1 + ‖gradient φy u‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hmul : (ν (Fin.last n) * Real.sqrt (1 + ‖gradient φy u‖ ^ 2)) ^ 2 = 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), one_pow]; exact hν_sq
    have hprod1 : ν (Fin.last n) * Real.sqrt (1 + ‖gradient φy u‖ ^ 2) = 1 :=
      (sq_eq_sq₀ (mul_nonneg hν_last_pos.le hpos_s.le) zero_le_one).mp hmul
    exact eq_inv_of_mul_eq_one_left hprod1
  change ν = (Real.sqrt (1 + ‖gradient φy u‖ ^ 2))⁻¹ • insertV (Fin.last n) (-gradient φy u) 1
  ext k
  rcases Fin.eq_self_or_eq_succAbove (Fin.last n) k with rfl | ⟨j, rfl⟩
  · simp [insertV_apply_self, hν_last_val]
  · have htan_j : projV (Fin.last n) ν j = ν ((Fin.last n).succAbove j) := rfl
    rw [← htan_j, hν_tan, PiLp.smul_apply, smul_eq_mul, PiLp.smul_apply, smul_eq_mul,
      insertV_apply_succAbove, PiLp.neg_apply, hν_last_val]
    ring

/-- Factored helper: uniform `C^m` bounds on slices `u ↦ φ_joint (y, u)` from smoothness on
`ball y₀ (2 * r_loc) ×ˢ univ` and vanishing outside `‖u‖ > (3 / 2) * r_loc`. -/
private theorem slice_iteratedFDeriv_bound {y₀ : V (n + 1)} {r_loc : ℝ} (hr_loc : 0 < r_loc)
    {φ_joint : V (n + 1) × V n → ℝ}
    (hφ_zero_out : ∀ y : V (n + 1), ∀ u : V n, (3 / 2) * r_loc < ‖u‖ → φ_joint (y, u) = 0)
    (hφ_joint_cd : ∀ y ∈ ball y₀ (2 * r_loc), ∀ u : V n, ContDiffAt ℝ ∞ φ_joint (y, u)) :
    ∃ B_loc : ℕ → ℝ, (∀ m, 0 ≤ B_loc m) ∧
      ∀ y ∈ closedBall y₀ r_loc, ∀ m : ℕ, ∀ u : V n,
        ‖iteratedFDeriv ℝ m (fun v => φ_joint (y, v)) u‖ ≤ B_loc m := by
  classical
  let b_y : ContDiffBump y₀ := ⟨r_loc, (3 / 2) * r_loc, hr_loc, by linarith⟩
  let φ_glob : V (n + 1) × V n → ℝ := fun p =>
    if p.1 ∈ ball y₀ (2 * r_loc) then b_y p.1 * φ_joint p else 0
  have hφ_glob_cd : ContDiff ℝ ∞ φ_glob := by
    refine contDiff_iff_contDiffAt.mpr fun p => ?_
    by_cases hp : p.1 ∈ ball y₀ (2 * r_loc)
    · have hopen : IsOpen (ball y₀ (2 * r_loc) ×ˢ (univ : Set (V n))) := isOpen_ball.prod isOpen_univ
      have hev : φ_glob =ᶠ[𝓝 p] fun q => b_y q.1 * φ_joint q :=
        Filter.Eventually.mono (hopen.mem_nhds ⟨hp, mem_univ _⟩) fun q hq => by
          simp only [φ_glob, hq.1, ↓reduceIte]
      exact ((b_y.contDiff.comp contDiff_fst).contDiffAt.mul (hφ_joint_cd p.1 hp p.2)).congr_of_eventuallyEq hev
    · have hp_gt : (3 / 2) * r_loc < dist p.1 y₀ := by rw [mem_ball, not_lt] at hp; linarith
      have hopen : IsOpen ({z : V (n + 1) | (3 / 2) * r_loc < dist z y₀} ×ˢ (univ : Set (V n))) :=
        (isOpen_lt continuous_const (continuous_id.dist continuous_const)).prod isOpen_univ
      have hev : φ_glob =ᶠ[𝓝 p] fun _ => 0 :=
        Filter.Eventually.mono (hopen.mem_nhds ⟨hp_gt, mem_univ _⟩) fun q hq => by
          dsimp only [φ_glob]
          split_ifs
          · have hb0 : b_y q.1 = 0 := b_y.zero_of_le_dist hq.1.le
            rw [hb0, zero_mul]
          · rfl
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hslice_eq : ∀ y ∈ closedBall y₀ r_loc, (fun v : V n => φ_joint (y, v)) = fun v => φ_glob (y, v) := by
    intro y hy; funext v
    have hy2 : y ∈ ball y₀ (2 * r_loc) := by rw [mem_closedBall] at hy; rw [mem_ball]; linarith
    have hb1 : b_y y = 1 := b_y.one_of_mem_closedBall hy
    simp only [φ_glob, hy2, ↓reduceIte, hb1, one_mul]
  have hderiv_slice : ∀ m : ℕ, ∀ y ∈ closedBall y₀ r_loc, ∀ u : V n,
      iteratedFDeriv ℝ m (fun v => φ_joint (y, v)) u =
        (iteratedFDeriv ℝ m φ_glob (y, u)).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inr ℝ (V (n + 1)) (V n)) := by
    intro m y hy u
    rw [hslice_eq y hy]
    let φ_shift : V (n + 1) × V n → ℝ := fun p => φ_glob ((y, (0 : V n)) + p)
    have hcomp_eq : (fun v : V n => φ_glob (y, v)) = φ_shift ∘ ContinuousLinearMap.inr ℝ (V (n + 1)) (V n) := by
      funext v; simp [φ_shift]
    rw [hcomp_eq]
    have hcd_shift : ContDiff ℝ m φ_shift :=
      (hφ_glob_cd.of_le (by simp)).comp (contDiff_const.add contDiff_id)
    rw [ContinuousLinearMap.iteratedFDeriv_comp_right (ContinuousLinearMap.inr ℝ (V (n + 1)) (V n))
      hcd_shift u (by simp)]
    have h0 : (y, (0 : V n)) + ContinuousLinearMap.inr ℝ (V (n + 1)) (V n) u = (y, u) := by simp
    have h2 : iteratedFDeriv ℝ m φ_shift (ContinuousLinearMap.inr ℝ (V (n + 1)) (V n) u) =
        iteratedFDeriv ℝ m φ_glob (y, u) := by
      rw [← h0]; exact iteratedFDeriv_comp_add_left m (y, (0 : V n)) _
    rw [h2]
  let K_loc : Set (V (n + 1) × V n) := closedBall y₀ r_loc ×ˢ closedBall (0 : V n) (2 * r_loc)
  have hK_comp : IsCompact K_loc := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hK_cont : ∀ m : ℕ, ContinuousOn (fun p => ‖iteratedFDeriv ℝ m φ_glob p‖) K_loc :=
    fun m => (hφ_glob_cd.continuous_iteratedFDeriv (hm := by simp)).norm.continuousOn
  choose B_raw hB_raw using fun m => hK_comp.exists_bound_of_continuousOn (hK_cont m)
  refine ⟨fun m => max (B_raw m) 0, fun m => le_max_right _ _, fun y hy m u => ?_⟩
  by_cases hu : u ∈ closedBall (0 : V n) (2 * r_loc)
  · rw [hderiv_slice m y hy u]
    refine (ContinuousMultilinearMap.opNorm_le_bound
      (norm_nonneg (iteratedFDeriv ℝ m φ_glob (y, u))) fun v => ?_).trans ?_
    · change ‖iteratedFDeriv ℝ m φ_glob (y, u) (fun i => ((0 : V (n + 1)), v i))‖ ≤
          ‖iteratedFDeriv ℝ m φ_glob (y, u)‖ * ∏ i, ‖v i‖
      refine ((iteratedFDeriv ℝ m φ_glob (y, u)).le_opNorm _).trans_eq ?_
      congr 1; refine Finset.prod_congr rfl fun i _ => ?_
      simp [Prod.norm_def]
    · have h1 := hB_raw m (y, u) ⟨hy, hu⟩
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans (le_max_left _ _)
  · have hu_gt : (3 / 2) * r_loc < ‖u‖ := by rw [mem_closedBall, dist_zero_right, not_le] at hu; linarith
    have hopen : IsOpen {v : V n | (3 / 2) * r_loc < ‖v‖} := isOpen_lt continuous_const continuous_norm
    have hev : (fun v => φ_joint (y, v)) =ᶠ[𝓝 u] fun _ => 0 :=
      Filter.Eventually.mono (hopen.mem_nhds hu_gt) fun v hv => hφ_zero_out y v hv
    have hzero_it : ∀ (k : ℕ) (w : V n), (fun v => φ_joint (y, v)) =ᶠ[𝓝 w] (fun _ => 0) →
        iteratedFDeriv ℝ k (fun v => φ_joint (y, v)) w = 0 := by
      intro k
      induction k with
      | zero =>
        intro w hw; ext f; simp [iteratedFDeriv_zero_apply, hw.eq_of_nhds]
      | succ k ihk =>
        intro w hw
        have hevk : iteratedFDeriv ℝ k (fun v => φ_joint (y, v)) =ᶠ[𝓝 w] fun _ => 0 :=
          hw.eventuallyEq_nhds.mono fun z hz => ihk z hz
        ext v
        rw [iteratedFDeriv_succ_apply_left, hevk.fderiv_eq]
        simp
    rw [hzero_it m u hev, norm_zero]
    exact le_max_right _ _

/-- Factored helper: assemble a `BoundaryChart Ω y` from local implicit-function box data! -/
private theorem boundaryChart_of_local_box {Ω : Set (V (n + 1))} (hΩ : Domain Ω)
    {y : V (n + 1)} (hy_fr : y ∈ frontier Ω)
    (Qy : V (n + 1) ≃ₗᵢ[ℝ] V (n + 1)) (hQy_n : Qy (-normal Ω y) = axis (Fin.last n))
    (φy : V n → ℝ) (hφ_cd : ContDiff ℝ ∞ φy)
    {r_loc δ : ℝ} (hr_loc : 0 < r_loc) (hr_le : r_loc ≤ δ / 4)
    (hφy_small : ∀ u ∈ ball (0 : V n) r_loc, |φy u| < δ / 2)
    (hF_box : ∀ u ∈ ball (0 : V n) r_loc, ∀ s ∈ Ioo (-(δ / 2)) (δ / 2),
      ContDiffAt ℝ ∞ (fun t : ℝ => sd Ω (y + Qy.symm (insertLastCLM n (u, t)))) s ∧
      (1 / 2 : ℝ) < deriv (fun t : ℝ => sd Ω (y + Qy.symm (insertLastCLM n (u, t)))) s ∧
      (sd Ω (y + Qy.symm (insertLastCLM n (u, s))) = 0 ↔ φy u = s)) :
    ∃ ch : BoundaryChart Ω y, ch.r = r_loc ∧ ch.φ = φy := by
  have ho : IsOpen Ω := hΩ.2.2.1
  have hc : Ωᶜ.Nonempty := Collar.exterior_nonempty hΩ
  have hδ_pos : 0 < δ := by linarith
  have hF_strictMono : ∀ u ∈ ball (0 : V n) r_loc,
      StrictMonoOn (fun s => sd Ω (y + Qy.symm (insertLastCLM n (u, s)))) (Ioo (-(δ / 2)) (δ / 2)) := fun u hu => by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) ?_ ?_
    · exact fun s hs => (hF_box u hu s hs).1.continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ioo] at hs
      linarith [(hF_box u hu s hs).2.1]
  have hF_at_φ : ∀ u ∈ ball (0 : V n) r_loc, sd Ω (y + Qy.symm (insertLastCLM n (u, φy u))) = 0 := fun u hu =>
    (hF_box u hu (φy u) (abs_lt.mp (hφy_small u hu))).2.2.mpr rfl
  have hφy_zero : φy 0 = 0 := by
    have h0_mem : (0 : ℝ) ∈ Ioo (-(δ / 2)) (δ / 2) := ⟨by linarith, by linarith⟩
    have hF0 : sd Ω (y + Qy.symm (insertLastCLM n ((0 : V n), (0 : ℝ)))) = 0 := by
      have h0 : insertLastCLM n ((0 : V n), (0 : ℝ)) = 0 := map_zero _
      rw [h0, map_zero, add_zero]; exact sd_boundary hy_fr
    exact (hF_box 0 (mem_ball_self hr_loc) 0 h0_mem).2.2.mp hF0
  have hmem_Ω_y : ∀ u ∈ ball (0 : V n) r_loc, ∀ s ∈ Ioo (-r_loc) r_loc,
      y + Qy.symm (insertV (Fin.last n) u s) ∈ Ω ↔ φy u < s := fun u hu s hs => by
    have hs_mem : s ∈ Ioo (-(δ / 2)) (δ / 2) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hφ_mem : φy u ∈ Ioo (-(δ / 2)) (δ / 2) := abs_lt.mp (hφy_small u hu)
    rw [← sd_positive ho hc]
    change 0 < sd Ω (y + Qy.symm (insertLastCLM n (u, s))) ↔ φy u < s
    rw [← hF_at_φ u hu]
    exact (hF_strictMono u hu).lt_iff_lt hφ_mem hs_mem
  have hmem_fr_y : ∀ u ∈ ball (0 : V n) r_loc, ∀ s ∈ Ioo (-r_loc) r_loc,
      y + Qy.symm (insertV (Fin.last n) u s) ∈ frontier Ω ↔ s = φy u := fun u hu s hs => by
    have hs_mem : s ∈ Ioo (-(δ / 2)) (δ / 2) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [← sd_eq_zero_iff_frontier hΩ]
    change sd Ω (y + Qy.symm (insertLastCLM n (u, s))) = 0 ↔ s = φy u
    rw [(hF_box u hu s hs_mem).2.2, eq_comm]
  have hfr_u : ∀ u ∈ ball (0 : V n) r_loc, y + Qy.symm (insertV (Fin.last n) u (φy u)) ∈ frontier Ω := fun u hu => by
    rw [← sd_eq_zero_iff_frontier hΩ]; exact hF_at_φ u hu
  have hpos_u : ∀ u ∈ ball (0 : V n) r_loc,
      0 < fderiv ℝ (sd Ω) (y + Qy.symm (insertV (Fin.last n) u (φy u))) (Qy.symm (axis (Fin.last n))) := fun u hu => by
    have hφ_mem : φy u ∈ Ioo (-(δ / 2)) (δ / 2) := abs_lt.mp (hφy_small u hu)
    have hds_gt := (hF_box u hu (φy u) hφ_mem).2.1
    have hline_s : HasDerivAt (fun s : ℝ => y + Qy.symm (insertLastCLM n (u, s)))
        (Qy.symm (axis (Fin.last n))) (φy u) := by
      have heq : (fun s : ℝ => y + Qy.symm (insertLastCLM n (u, s))) =
          fun s => (y + Qy.symm (insertV (Fin.last n) u 0)) + s • Qy.symm (axis (Fin.last n)) := by
        funext s; rw [insertLastCLM_apply]
        have hv : insertV (Fin.last n) u s = insertV (Fin.last n) u 0 + s • axis (Fin.last n) := by
          ext k
          rcases Fin.eq_self_or_eq_succAbove (Fin.last n) k with rfl | ⟨j, rfl⟩
          · simp [axis, insertV_apply_self, EuclideanSpace.single]
          · rw [PiLp.add_apply, insertV_apply_succAbove, insertV_apply_succAbove]
            simp [axis, EuclideanSpace.single]
        rw [hv, map_add, map_smul, add_assoc]
      rw [heq]
      simpa using ((hasDerivAt_id (φy u)).smul_const (Qy.symm (axis (Fin.last n)))).const_add
        (y + Qy.symm (insertV (Fin.last n) u 0))
    have hsd_d : HasFDerivAt (sd Ω) (fderiv ℝ (sd Ω) (y + Qy.symm (insertV (Fin.last n) u (φy u))))
        (y + Qy.symm (insertLastCLM n (u, φy u))) :=
      ((hΩ.2.2.2.2 _ (hfr_u u hu)).differentiableAt (by simp)).hasFDerivAt
    have hd1 : HasDerivAt (fun s : ℝ => sd Ω (y + Qy.symm (insertLastCLM n (u, s))))
        (fderiv ℝ (sd Ω) (y + Qy.symm (insertV (Fin.last n) u (φy u))) (Qy.symm (axis (Fin.last n)))) (φy u) :=
      HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => y + Qy.symm (insertLastCLM n (u, s))) (φy u) hsd_d hline_s
    rw [← hd1.deriv]; linarith
  have hnormal_y : ∀ u ∈ ball (0 : V n) r_loc,
      Qy (-normal Ω (y + Qy.symm (insertV (Fin.last n) u (φy u)))) =
        (Real.sqrt (1 + ‖gradient φy u‖ ^ 2))⁻¹ • insertV (Fin.last n) (-gradient φy u) 1 := fun u hu =>
    boundaryChart_normal_of_graph hΩ hφ_cd hfr_u hpos_u hu
  have hφy_deriv : fderiv ℝ φy 0 = 0 := by
    have h0 := hnormal_y 0 (mem_ball_self hr_loc)
    rw [hφy_zero] at h0
    have hz0 : y + Qy.symm (insertV (Fin.last n) (0 : V n) 0) = y := by
      have hins : insertV (Fin.last n) (0 : V n) (0 : ℝ) = 0 := map_zero (insertLastCLM n)
      rw [hins, map_zero, add_zero]
    rw [hz0, hQy_n] at h0
    have hgrad0 : gradient φy 0 = 0 := by
      ext j
      have hj := congrArg (fun v : V (n + 1) => v ((Fin.last n).succAbove j)) h0
      have hne : (Fin.last n).succAbove j ≠ Fin.last n := Fin.succAbove_ne (Fin.last n) j
      rw [PiLp.smul_apply, smul_eq_mul, insertV_apply_succAbove, PiLp.neg_apply] at hj
      simp only [axis, EuclideanSpace.single, PiLp.single_apply, hne, ↓reduceIte] at hj
      have hc_ne : (Real.sqrt (1 + ‖gradient φy 0‖ ^ 2))⁻¹ ≠ 0 :=
        inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
      have hneg0 : -(gradient φy 0 j) = 0 := (mul_eq_zero.mp hj.symm).resolve_left hc_ne
      change (gradient φy 0) j = 0; linarith
    ext w
    rw [← inner_gradient_left, hgrad0, inner_zero_left]
    rfl
  exact ⟨⟨Qy, hQy_n, φy, hφ_cd, hφy_zero, hφy_deriv, r_loc, hr_loc,
    hmem_Ω_y, hmem_fr_y, hnormal_y⟩, rfl, rfl⟩

/-- Factored helper: pointwise `ContDiffAt ℝ ∞` of an implicit graph `Φ` at any point where `F`
is `C^∞`, `∂_s F ≠ 0`, and `F (q, s) = 0 ↔ Φ q = s` holds on an open box! -/
private theorem contDiffAt_of_implicit_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : E × ℝ → ℝ} {Φ : E → ℝ} {q₀ : E} {U₁ : Set E} {U₂ : Set ℝ}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hq₀ : q₀ ∈ U₁) (hΦ₀ : Φ q₀ ∈ U₂)
    (hF_cd : ContDiffAt ℝ ∞ F (q₀, Φ q₀))
    (hds_ne : fderiv ℝ F (q₀, Φ q₀) ((0 : E), (1 : ℝ)) ≠ 0)
    (hiff : ∀ q ∈ U₁, ∀ s ∈ U₂, F (q, s) = 0 ↔ Φ q = s) :
    ContDiffAt ℝ ∞ Φ q₀ := by
  have hp_ne : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hF_eq0 : F (q₀, Φ q₀) = 0 := (hiff q₀ hq₀ (Φ q₀) hΦ₀).mpr rfl
  have hinv_pt : (fderiv ℝ F (q₀, Φ q₀) ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible := by
    let c := fderiv ℝ F (q₀, Φ q₀) ((0 : E), (1 : ℝ))
    refine ⟨ContinuousLinearEquiv.ofContinuousLinearMap
      (c • ContinuousLinearMap.id ℝ ℝ) (c⁻¹ • ContinuousLinearMap.id ℝ ℝ)
      (ContinuousLinearMap.ext fun r => by change c * (c⁻¹ * r) = r; rw [mul_inv_cancel_left₀ hds_ne])
      (ContinuousLinearMap.ext fun r => by change c⁻¹ * (c * r) = r; rw [inv_mul_cancel_left₀ hds_ne]),
      ContinuousLinearMap.ext fun r => ?_⟩
    change c * r = fderiv ℝ F (q₀, Φ q₀) (0, r)
    rw [show ((0 : E), r) = r • ((0 : E), (1 : ℝ)) by simp, map_smul, smul_eq_mul, mul_comm]
  let Φ_loc : E → ℝ := hF_cd.implicitFunction hp_ne hinv_pt
  have hΦ_loc_cd : ContDiffAt ℝ ∞ Φ_loc q₀ := hF_cd.contDiffAt_implicitFunction hp_ne hinv_pt
  have hΦ_loc_0 : Φ_loc q₀ = Φ q₀ := hF_cd.implicitFunction_apply_self hp_ne hinv_pt
  have hΦ_loc_iff := hF_cd.eventually_apply_eq_iff_implicitFunction hp_ne hinv_pt
  have hev_eq : Φ =ᶠ[𝓝 q₀] Φ_loc := by
    have hcont_pair : ContinuousAt (fun q : E => (q, Φ_loc q)) q₀ :=
      continuousAt_id.prodMk hΦ_loc_cd.continuousAt
    have hΦ_loc_U2 : Φ_loc q₀ ∈ U₂ := by rwa [hΦ_loc_0]
    have hiff_at : ∀ᶠ p : E × ℝ in 𝓝 (q₀, Φ_loc q₀), F p = F (q₀, Φ q₀) ↔ Φ_loc p.1 = p.2 := by
      rwa [hΦ_loc_0]
    filter_upwards [hU₁.mem_nhds hq₀, hΦ_loc_cd.continuousAt.eventually (hU₂.mem_nhds hΦ_loc_U2),
      hcont_pair.eventually hiff_at] with q hq1 hq2 hqloc
    rw [hF_eq0] at hqloc
    exact (hiff q hq1 (Φ_loc q) hq2).mp (hqloc.mpr rfl)
  exact hΦ_loc_cd.congr_of_eventuallyEq hev_eq

private theorem contDiffAt_prod_frame_comp {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {g₁ : E₁ → E₁} {L : E₂ × ℝ →L[ℝ] E₁} {Qsymm : E₁ × E₁ → E₁} {f : E₁ → ℝ}
    {p : (E₁ × E₂) × ℝ}
    (hg₁ : ContDiffAt ℝ ∞ g₁ p.1.1)
    (hQ : ContDiffAt ℝ ∞ Qsymm (g₁ p.1.1, L (p.1.2, p.2)))
    (hf : ContDiffAt ℝ ∞ f (p.1.1 + Qsymm (g₁ p.1.1, L (p.1.2, p.2)))) :
    ContDiffAt ℝ ∞ (fun q : (E₁ × E₂) × ℝ => f (q.1.1 + Qsymm (g₁ q.1.1, L (q.1.2, q.2)))) p := by
  let π₁ : (E₁ × E₂) × ℝ →L[ℝ] E₁ :=
    (ContinuousLinearMap.fst ℝ E₁ E₂).comp (ContinuousLinearMap.fst ℝ (E₁ × E₂) ℝ)
  let π₂ : (E₁ × E₂) × ℝ →L[ℝ] E₁ :=
    L.comp (((ContinuousLinearMap.snd ℝ E₁ E₂).comp (ContinuousLinearMap.fst ℝ (E₁ × E₂) ℝ)).prod
      (ContinuousLinearMap.snd ℝ (E₁ × E₂) ℝ))
  have h1 : ContDiffAt ℝ ∞ (fun q : (E₁ × E₂) × ℝ => (g₁ (π₁ q), π₂ q)) p :=
    (hg₁.comp p π₁.contDiff.contDiffAt).prodMk π₂.contDiff.contDiffAt
  have hQ_at := hQ.comp p h1
  exact hf.comp p (π₁.contDiff.contDiffAt.add hQ_at)

private theorem fderiv_inr_one_eq_deriv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E × ℝ → ℝ} {q : E} {s₀ d : ℝ}
    (hF : DifferentiableAt ℝ F (q, s₀))
    (hd : HasDerivAt (fun s : ℝ => F (q, s)) d s₀) :
    fderiv ℝ F (q, s₀) (0, 1) = d := by
  have h1 : HasFDerivAt (fun s : ℝ => (q, (0 : ℝ)) + ContinuousLinearMap.inr ℝ E ℝ s)
      (ContinuousLinearMap.inr ℝ E ℝ) s₀ :=
    (ContinuousLinearMap.inr ℝ E ℝ).hasFDerivAt.const_add _
  have h2 : (fun s : ℝ => (q, (0 : ℝ)) + ContinuousLinearMap.inr ℝ E ℝ s) = fun s : ℝ => (q, s) := by
    funext s; exact Prod.ext (add_zero _) (zero_add _)
  rw [h2] at h1
  exact (hF.hasFDerivAt.comp s₀ h1).hasDerivAt.unique hd

/-- Factored helper 1: `F ((y₀, 0), 0) = 0` and `ContDiffAt ℝ ∞ F` on the collar neighborhood. -/
private theorem local_frame_F_contDiffAt {Ω : Set (V (n + 1))}
    {y₀ : V (n + 1)} (hy₀ : y₀ ∈ frontier Ω) {r_c : ℝ} (hr_c : 0 < r_c)
    (hcol : ∀ x : V (n + 1), |sd Ω x| ≤ r_c → ContDiffAt ℝ ∞ (sd Ω) x)
    (Q : V (n + 1) → V (n + 1) ≃ₗᵢ[ℝ] V (n + 1))
    (hQ_symm_cd : ContDiffOn ℝ ∞ (fun p : V (n + 1) × V (n + 1) => (Q p.1).symm p.2)
      (ball (-normal Ω y₀) (1 / 2) ×ˢ univ)) :
    let F : (V (n + 1) × V n) × ℝ → ℝ := fun p =>
      sd Ω (p.1.1 + (Q (-normal Ω p.1.1)).symm (insertLastCLM n (p.1.2, p.2)))
    F ((y₀, 0), 0) = 0 ∧
      (∀ p : (V (n + 1) × V n) × ℝ,
        |sd Ω p.1.1| ≤ r_c → -normal Ω p.1.1 ∈ ball (-normal Ω y₀) (1 / 2) → |F p| ≤ r_c →
        ContDiffAt ℝ ∞ F p) ∧
      ContDiffAt ℝ ∞ F ((y₀, 0), 0) := by
  intro F
  have hnorm_cd_on : ∀ z : V (n + 1), |sd Ω z| ≤ r_c → ContDiffAt ℝ ∞ (fun x => -normal Ω x) z := fun z hz => by
    have heq : (fun x => -normal Ω x) = gradient (sd Ω) := by ext x; simp [normal]
    rw [heq]
    exact (InnerProductSpace.toDual ℝ (V (n + 1))).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp z
      ((hcol z hz).fderiv_right (by simp))
  have hF_0 : F ((y₀, 0), 0) = 0 := by
    dsimp only [F]
    have h0 : insertLastCLM n ((0 : V n), (0 : ℝ)) = 0 := map_zero _
    rw [h0, map_zero, add_zero]
    exact sd_boundary hy₀
  have hF_cd_of : ∀ p : (V (n + 1) × V n) × ℝ,
      |sd Ω p.1.1| ≤ r_c → -normal Ω p.1.1 ∈ ball (-normal Ω y₀) (1 / 2) → |F p| ≤ r_c →
      ContDiffAt ℝ ∞ F p := fun p hp1 hp2 hp3 => by
    have hopen : IsOpen (ball (-normal Ω y₀) (1 / 2) ×ˢ (univ : Set (V (n + 1)))) :=
      isOpen_ball.prod isOpen_univ
    exact contDiffAt_prod_frame_comp (L := insertLastCLM n)
      (hnorm_cd_on p.1.1 hp1) (hQ_symm_cd.contDiffAt (hopen.mem_nhds ⟨hp2, mem_univ _⟩)) (hcol _ hp3)
  have hF_cd : ContDiffAt ℝ ∞ F ((y₀, 0), 0) :=
    hF_cd_of ((y₀, 0), 0) (by rw [sd_boundary hy₀, abs_zero]; exact hr_c.le)
      (mem_ball_self (by norm_num)) (by rw [hF_0, abs_zero]; exact hr_c.le)
  exact ⟨hF_0, hF_cd_of, hF_cd⟩

/-- Factored helper 2: `∂_s F ((y₀, 0), 0) = 1` and invertibility of `D_s F ((y₀, 0), 0)`. -/
private theorem local_frame_F_ds0 {Ω : Set (V (n + 1))} (hΩ : Domain Ω)
    {y₀ : V (n + 1)} (hy₀ : y₀ ∈ frontier Ω)
    (Q : V (n + 1) → V (n + 1) ≃ₗᵢ[ℝ] V (n + 1))
    (hQ_self : ∀ v, ‖v‖ = 1 → v ∈ ball (-normal Ω y₀) (1 / 2) → Q v v = axis (Fin.last n))
    (hF_cd : ContDiffAt ℝ ∞ (fun p : (V (n + 1) × V n) × ℝ =>
      sd Ω (p.1.1 + (Q (-normal Ω p.1.1)).symm (insertLastCLM n (p.1.2, p.2)))) ((y₀, 0), 0)) :
    let F : (V (n + 1) × V n) × ℝ → ℝ := fun p =>
      sd Ω (p.1.1 + (Q (-normal Ω p.1.1)).symm (insertLastCLM n (p.1.2, p.2)))
    fderiv ℝ F ((y₀, 0), 0) ((0 : V (n + 1) × V n), (1 : ℝ)) = 1 ∧
      (fderiv ℝ F ((y₀, 0), 0) ∘L ContinuousLinearMap.inr ℝ (V (n + 1) × V n) ℝ).IsInvertible := by
  intro F
  have hsd_cd_y0 : ContDiffAt ℝ ∞ (sd Ω) y₀ := hΩ.2.2.2.2 y₀ hy₀
  have hF_ds0 : HasDerivAt (fun s : ℝ => F ((y₀, 0), s)) 1 0 := by
    have hline : ∀ s : ℝ, y₀ + (Q (-normal Ω y₀)).symm (insertLastCLM n (0, s)) =
        y₀ + s • (-normal Ω y₀) := fun s => by
      have h1 : insertLastCLM n ((0 : V n), s) = s • axis (Fin.last n) := by
        ext k
        rcases Fin.eq_self_or_eq_succAbove (Fin.last n) k with rfl | ⟨j, rfl⟩
        · simp [axis, insertV_apply_self, EuclideanSpace.single]
        · rw [insertLastCLM_apply, insertV_apply_succAbove]
          simp [axis, EuclideanSpace.single]
      rw [h1, map_smul]
      have hQs : (Q (-normal Ω y₀)).symm (axis (Fin.last n)) = -normal Ω y₀ := by
        rw [← hQ_self (-normal Ω y₀) (by rw [norm_neg]; exact normal_norm hΩ hy₀) (mem_ball_self (by norm_num)),
          LinearIsometryEquiv.symm_apply_apply]
      rw [hQs]
    have hfun : (fun s : ℝ => F ((y₀, 0), s)) = fun s => sd Ω (y₀ + s • (-normal Ω y₀)) := by
      ext s; dsimp only [F]; rw [hline s]
    rw [hfun]
    have hpath : HasDerivAt (fun s : ℝ => y₀ + s • (-normal Ω y₀)) (-normal Ω y₀) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (-normal Ω y₀)).const_add y₀
    have hsd_d : HasFDerivAt (sd Ω) (fderiv ℝ (sd Ω) y₀) (y₀ + (0 : ℝ) • (-normal Ω y₀)) := by
      simpa using (hsd_cd_y0.differentiableAt (by simp)).hasFDerivAt
    have hcomp := hsd_d.comp_hasDerivAt 0 hpath
    have hval : fderiv ℝ (sd Ω) y₀ (-normal Ω y₀) = 1 := by
      rw [map_neg, show fderiv ℝ (sd Ω) y₀ (normal Ω y₀) = -inner ℝ (normal Ω y₀) (normal Ω y₀) from by
        have := Variation.normal_eval Ω y₀ (normal Ω y₀); linarith, neg_neg, normal_self hΩ hy₀]
    rwa [hval] at hcomp
  have hds_val0 : fderiv ℝ F ((y₀, 0), 0) ((0 : V (n + 1) × V n), (1 : ℝ)) = 1 :=
    fderiv_inr_one_eq_deriv (hF_cd.differentiableAt (by simp)) hF_ds0
  have hinv : (fderiv ℝ F ((y₀, 0), 0) ∘L ContinuousLinearMap.inr ℝ (V (n + 1) × V n) ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.refl ℝ ℝ, ContinuousLinearMap.ext fun r => ?_⟩
    change r = fderiv ℝ F ((y₀, 0), 0) (0, r)
    rw [show ((0 : V (n + 1) × V n), r) = r • ((0 : V (n + 1) × V n), (1 : ℝ)) by simp,
      map_smul, hds_val0, smul_eq_mul, mul_one]
  exact ⟨hds_val0, hinv⟩

/-- Factored helper: compute `F((y₀, 0), 0) = 0`, `ContDiffAt ℝ ∞ F`, and `∂_s F ((y₀, 0), 0) = 1`
for a smooth normal frame `Q` near `y₀ ∈ frontier Ω`! -/
private theorem local_frame_sd_ds0 {Ω : Set (V (n + 1))} (hΩ : Domain Ω)
    {y₀ : V (n + 1)} (hy₀ : y₀ ∈ frontier Ω) {r_c : ℝ} (hr_c : 0 < r_c)
    (hcol : ∀ x : V (n + 1), |sd Ω x| ≤ r_c → ContDiffAt ℝ ∞ (sd Ω) x)
    (Q : V (n + 1) → V (n + 1) ≃ₗᵢ[ℝ] V (n + 1))
    (hQ_self : ∀ v, ‖v‖ = 1 → v ∈ ball (-normal Ω y₀) (1 / 2) → Q v v = axis (Fin.last n))
    (hQ_symm_cd : ContDiffOn ℝ ∞ (fun p : V (n + 1) × V (n + 1) => (Q p.1).symm p.2)
      (ball (-normal Ω y₀) (1 / 2) ×ˢ univ)) :
    let F : (V (n + 1) × V n) × ℝ → ℝ := fun p =>
      sd Ω (p.1.1 + (Q (-normal Ω p.1.1)).symm (insertLastCLM n (p.1.2, p.2)))
    F ((y₀, 0), 0) = 0 ∧
      (∀ p : (V (n + 1) × V n) × ℝ,
        |sd Ω p.1.1| ≤ r_c → -normal Ω p.1.1 ∈ ball (-normal Ω y₀) (1 / 2) → |F p| ≤ r_c →
        ContDiffAt ℝ ∞ F p) ∧
      ContDiffAt ℝ ∞ F ((y₀, 0), 0) ∧
      fderiv ℝ F ((y₀, 0), 0) ((0 : V (n + 1) × V n), (1 : ℝ)) = 1 ∧
      (fderiv ℝ F ((y₀, 0), 0) ∘L ContinuousLinearMap.inr ℝ (V (n + 1) × V n) ℝ).IsInvertible := by
  obtain ⟨hF_0, hF_cd_of, hF_cd⟩ := local_frame_F_contDiffAt hy₀ hr_c hcol Q hQ_symm_cd
  obtain ⟨hds_val0, hinv⟩ := local_frame_F_ds0 hΩ hy₀ Q hQ_self hF_cd
  exact ⟨hF_0, hF_cd_of, hF_cd, hds_val0, hinv⟩

/-- Factored helper: construct the local frame `Q` and implicit graph `Φ` at `y₀ ∈ frontier Ω`
together with its local open-box neighborhood predicates `U₁, U₂, δ₃`. -/
private theorem local_implicit_frame_core {Ω : Set (V (n + 1))} (hΩ : Domain Ω)
    (y₀ : V (n + 1)) (hy₀ : y₀ ∈ frontier Ω) :
    ∃ (Q : V (n + 1) → V (n + 1) ≃ₗᵢ[ℝ] V (n + 1)) (Φ : V (n + 1) × V n → ℝ)
      (r_c δ₁ δ₂ δ₃ : ℝ),
      0 < r_c ∧ 0 < δ₁ ∧ 0 < δ₂ ∧ 0 < δ₃ ∧
      (∀ v, ‖v‖ = 1 → v ∈ ball (-normal Ω y₀) (1 / 2) → Q v v = axis (Fin.last n)) ∧
      Φ (y₀, 0) = 0 ∧ ContDiffAt ℝ ∞ Φ (y₀, 0) ∧
      (∀ y ∈ ball y₀ δ₃, ‖-normal Ω y - (-normal Ω y₀)‖ < 1 / 2 ∧ |sd Ω y| < r_c) ∧
      (∀ p : (V (n + 1) × V n) × ℝ,
        let F : (V (n + 1) × V n) × ℝ → ℝ := fun q =>
          sd Ω (q.1.1 + (Q (-normal Ω q.1.1)).symm (insertLastCLM n (q.1.2, q.2)))
        |sd Ω p.1.1| ≤ r_c → -normal Ω p.1.1 ∈ ball (-normal Ω y₀) (1 / 2) → |F p| ≤ r_c →
        ContDiffAt ℝ ∞ F p) ∧
      (∀ q ∈ ball (y₀, (0 : V n)) δ₁, ∀ s ∈ ball (0 : ℝ) δ₂,
        let F : (V (n + 1) × V n) × ℝ → ℝ := fun p =>
          sd Ω (p.1.1 + (Q (-normal Ω p.1.1)).symm (insertLastCLM n (p.1.2, p.2)))
        (1 / 2 : ℝ) < fderiv ℝ F (q, s) ((0 : V (n + 1) × V n), (1 : ℝ)) ∧
        (F (q, s) = 0 ↔ Φ q = s) ∧ |F (q, s)| < r_c) := by
  classical
  have hn : 1 ≤ n := by have := hΩ.1; omega
  obtain ⟨r_c, _, hr_c, _, hcol⟩ := exists_smooth_collar hΩ
  have hnorm_cd_y0 : ContDiffAt ℝ ∞ (fun x => -normal Ω x) y₀ := by
    have heq : (fun x => -normal Ω x) = gradient (sd Ω) := by ext x; simp [normal]
    rw [heq]
    exact (InnerProductSpace.toDual ℝ (V (n + 1))).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp y₀
      ((hΩ.2.2.2.2 y₀ hy₀).fderiv_right (by simp))
  obtain ⟨Q, hQ_self, _, hQ_symm_cd⟩ :=
    smooth_unitFrame_nbhd hn (-normal Ω y₀) (by rw [norm_neg]; exact normal_norm hΩ hy₀)
  let F : (V (n + 1) × V n) × ℝ → ℝ := fun p =>
    sd Ω (p.1.1 + (Q (-normal Ω p.1.1)).symm (insertLastCLM n (p.1.2, p.2)))
  obtain ⟨hF_0, hF_cd_of, hF_cd, hds_val0, hinv⟩ :=
    local_frame_sd_ds0 hΩ hy₀ hr_c (fun z hz => (hcol z hz).1) Q hQ_self hQ_symm_cd
  have hp_ne : (∞ : ℕ∞ω) ≠ 0 := by simp
  let Φ : V (n + 1) × V n → ℝ := hF_cd.implicitFunction hp_ne hinv
  have hΦ_0 : Φ (y₀, 0) = 0 := hF_cd.implicitFunction_apply_self hp_ne hinv
  have hΦ_cd : ContDiffAt ℝ ∞ Φ (y₀, 0) := hF_cd.contDiffAt_implicitFunction hp_ne hinv
  have hΦ_iff := hF_cd.eventually_apply_eq_iff_implicitFunction hp_ne hinv
  have hds_cont : ContinuousAt (fun p : (V (n + 1) × V n) × ℝ =>
      fderiv ℝ F p ((0 : V (n + 1) × V n), (1 : ℝ))) ((y₀, 0), 0) :=
    (hF_cd.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  have hev_y0 : ∀ᶠ y in 𝓝 y₀, ‖-normal Ω y - (-normal Ω y₀)‖ < 1 / 2 ∧ |sd Ω y| < r_c := by
    have h1 : ∀ᶠ y in 𝓝 y₀, ‖-normal Ω y - (-normal Ω y₀)‖ < 1 / 2 :=
      (hnorm_cd_y0.continuousAt.sub continuousAt_const).norm.eventually (gt_mem_nhds (by simp))
    have h2 : ∀ᶠ y in 𝓝 y₀, |sd Ω y| < r_c :=
      (Collar.sd_cont Ω).continuousAt.abs.eventually (gt_mem_nhds (by
        change |sd Ω y₀| < r_c; rw [sd_boundary hy₀, abs_zero]; exact hr_c))
    filter_upwards [h1, h2] with y h1y h2y; exact ⟨h1y, h2y⟩
  have hF_0' : F ((y₀, 0), 0) = 0 := hF_0
  have hΦ_iff' : ∀ᶠ p : (V (n + 1) × V n) × ℝ in 𝓝 ((y₀, 0), 0), F p = F ((y₀, 0), 0) ↔ Φ p.1 = p.2 := hΦ_iff
  have hev_box : ∀ᶠ p : (V (n + 1) × V n) × ℝ in 𝓝 ((y₀, 0), 0),
      (1 / 2 : ℝ) < fderiv ℝ F p ((0 : V (n + 1) × V n), (1 : ℝ)) ∧
      (F p = 0 ↔ Φ p.1 = p.2) ∧
      |F p| < r_c := by
    have h2 : ∀ᶠ p in 𝓝 ((y₀, 0), 0), (1 / 2 : ℝ) < fderiv ℝ F p ((0 : V (n + 1) × V n), (1 : ℝ)) :=
      hds_cont.eventually (lt_mem_nhds (by linarith))
    have h3 : ∀ᶠ p in 𝓝 ((y₀, 0), 0), F p = 0 ↔ Φ p.1 = p.2 := by
      filter_upwards [hΦ_iff'] with p hp; rwa [hF_0'] at hp
    have h4 : ∀ᶠ p in 𝓝 ((y₀, 0), 0), |F p| < r_c :=
      hF_cd.continuousAt.abs.eventually (gt_mem_nhds (by
        change |F ((y₀, 0), 0)| < r_c; rw [hF_0', abs_zero]; exact hr_c))
    filter_upwards [h2, h3, h4] with p h2p h3p h4p
    exact ⟨h2p, h3p, h4p⟩
  rw [nhds_prod_eq] at hev_box
  obtain ⟨U₁, hU₁, U₂, hU₂, hU12⟩ := Filter.eventually_prod_iff.mp hev_box
  obtain ⟨δ₁, hδ₁, hB₁⟩ := Metric.mem_nhds_iff.mp hU₁
  obtain ⟨δ₂, hδ₂, hB₂⟩ := Metric.mem_nhds_iff.mp hU₂
  obtain ⟨δ₃, hδ₃, hB₃⟩ := Metric.mem_nhds_iff.mp hev_y0
  exact ⟨Q, Φ, r_c, δ₁, δ₂, δ₃, hr_c, hδ₁, hδ₂, hδ₃, hQ_self, hΦ_0, hΦ_cd,
    fun y hy => hB₃ hy, hF_cd_of, fun q hq s hs => hU12 (hB₁ hq) (hB₂ hs)⟩

/-- Factored Step 1 of `local_uniform_boundary_atlas`: build smooth frame `Q`, implicit function `Φ`,
and open box radii `r_loc, δ` around `y₀ ∈ frontier Ω`! -/
private theorem local_implicit_frame_box {Ω : Set (V (n + 1))} (hΩ : Domain Ω)
    (y₀ : V (n + 1)) (hy₀ : y₀ ∈ frontier Ω) :
    ∃ (Q : V (n + 1) → V (n + 1) ≃ₗᵢ[ℝ] V (n + 1)) (Φ : V (n + 1) × V n → ℝ) (r_loc δ : ℝ),
      0 < r_loc ∧ r_loc ≤ δ / 4 ∧
      (∀ v, ‖v‖ = 1 → v ∈ ball (-normal Ω y₀) (1 / 2) → Q v v = axis (Fin.last n)) ∧
      (∀ y ∈ ball y₀ (2 * r_loc), -normal Ω y ∈ ball (-normal Ω y₀) (1 / 2)) ∧
      (∀ y ∈ ball y₀ (2 * r_loc), ∀ u ∈ ball (0 : V n) (2 * r_loc), ContDiffAt ℝ ∞ Φ (y, u)) ∧
      (∀ y ∈ closedBall y₀ r_loc, ∀ u ∈ ball (0 : V n) r_loc, |Φ (y, u)| < δ / 2) ∧
      (∀ y ∈ closedBall y₀ r_loc, ∀ u ∈ ball (0 : V n) r_loc, ∀ s ∈ Ioo (-(δ / 2)) (δ / 2),
        let Qy := Q (-normal Ω y)
        ContDiffAt ℝ ∞ (fun t : ℝ => sd Ω (y + Qy.symm (insertLastCLM n (u, t)))) s ∧
        (1 / 2 : ℝ) < deriv (fun t : ℝ => sd Ω (y + Qy.symm (insertLastCLM n (u, t)))) s ∧
        (sd Ω (y + Qy.symm (insertLastCLM n (u, s))) = 0 ↔ Φ (y, u) = s)) := by
  obtain ⟨Q, Φ, r_c, δ₁, δ₂, δ₃, hr_c, hδ₁, hδ₂, hδ₃, hQ_self, hΦ_0, hΦ_cd, hB₃, hF_cd_of, hbox_all⟩ :=
    local_implicit_frame_core hΩ y₀ hy₀
  let F : (V (n + 1) × V n) × ℝ → ℝ := fun p =>
    sd Ω (p.1.1 + (Q (-normal Ω p.1.1)).symm (insertLastCLM n (p.1.2, p.2)))
  let δ : ℝ := min (min δ₁ δ₂) δ₃ / 4
  have hδ : 0 < δ := by positivity
  have hev_Φ_small : ∀ᶠ q in 𝓝 (y₀, (0 : V n)), |Φ q| < δ / 2 :=
    hΦ_cd.continuousAt.abs.eventually (gt_mem_nhds (by
      change |Φ (y₀, 0)| < δ / 2; rw [hΦ_0, abs_zero]; linarith))
  obtain ⟨δ₅, hδ₅, hB₅⟩ := Metric.mem_nhds_iff.mp hev_Φ_small
  let r_loc : ℝ := min (δ / 4) (δ₅ / 4)
  have hr_loc : 0 < r_loc := lt_min (by positivity) (by positivity)
  have hδ_le_1 : δ ≤ δ₁ := by
    have : 0 < min (min δ₁ δ₂) δ₃ := lt_min (lt_min hδ₁ hδ₂) hδ₃
    exact (show δ ≤ min (min δ₁ δ₂) δ₃ by dsimp [δ]; linarith).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ_le_2 : δ ≤ δ₂ := by
    have : 0 < min (min δ₁ δ₂) δ₃ := lt_min (lt_min hδ₁ hδ₂) hδ₃
    exact (show δ ≤ min (min δ₁ δ₂) δ₃ by dsimp [δ]; linarith).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ_le_3 : δ ≤ δ₃ := by
    have : 0 < min (min δ₁ δ₂) δ₃ := lt_min (lt_min hδ₁ hδ₂) hδ₃
    exact (show δ ≤ min (min δ₁ δ₂) δ₃ by dsimp [δ]; linarith).trans (min_le_right _ _)
  have hbox_mem : ∀ y ∈ closedBall y₀ (2 * r_loc), ∀ u ∈ closedBall (0 : V n) (2 * r_loc),
      (y, u) ∈ ball (y₀, (0 : V n)) δ₁ ∧ (y, u) ∈ ball (y₀, (0 : V n)) δ₅ ∧ y ∈ ball y₀ δ₃ := fun y hy u hu => by
    rw [mem_closedBall, dist_eq_norm] at hy hu
    rw [mem_ball, mem_ball, mem_ball, Prod.dist_eq]
    have hdy : dist y y₀ ≤ 2 * r_loc := by rw [dist_eq_norm]; exact hy
    have hdu : dist u 0 ≤ 2 * r_loc := by rw [dist_eq_norm]; exact hu
    have h2r_δ : 2 * r_loc < δ := by have : r_loc ≤ δ / 4 := min_le_left _ _; linarith
    have h2r_δ5 : 2 * r_loc < δ₅ := by have : r_loc ≤ δ₅ / 4 := min_le_right _ _; linarith
    exact ⟨max_lt (lt_of_le_of_lt hdy (h2r_δ.trans_le hδ_le_1)) (lt_of_le_of_lt hdu (h2r_δ.trans_le hδ_le_1)),
      max_lt (lt_of_le_of_lt hdy h2r_δ5) (lt_of_le_of_lt hdu h2r_δ5),
      lt_of_le_of_lt hdy (h2r_δ.trans_le hδ_le_3)⟩
  refine ⟨Q, Φ, r_loc, δ, hr_loc, min_le_left _ _, hQ_self, ?_, ?_, ?_, ?_⟩
  · intro y hy
    rw [mem_ball, dist_eq_norm]
    exact (hB₃ y (hbox_mem y (ball_subset_closedBall hy) 0 (mem_closedBall_self (by positivity))).2.2).1
  · intro y hy u hu
    have hmem := hbox_mem y (ball_subset_closedBall hy) u (ball_subset_closedBall hu)
    have hΦ_sm : |Φ (y, u)| < δ / 2 := hB₅ hmem.2.1
    have hΦ_b2 : Φ (y, u) ∈ ball (0 : ℝ) δ₂ := by
      rw [mem_ball, Real.dist_eq, sub_zero]; exact hΦ_sm.trans_le (by linarith)
    have hbox_pt := hbox_all (y, u) hmem.1 (Φ (y, u)) hΦ_b2
    have hy_prop := hB₃ y hmem.2.2
    exact contDiffAt_of_implicit_unique isOpen_ball isOpen_ball hmem.1 hΦ_b2
      (hF_cd_of ((y, u), Φ (y, u)) hy_prop.2.le (by rw [mem_ball, dist_eq_norm]; exact hy_prop.1) hbox_pt.2.2.le)
      (by linarith [hbox_pt.1])
      (fun q hq1 s hs2 => (hbox_all q hq1 s hs2).2.1)
  · intro y hy u hu
    have hy2 : y ∈ closedBall y₀ (2 * r_loc) := by rw [mem_closedBall] at hy ⊢; linarith
    have hu2 : u ∈ closedBall (0 : V n) (2 * r_loc) := by rw [mem_ball] at hu; rw [mem_closedBall]; linarith
    exact hB₅ (hbox_mem y hy2 u hu2).2.1
  · intro y hy u hu s hs
    have hy2 : y ∈ closedBall y₀ (2 * r_loc) := by rw [mem_closedBall] at hy ⊢; linarith
    have hu2 : u ∈ closedBall (0 : V n) (2 * r_loc) := by rw [mem_ball] at hu; rw [mem_closedBall]; linarith
    have hmem := hbox_mem y hy2 u hu2
    have hs_b2 : s ∈ ball (0 : ℝ) δ₂ := by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hs.1, hδ_le_2], by linarith [hs.2, hδ_le_2]⟩
    have h := hbox_all (y, u) hmem.1 s hs_b2
    have hy_prop := hB₃ y hmem.2.2
    have hny_ball : -normal Ω y ∈ ball (-normal Ω y₀) (1 / 2) := by
      rw [mem_ball, dist_eq_norm]; exact hy_prop.1
    have hF_cd_s : ContDiffAt ℝ ∞ F ((y, u), s) :=
      hF_cd_of ((y, u), s) hy_prop.2.le hny_ball h.2.2.le
    have hslice_cd : ContDiffAt ℝ ∞ (fun t : ℝ => sd Ω (y + (Q (-normal Ω y)).symm (insertLastCLM n (u, t)))) s :=
      hF_cd_s.comp s (contDiffAt_const.prodMk contDiffAt_id)
    have hslice_d : HasDerivAt (fun t : ℝ => sd Ω (y + (Q (-normal Ω y)).symm (insertLastCLM n (u, t))))
        (fderiv ℝ F ((y, u), s) ((0 : V (n + 1) × V n), (1 : ℝ))) s :=
      (hF_cd_s.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_const s (y, u)).prodMk (hasDerivAt_id' s))
    exact ⟨hslice_cd, by rw [hslice_d.deriv]; exact h.1, h.2.1⟩

/-- Local uniform `C^∞` boundary atlas near any `y₀ ∈ frontier Ω`. -/
private theorem local_uniform_boundary_atlas {Ω : Set (V (n + 1))} (hΩ : Domain Ω)
    (y₀ : V (n + 1)) (hy₀ : y₀ ∈ frontier Ω) :
    ∃ (r_loc : ℝ) (B_loc : ℕ → ℝ), 0 < r_loc ∧ (∀ m, 0 ≤ B_loc m) ∧
      ∀ y ∈ frontier Ω ∩ ball y₀ r_loc,
        ∃ ch : BoundaryChart Ω y, ch.r = r_loc ∧
          ∀ m, ∀ u : V n, ‖iteratedFDeriv ℝ m ch.φ u‖ ≤ B_loc m := by
  classical
  obtain ⟨Q, Φ, r_loc, δ, hr_loc, hr_le, hQ_self, hny_ball_all, hΦ_cd_box, hΦ_small_all, hF_box_all⟩ :=
    local_implicit_frame_box hΩ y₀ hy₀
  let bump : ContDiffBump (0 : V n) := ⟨r_loc, (3 / 2) * r_loc, hr_loc, by linarith⟩
  let φ_joint : V (n + 1) × V n → ℝ := fun p =>
    if p.2 ∈ ball (0 : V n) (2 * r_loc) then bump p.2 * Φ p else 0
  have hφ_zero_out : ∀ y : V (n + 1), ∀ u : V n, (3 / 2) * r_loc < ‖u‖ → φ_joint (y, u) = 0 := by
    intro y u hu
    dsimp only [φ_joint]
    split_ifs
    · have hb0 : bump u = 0 := bump.zero_of_le_dist (by rw [dist_zero_right]; dsimp only [bump]; linarith)
      rw [hb0, zero_mul]
    · rfl
  have hφ_joint_cd : ∀ y ∈ ball y₀ (2 * r_loc), ∀ u : V n, ContDiffAt ℝ ∞ φ_joint (y, u) := by
    intro y hy u
    by_cases hu : u ∈ ball (0 : V n) (2 * r_loc)
    · have hopen : IsOpen (ball y₀ (2 * r_loc) ×ˢ ball (0 : V n) (2 * r_loc)) :=
        isOpen_ball.prod isOpen_ball
      have hev : φ_joint =ᶠ[𝓝 (y, u)] fun p => bump p.2 * Φ p :=
        Filter.Eventually.mono (hopen.mem_nhds ⟨hy, hu⟩) fun p hp => by simp only [φ_joint, hp.2, ↓reduceIte]
      exact ((bump.contDiff.comp contDiff_snd).contDiffAt.mul (hΦ_cd_box y hy u hu)).congr_of_eventuallyEq hev
    · have hu_gt : (3 / 2) * r_loc < ‖u‖ := by rw [mem_ball, dist_zero_right, not_lt] at hu; linarith
      have hopen : IsOpen ((univ : Set (V (n + 1))) ×ˢ {v : V n | (3 / 2) * r_loc < ‖v‖}) :=
        isOpen_univ.prod (isOpen_lt continuous_const continuous_norm)
      have hev : φ_joint =ᶠ[𝓝 (y, u)] fun _ => 0 :=
        Filter.Eventually.mono (hopen.mem_nhds ⟨mem_univ _, hu_gt⟩) fun p hp => hφ_zero_out p.1 p.2 hp.2
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hφ_cd_on : ∀ y ∈ closedBall y₀ r_loc, ContDiff ℝ ∞ (fun u => φ_joint (y, u)) := fun y hy => by
    have hy2 : y ∈ ball y₀ (2 * r_loc) := by rw [mem_closedBall] at hy; rw [mem_ball]; linarith
    exact contDiff_iff_contDiffAt.mpr fun u =>
      (hφ_joint_cd y hy2 u).comp u (contDiff_const.prodMk contDiff_id).contDiffAt
  obtain ⟨B_loc, hB_loc_nn, hB_bound⟩ := slice_iteratedFDeriv_bound hr_loc hφ_zero_out hφ_joint_cd
  refine ⟨r_loc, B_loc, hr_loc, hB_loc_nn, fun y ⟨hy_fr, hy_ball⟩ => ?_⟩
  have hy_cl : y ∈ closedBall y₀ r_loc := ball_subset_closedBall hy_ball
  have hy_b2 : y ∈ ball y₀ (2 * r_loc) := by rw [mem_ball] at hy_ball ⊢; linarith
  have hny_unit : ‖-normal Ω y‖ = 1 := by rw [norm_neg]; exact normal_norm hΩ hy_fr
  let Qy : V (n + 1) ≃ₗᵢ[ℝ] V (n + 1) := Q (-normal Ω y)
  have hQy_n : Qy (-normal Ω y) = axis (Fin.last n) := hQ_self (-normal Ω y) hny_unit (hny_ball_all y hy_b2)
  let φy : V n → ℝ := fun u => φ_joint (y, u)
  have hφy_eq_Φ : ∀ u ∈ ball (0 : V n) r_loc, φy u = Φ (y, u) := fun u hu => by
    have hu2 : u ∈ ball (0 : V n) (2 * r_loc) := by rw [mem_ball] at hu ⊢; linarith
    have hb1 : bump u = 1 := bump.one_of_mem_closedBall (ball_subset_closedBall hu)
    simp only [φy, φ_joint, hu2, ↓reduceIte, hb1, one_mul]
  obtain ⟨ch, hchr, hchφ⟩ := boundaryChart_of_local_box hΩ hy_fr Qy hQy_n φy (hφ_cd_on y hy_cl)
    hr_loc hr_le (fun u hu => by rw [hφy_eq_Φ u hu]; exact hΦ_small_all y hy_cl u hu)
    (fun u hu s hs => by
      have h := hF_box_all y hy_cl u hu s hs
      rw [hφy_eq_Φ u hu]
      exact h)
  exact ⟨ch, hchr, by rw [hchφ]; exact hB_bound y hy_cl⟩

/-- **Uniform Global Boundary Atlas**: for any `Domain Ω ⊆ V (n + 1)`, there is a single
radius `r₀ > 0` and uniform `C^m` bounds `B m` such that EVERY `y ∈ frontier Ω` admits a
`BoundaryChart Ω y` of radius `r₀` with `‖iteratedFDeriv ℝ m ch.φ u‖ ≤ B m` everywhere! -/
theorem exists_uniform_boundary_atlas {Ω : Set (V (n + 1))} (hΩ : Domain Ω) :
    ∃ (r₀ : ℝ) (B : ℕ → ℝ), 0 < r₀ ∧ (∀ m, 0 ≤ B m) ∧
      ∀ y ∈ frontier Ω, ∃ ch : BoundaryChart Ω y, ch.r = r₀ ∧
        ∀ m : ℕ, ∀ u : V n, ‖iteratedFDeriv ℝ m ch.φ u‖ ≤ B m := by
  have hfr_comp : IsCompact (frontier Ω) :=
    hΩ.2.2.2.1.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  choose r_y B_y hr_pos hB_nn hloc using fun y : frontier Ω =>
    local_uniform_boundary_atlas hΩ y.1 y.2
  obtain ⟨I, hI⟩ := hfr_comp.elim_finite_subcover (fun y : frontier Ω => ball y.1 (r_y y))
    (fun _ => isOpen_ball) (fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self (hr_pos ⟨y, hy⟩)⟩)
  let r₀ : ℝ := if hne : I.Nonempty then I.inf' hne r_y else 1
  have hr₀_pos : 0 < r₀ := by
    dsimp only [r₀]
    split_ifs with hne
    · exact (Finset.lt_inf'_iff hne).mpr fun y _ => hr_pos y
    · exact one_pos
  let B : ℕ → ℝ := fun m => if hne : I.Nonempty then I.sup' hne (fun y => B_y y m) else 0
  have hB_nn' : ∀ m, 0 ≤ B m := fun m => by
    dsimp only [B]
    split_ifs with hne
    · obtain ⟨y₀, hy₀⟩ := hne
      exact (hB_nn y₀ m).trans (Finset.le_sup' (fun y => B_y y m) hy₀)
    · exact le_rfl
  refine ⟨r₀, B, hr₀_pos, hB_nn', fun y hy => ?_⟩
  obtain ⟨y₀, hy₀I, hy_ball⟩ := mem_iUnion₂.mp (hI hy)
  have hne : I.Nonempty := ⟨y₀, hy₀I⟩
  have hr₀_le : r₀ ≤ r_y y₀ := by
    simp only [r₀, hne, ↓reduceDIte]; exact Finset.inf'_le r_y hy₀I
  obtain ⟨ch, hchr, hchB⟩ := hloc y₀ y ⟨hy, hy_ball⟩
  refine ⟨⟨ch.Q, ch.hQ_normal, ch.φ, ch.hφ_smooth, ch.hφ_zero, ch.hφ_deriv, r₀, hr₀_pos,
    fun u hu s hs => ch.hmem_Ω u (by rw [mem_ball] at hu ⊢; linarith) s
      ⟨by linarith [hs.1], by linarith [hs.2]⟩,
    fun u hu s hs => ch.hmem_fr u (by rw [mem_ball] at hu ⊢; linarith) s
      ⟨by linarith [hs.1], by linarith [hs.2]⟩,
    fun u hu => ch.hnormal u (by rw [mem_ball] at hu ⊢; linarith)⟩, rfl, fun m u => ?_⟩
  have hB_le : B_y y₀ m ≤ B m := by
    simp only [B, hne, ↓reduceDIte]; exact Finset.le_sup' (fun y => B_y y m) hy₀I
  exact (hchB m u).trans hB_le

/-! ## Section 4: Exact smooth boundary lift `liftWall` and intrinsic `C^2` bounds -/

/-- Smooth radial collar cutoff `η : ℝ → ℝ` with `η = 1` on `|s| ≤ r_c / 4` and `η = 0` on `|s| ≥ r_c / 2`. -/
def collarBump (r_c : ℝ) (hr_c : 0 < r_c) : ContDiffBump (0 : ℝ) :=
  ⟨r_c / 4, r_c / 2, by positivity, by linarith⟩

/-- Scalar boundary trace value associated with wall `w`: `v y` for Dirichlet, `∂_ν v y` for Neumann. -/
def wallTraceVal (Ω : Set (V d)) (w : Wall) (v : Func d) (y : V d) : ℂ :=
  match w with
  | .dirichlet => v y
  | .neumann => fderiv ℝ v y (normal Ω y)

/-- Scalar collar prefactor `a_w(x)`: `η(sd Ω x)` for Dirichlet, `-sd Ω x * η(sd Ω x)` for Neumann. -/
def liftWeight (Ω : Set (V d)) (r_c : ℝ) (hr_c : 0 < r_c) (w : Wall) (x : V d) : ℂ :=
  match w with
  | .dirichlet => ((collarBump r_c hr_c (sd Ω x) : ℝ) : ℂ)
  | .neumann => (((-sd Ω x) * collarBump r_c hr_c (sd Ω x) : ℝ) : ℂ)

/-- Exact smooth boundary lift supported in `{|sd Ω x| ≤ r_c / 2}` matching `v` (Dirichlet)
or `∂_ν v` (Neumann) on `frontier Ω`. -/
def liftWall (Ω : Set (V d)) (r_c : ℝ) (hr_c : 0 < r_c) (w : Wall) (v : Func d) (x : V d) : ℂ :=
  if |sd Ω x| < r_c then liftWeight Ω r_c hr_c w x * wallTraceVal Ω w v (retract Ω x) else 0

theorem liftWall_eq_zero_of_le (Ω : Set (V d)) {r_c : ℝ} (hr_c : 0 < r_c) (w : Wall)
    (v : Func d) {x : V d} (hx : r_c / 2 ≤ |sd Ω x|) :
    liftWall Ω r_c hr_c w v x = 0 := by
  unfold liftWall
  split_ifs with hlt
  · have hb0 : collarBump r_c hr_c (sd Ω x) = 0 :=
      (collarBump r_c hr_c).zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hx)
    cases w <;> simp [liftWeight, hb0]
  · rfl

/-- `retract Ω` is `ContDiffAt ℝ ∞` at every point of the open collar `{|sd Ω x| < r_c}`. -/
theorem retract_contDiffAt {Ω : Set (V d)} {r_c : ℝ}
    (hcol : ∀ x : V d, |sd Ω x| ≤ r_c → ContDiffAt ℝ ∞ (sd Ω) x)
    {x : V d} (hx : |sd Ω x| < r_c) :
    ContDiffAt ℝ ∞ (retract Ω) x := by
  have hsd_cd : ContDiffAt ℝ ∞ (sd Ω) x := hcol x hx.le
  have hnorm_cd : ContDiffAt ℝ ∞ (normal Ω) x := by
    have heq : normal Ω = fun z => -gradient (sd Ω) z := by ext z; simp [normal]
    rw [heq]
    exact ((InnerProductSpace.toDual ℝ (V d)).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp x
      (hsd_cd.fderiv_right (by simp))).neg
  exact contDiffAt_id.add (hsd_cd.smul hnorm_cd)

/-- `liftWeight` is globally `ContDiff ℝ ∞` on `V d`. -/
theorem liftWeight_contDiff {Ω : Set (V d)} {r_c : ℝ} (hr_c : 0 < r_c)
    (hcol : ∀ x : V d, |sd Ω x| ≤ r_c → ContDiffAt ℝ ∞ (sd Ω) x) (w : Wall) :
    ContDiff ℝ ∞ (liftWeight Ω r_c hr_c w) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : |sd Ω x| < r_c
  · have hsd_cd : ContDiffAt ℝ ∞ (sd Ω) x := hcol x hx.le
    have hb_cd : ContDiffAt ℝ ∞ (fun z => collarBump r_c hr_c (sd Ω z)) x :=
      (collarBump r_c hr_c).contDiff.contDiffAt.comp x hsd_cd
    cases w
    · exact Complex.ofRealCLM.contDiff.contDiffAt.comp x hb_cd
    · exact Complex.ofRealCLM.contDiff.contDiffAt.comp x (hsd_cd.neg.mul hb_cd)
  · have hx_gt : r_c / 2 < |sd Ω x| := by linarith [not_lt.mp hx]
    have hopen : IsOpen {z : V d | r_c / 2 < |sd Ω z|} :=
      isOpen_lt continuous_const (Collar.sd_cont Ω).abs
    have hev : liftWeight Ω r_c hr_c w =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hopen.mem_nhds hx_gt] with z hz
      have hb0 : collarBump r_c hr_c (sd Ω z) = 0 :=
        (collarBump r_c hr_c).zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hz.le)
      cases w <;> simp [liftWeight, hb0]
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- `liftWall Ω r_c hr_c w v` is globally `ContDiff ℝ ∞` whenever `v` is `ContDiff ℝ ∞`. -/
theorem liftWall_contDiff {Ω : Set (V d)} (hΩ : Domain Ω) {r_c : ℝ} (hr_c : 0 < r_c)
    (hcol : ∀ x : V d, |sd Ω x| ≤ r_c → ContDiffAt ℝ ∞ (sd Ω) x ∧ retract Ω x ∈ frontier Ω)
    (w : Wall) {v : Func d} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (liftWall Ω r_c hr_c w v) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : |sd Ω x| < r_c
  · have hopen : IsOpen {z : V d | |sd Ω z| < r_c} :=
      isOpen_lt (Collar.sd_cont Ω).abs continuous_const
    have hev : liftWall Ω r_c hr_c w v =ᶠ[𝓝 x]
        fun z => liftWeight Ω r_c hr_c w z * wallTraceVal Ω w v (retract Ω z) :=
      Filter.Eventually.mono (hopen.mem_nhds hx) fun z hz => by simp [liftWall, hz]
    have hw_cd := (liftWeight_contDiff hr_c (fun z hz => (hcol z hz).1) w).contDiffAt (x := x)
    have hret_cd := retract_contDiffAt (fun z hz => (hcol z hz).1) hx
    have htr_cd : ContDiffAt ℝ ∞ (fun z => wallTraceVal Ω w v (retract Ω z)) x := by
      cases w
      · exact hv.contDiffAt.comp x hret_cd
      · have hret_fr : retract Ω x ∈ frontier Ω := (hcol x hx.le).2
        have hsd_ret_cd : ContDiffAt ℝ ∞ (sd Ω) (retract Ω x) := hΩ.2.2.2.2 _ hret_fr
        have hnorm_ret_cd : ContDiffAt ℝ ∞ (normal Ω) (retract Ω x) := by
          have heq : normal Ω = fun z => -gradient (sd Ω) z := by ext z; simp [normal]
          rw [heq]
          exact ((InnerProductSpace.toDual ℝ (V d)).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp _
            (hsd_ret_cd.fderiv_right (by simp))).neg
        have hfd_cd : ContDiffAt ℝ ∞ (fun z => fderiv ℝ v (retract Ω z)) x :=
          (hv.contDiffAt.fderiv_right (by simp)).comp x hret_cd
        have hn_cd : ContDiffAt ℝ ∞ (fun z => normal Ω (retract Ω z)) x :=
          hnorm_ret_cd.comp x hret_cd
        exact hfd_cd.clm_apply hn_cd
    exact (hw_cd.mul htr_cd).congr_of_eventuallyEq hev
  · have hx_gt : r_c / 2 < |sd Ω x| := by linarith [not_lt.mp hx]
    have hopen : IsOpen {z : V d | r_c / 2 < |sd Ω z|} :=
      isOpen_lt continuous_const (Collar.sd_cont Ω).abs
    have hev : liftWall Ω r_c hr_c w v =ᶠ[𝓝 x] fun _ => 0 :=
      Filter.Eventually.mono (hopen.mem_nhds hx_gt) fun z hz =>
        liftWall_eq_zero_of_le Ω hr_c w v hz.le
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- Subtracting `liftWall` produces an EXACT `WallBC Ω w` function for BOTH Dirichlet and Neumann! -/
theorem sub_liftWall_wallBC {Ω : Set (V d)} (hΩ : Domain Ω) {r_c : ℝ} (hr_c : 0 < r_c)
    (hcol : ∀ x : V d, |sd Ω x| ≤ r_c → ContDiffAt ℝ ∞ (sd Ω) x ∧ retract Ω x ∈ frontier Ω)
    (w : Wall) {v : Func d} (hv : ContDiff ℝ ∞ v) :
    WallBC Ω w (fun x => v x - liftWall Ω r_c hr_c w v x) := by
  cases w with
  | dirichlet =>
    intro y hy
    have hsd0 : sd Ω y = 0 := sd_boundary hy
    have hlt : |sd Ω y| < r_c := by rw [hsd0, abs_zero]; exact hr_c
    have hb1 : collarBump r_c hr_c (sd Ω y) = 1 := by
      rw [hsd0]; exact (collarBump r_c hr_c).one_of_mem_closedBall (mem_closedBall_self (by dsimp [collarBump]; linarith))
    have hret : retract Ω y = y := retract_frontier hy
    simp [liftWall, liftWeight, wallTraceVal, hlt, hb1, hret]
  | neumann =>
    intro y hy
    have hsd0 : sd Ω y = 0 := sd_boundary hy
    have hlt : |sd Ω y| < r_c := by rw [hsd0, abs_zero]; exact hr_c
    have hret : retract Ω y = y := retract_frontier hy
    have hopen : IsOpen {z : V d | |sd Ω z| < r_c} :=
      isOpen_lt (Collar.sd_cont Ω).abs continuous_const
    have hlift_cd := liftWall_contDiff hΩ hr_c hcol .neumann hv
    have hsub_d : HasFDerivAt (fun x => v x - liftWall Ω r_c hr_c .neumann v x)
        (fderiv ℝ v y - fderiv ℝ (liftWall Ω r_c hr_c .neumann v) y) y :=
      (hv.differentiable (by simp) y).hasFDerivAt.sub (hlift_cd.differentiable (by simp) y).hasFDerivAt
    rw [hsub_d.fderiv]
    change fderiv ℝ v y (normal Ω y) - fderiv ℝ (liftWall Ω r_c hr_c .neumann v) y (normal Ω y) = 0
    -- Compute fderiv ℝ (liftWall ... .neumann v) y (normal Ω y) = fderiv ℝ v y (normal Ω y)
    let a : V d → ℂ := liftWeight Ω r_c hr_c .neumann
    let g : V d → ℂ := fun z => wallTraceVal Ω .neumann v (retract Ω z)
    have hev : liftWall Ω r_c hr_c .neumann v =ᶠ[𝓝 y] fun z => a z * g z :=
      Filter.Eventually.mono (hopen.mem_nhds hlt) fun z hz => by simp [liftWall, a, g, hz]
    have ha_cd : ContDiffAt ℝ ∞ a y :=
      (liftWeight_contDiff hr_c (fun z hz => (hcol z hz).1) .neumann).contDiffAt
    have hg_cd : ContDiffAt ℝ ∞ g y := by
      have hret_cd := retract_contDiffAt (fun z hz => (hcol z hz).1) hlt
      have hsd_ret_cd : ContDiffAt ℝ ∞ (sd Ω) (retract Ω y) := hΩ.2.2.2.2 _ (by rwa [hret])
      have hnorm_ret_cd : ContDiffAt ℝ ∞ (normal Ω) (retract Ω y) := by
        have heq : normal Ω = fun z => -gradient (sd Ω) z := by ext z; simp [normal]
        rw [heq]
        exact ((InnerProductSpace.toDual ℝ (V d)).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp _
          (hsd_ret_cd.fderiv_right (by simp))).neg
      exact ((hv.contDiffAt.fderiv_right (by simp)).comp y hret_cd).clm_apply (hnorm_ret_cd.comp y hret_cd)
    have ha0 : a y = 0 := by simp [a, liftWeight, hsd0]
    have hprod_d : HasFDerivAt (fun z => a z * g z)
        (a y • fderiv ℝ g y + g y • fderiv ℝ a y) y :=
      (ha_cd.differentiableAt (by simp)).hasFDerivAt.mul
        (hg_cd.differentiableAt (by simp)).hasFDerivAt
    rw [hev.fderiv_eq, hprod_d.fderiv]
    change fderiv ℝ v y (normal Ω y) -
      (a y • fderiv ℝ g y (normal Ω y) + g y • fderiv ℝ a y (normal Ω y)) = 0
    rw [ha0, zero_smul, zero_add]
    -- Show fderiv ℝ a y (normal Ω y) = 1
    have ha_deriv : fderiv ℝ a y (normal Ω y) = 1 := by
      have hsd_d : HasFDerivAt (sd Ω) (fderiv ℝ (sd Ω) y) y :=
        ((hcol y hlt.le).1.differentiableAt (by simp)).hasFDerivAt
      have hb_d : HasFDerivAt (fun z => collarBump r_c hr_c (sd Ω z))
          (fderiv ℝ (fun z => collarBump r_c hr_c (sd Ω z)) y) y :=
        (((collarBump r_c hr_c).contDiff.contDiffAt.comp y (hcol y hlt.le).1).differentiableAt (by simp)).hasFDerivAt
      have hprod_r : HasFDerivAt (fun z => (-sd Ω z) * collarBump r_c hr_c (sd Ω z))
          ((-sd Ω y) • fderiv ℝ (fun z => collarBump r_c hr_c (sd Ω z)) y +
            collarBump r_c hr_c (sd Ω y) • (-fderiv ℝ (sd Ω) y)) y :=
        hsd_d.neg.mul hb_d
      have ha_d : HasFDerivAt a (Complex.ofRealCLM.comp _) y :=
        Complex.ofRealCLM.hasFDerivAt.comp y hprod_r
      rw [ha_d.fderiv]
      change Complex.ofRealCLM ((-sd Ω y) • fderiv ℝ (fun z => collarBump r_c hr_c (sd Ω z)) y (normal Ω y) +
        collarBump r_c hr_c (sd Ω y) • (-(fderiv ℝ (sd Ω) y (normal Ω y)))) = 1
      have hb1 : collarBump r_c hr_c 0 = 1 :=
        (collarBump r_c hr_c).one_of_mem_closedBall (mem_closedBall_self (by dsimp [collarBump]; linarith))
      have hval : -(fderiv ℝ (sd Ω) y (normal Ω y)) = 1 := by
        have h1 := Variation.normal_eval Ω y (normal Ω y)
        have h2 := normal_self hΩ hy
        linarith
      rw [hsd0, neg_zero, zero_smul, zero_add, hb1, one_smul, hval, Complex.ofRealCLM_apply, Complex.ofReal_one]
    rw [ha_deriv, smul_eq_mul, mul_one]
    simp [g, wallTraceVal, hret]

/-- Pointwise time derivative of `liftWall`: commutes with `∂_t` at every `x : V d`! -/
theorem liftWall_hasDerivAt_time (Ω : Set (V d)) {r_c : ℝ} (hr_c : 0 < r_c) (w : Wall)
    (v vt : ℝ → Func d) (t : ℝ)
    (hdt : ∀ y ∈ frontier Ω, HasDerivAt (fun r => wallTraceVal Ω w (v r) y) (wallTraceVal Ω w (vt t) y) t)
    (hret : ∀ x : V d, |sd Ω x| < r_c → retract Ω x ∈ frontier Ω) (x : V d) :
    HasDerivAt (fun r => liftWall Ω r_c hr_c w (v r) x) (liftWall Ω r_c hr_c w (vt t) x) t := by
  by_cases hx : |sd Ω x| < r_c
  · have heq : (fun r => liftWall Ω r_c hr_c w (v r) x) =
        fun r => liftWeight Ω r_c hr_c w x * wallTraceVal Ω w (v r) (retract Ω x) := by
      ext r; simp [liftWall, hx]
    rw [heq]; simp only [liftWall, hx, ↓reduceIte]
    exact (hdt (retract Ω x) (hret x hx)).const_mul _
  · have heq : (fun r => liftWall Ω r_c hr_c w (v r) x) = fun _ => 0 := by
      ext r; simp [liftWall, hx]
    rw [heq]; simp only [liftWall, hx, ↓reduceIte]
    exact hasDerivAt_const t (0 : ℂ)

/-- Factored helper: 2nd-order single-coordinate chain+Leibniz bound for `f =ᶠ a * (g_y ∘ u_map)` at `x`. -/
private theorem partialAt_two_comp_mul_bound {x : V (n + 1)} {f a : V (n + 1) → ℂ}
    {g_y : V n → ℂ} {u_map : V (n + 1) → V n} {A R1 R2 M : ℝ}
    (hA_nn : 0 ≤ A) (hR1_nn : 0 ≤ R1) (hM : 0 ≤ M)
    (ha_cd : ContDiff ℝ ∞ a) (hg_cd : ContDiffAt ℝ ∞ g_y 0) (hu_cd : ContDiffAt ℝ ∞ u_map x)
    (hu_x : u_map x = 0)
    (hf_eq : f =ᶠ[𝓝 x] fun z => a z * g_y (u_map z))
    (hg0 : ‖g_y 0‖ ≤ M) (hg1 : ‖fderiv ℝ g_y 0‖ ≤ M) (hg2 : ‖iteratedFDeriv ℝ 2 g_y 0‖ ≤ M)
    (hDu_norm : ‖fderiv ℝ u_map x‖ ≤ R1)
    (hD2u_norm : ∀ e : V (n + 1), ‖e‖ = 1 → ‖fderiv ℝ (fun z => fderiv ℝ u_map z e) x e‖ ≤ R2)
    (i : Fin (n + 1))
    (ha0 : ‖a x‖ ≤ A) (ha1 : ‖partialAt i a x‖ ≤ A) (ha2 : ‖partialAt i (partialAt i a) x‖ ≤ A) :
    ‖partialAt i (partialAt i f) x‖ ≤ A * (1 + 2 * R1 + R1 ^ 2 + R2) * M := by
  let G : V (n + 1) → ℂ := fun z => g_y (u_map z)
  let e : V (n + 1) := axis i
  have he_norm : ‖e‖ = 1 := by simp [e, axis]
  have hG_cd : ContDiffAt ℝ ∞ G x := (hu_x.symm ▸ hg_cd).comp x hu_cd
  have hG1_eq : partialAt i G =ᶠ[𝓝 x] fun z => fderiv ℝ g_y (u_map z) (fderiv ℝ u_map z e) := by
    have hg_at : ContDiffAt ℝ ∞ g_y (u_map x) := by rw [hu_x]; exact hg_cd
    have hopen_g := (hg_at.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).eventually (by simp)
    have hopen_u := (hu_cd.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).eventually (by simp)
    filter_upwards [hu_cd.continuousAt.eventually hopen_g, hopen_u] with z hgz huz
    have hd := (hgz.differentiableAt (by norm_num)).hasFDerivAt.comp z (huz.differentiableAt (by norm_num)).hasFDerivAt
    change fderiv ℝ (g_y ∘ u_map) z e = _; rw [hd.fderiv]; rfl
  have hG1_bound : ‖partialAt i G x‖ ≤ R1 * M := by
    rw [hG1_eq.eq_of_nhds, hu_x]
    calc ‖fderiv ℝ g_y 0 (fderiv ℝ u_map x e)‖
        ≤ ‖fderiv ℝ g_y 0‖ * ‖fderiv ℝ u_map x e‖ := (fderiv ℝ g_y 0).le_opNorm _
      _ ≤ M * (R1 * ‖e‖) := mul_le_mul hg1 ((fderiv ℝ u_map x).le_opNorm e |>.trans
          (mul_le_mul_of_nonneg_right hDu_norm (norm_nonneg e))) (norm_nonneg _) hM
      _ = R1 * M := by rw [he_norm, mul_one, mul_comm]
  have hG2_bound : ‖partialAt i (partialAt i G) x‖ ≤ (R1 ^ 2 + R2) * M := by
    change ‖fderiv ℝ (partialAt i G) x e‖ ≤ _
    rw [hG1_eq.fderiv_eq]
    have hfdg_cd : ContDiffAt ℝ ∞ (fun z => fderiv ℝ g_y (u_map z)) x :=
      ((hu_x.symm ▸ hg_cd).fderiv_right (by simp)).comp x hu_cd
    have hfdu_cd : ContDiffAt ℝ ∞ (fun z => fderiv ℝ u_map z e) x :=
      (hu_cd.fderiv_right (by simp)).clm_apply contDiffAt_const
    have hprod_d := (hfdg_cd.differentiableAt (by simp)).hasFDerivAt.clm_apply
      (hfdu_cd.differentiableAt (by simp)).hasFDerivAt
    rw [hprod_d.fderiv]
    change ‖fderiv ℝ g_y (u_map x) (fderiv ℝ (fun z => fderiv ℝ u_map z e) x e) +
        fderiv ℝ (fun z => fderiv ℝ g_y (u_map z)) x e (fderiv ℝ u_map x e)‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    have ht1 : ‖fderiv ℝ (fun z => fderiv ℝ g_y (u_map z)) x e (fderiv ℝ u_map x e)‖ ≤ R1 ^ 2 * M := by
      have hcomp_d : HasFDerivAt (fun z => fderiv ℝ g_y (u_map z))
          ((fderiv ℝ (fderiv ℝ g_y) (u_map x)).comp (fderiv ℝ u_map x)) x :=
        (((hu_x.symm ▸ hg_cd).fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiableAt one_ne_zero).hasFDerivAt.comp x
          (hu_cd.differentiableAt (by simp)).hasFDerivAt
      rw [hcomp_d.fderiv, ContinuousLinearMap.comp_apply, hu_x]
      let w₁ := fderiv ℝ u_map x e
      have h2eq : fderiv ℝ (fderiv ℝ g_y) 0 w₁ w₁ = iteratedFDeriv ℝ 2 g_y 0 ![w₁, w₁] := by
        let ev : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => V n) ℂ →L[ℝ] ℂ :=
          ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => V n) ℂ (fun _ => w₁)
        have hfeq : (fun z => fderiv ℝ g_y z w₁) = ev ∘ iteratedFDeriv ℝ 1 g_y := by
          ext z; simp [ev, iteratedFDeriv_one_apply]
        have hd1 : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 g_y) 0 :=
          (hg_cd.iteratedFDeriv_right (m := 1) (i := 1) (by simp)).differentiableAt one_ne_zero
        have hd_lhs : HasFDerivAt (fun z => fderiv ℝ g_y z w₁)
            ((fderiv ℝ (fderiv ℝ g_y) 0).flip w₁) 0 := by
          have h := ((hg_cd.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiableAt one_ne_zero).hasFDerivAt.clm_apply
            (hasFDerivAt_const w₁ (0 : V n))
          simpa using h
        have hd_rhs : HasFDerivAt (fun z => fderiv ℝ g_y z w₁)
            (ev.comp (fderiv ℝ (iteratedFDeriv ℝ 1 g_y) 0)) 0 := by
          rw [hfeq]; exact ev.hasFDerivAt.comp 0 hd1.hasFDerivAt
        have huniq := congrArg (fun L => L w₁) (hd_lhs.unique hd_rhs)
        change fderiv ℝ (fderiv ℝ g_y) 0 w₁ w₁ =
          fderiv ℝ (iteratedFDeriv ℝ 1 g_y) 0 w₁ (fun _ => w₁) at huniq
        rw [huniq, iteratedFDeriv_succ_apply_left]
        congr 1; ext j; fin_cases j; rfl
      rw [h2eq]
      have hw1 : ‖w₁‖ ≤ R1 := by
        have := (fderiv ℝ u_map x).le_opNorm e
        rw [he_norm, mul_one] at this
        exact this.trans hDu_norm
      calc ‖iteratedFDeriv ℝ 2 g_y 0 ![w₁, w₁]‖
          ≤ ‖iteratedFDeriv ℝ 2 g_y 0‖ * ∏ k : Fin 2, ‖(![w₁, w₁] : Fin 2 → V n) k‖ :=
            (iteratedFDeriv ℝ 2 g_y 0).le_opNorm _
        _ = ‖iteratedFDeriv ℝ 2 g_y 0‖ * (‖w₁‖ * ‖w₁‖) := by simp [Fin.prod_univ_two]
        _ ≤ M * (R1 * R1) := mul_le_mul hg2 (mul_le_mul hw1 hw1 (norm_nonneg _) hR1_nn)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hM
        _ = R1 ^ 2 * M := by ring
    have ht2 : ‖fderiv ℝ g_y (u_map x) (fderiv ℝ (fun z => fderiv ℝ u_map z e) x e)‖ ≤ R2 * M := by
      rw [hu_x]
      calc ‖fderiv ℝ g_y 0 (fderiv ℝ (fun z => fderiv ℝ u_map z e) x e)‖
          ≤ ‖fderiv ℝ g_y 0‖ * ‖fderiv ℝ (fun z => fderiv ℝ u_map z e) x e‖ :=
            (fderiv ℝ g_y 0).le_opNorm _
        _ ≤ M * R2 := mul_le_mul hg1 (hD2u_norm e he_norm) (norm_nonneg _) hM
        _ = R2 * M := mul_comm _ _
    linarith
  have hpar1_eq : partialAt i f =ᶠ[𝓝 x] fun z => partialAt i a z * G z + a z * partialAt i G z := by
    have hopen_G := (hG_cd.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).eventually (by simp)
    filter_upwards [hf_eq.eventuallyEq_nhds, hopen_G] with z hz hGz
    change fderiv ℝ f z e = _
    rw [hz.fderiv_eq]
    have hd := (ha_cd.differentiable (by simp) z).hasFDerivAt.mul (hGz.differentiableAt (by norm_num)).hasFDerivAt
    change fderiv ℝ (a * G) z e = _
    rw [hd.fderiv]
    change a z * partialAt i G z + G z * partialAt i a z = _
    ring
  have hpar2_eq : partialAt i (partialAt i f) x =
      partialAt i (partialAt i a) x * G x +
      2 * partialAt i a x * partialAt i G x +
      a x * partialAt i (partialAt i G) x := by
    change fderiv ℝ (partialAt i f) x e = _
    rw [hpar1_eq.fderiv_eq]
    have hG1_cd : ContDiffAt ℝ ∞ (partialAt i G) x :=
      (hG_cd.fderiv_right (by simp)).clm_apply contDiffAt_const
    have hd1 := ((smooth_partial ha_cd i).differentiable (by simp) x).hasFDerivAt.mul
      (hG_cd.differentiableAt (by simp)).hasFDerivAt
    have hd2 := (ha_cd.differentiable (by simp) x).hasFDerivAt.mul
      (hG1_cd.differentiableAt (by simp)).hasFDerivAt
    change fderiv ℝ (partialAt i a * G + a * partialAt i G) x e = _
    rw [(hd1.add hd2).fderiv]
    change (partialAt i a x * partialAt i G x + G x * partialAt i (partialAt i a) x) +
      (a x * partialAt i (partialAt i G) x + partialAt i G x * partialAt i a x) = _
    ring
  rw [hpar2_eq]
  have hG0 : ‖G x‖ ≤ M := by simp [G, hu_x, hg0]
  have h1 : ‖partialAt i (partialAt i a) x * G x‖ ≤ A * M := by
    rw [norm_mul]; exact mul_le_mul ha2 hG0 (norm_nonneg _) hA_nn
  have h2 : ‖2 * partialAt i a x * partialAt i G x‖ ≤ 2 * A * R1 * M := by
    rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have := mul_le_mul ha1 hG1_bound (norm_nonneg _) hA_nn
    nlinarith
  have h3 : ‖a x * partialAt i (partialAt i G) x‖ ≤ A * (R1 ^ 2 + R2) * M := by
    rw [norm_mul]
    have := mul_le_mul ha0 hG2_bound (norm_nonneg _) hA_nn
    nlinarith
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  linarith

/-- **Intrinsic Boundary `C^2` Bound for `liftWall` and `lap (liftWall)`**:
for any `Domain Ω ⊆ V (n + 1)` and smooth collar `r_c`, there is a universal geometric
constant `C_lift ≥ 1` (depending ONLY on `Ω` and `r_c`, independent of `v` and `w`) such that
if at every `y ∈ frontier Ω` there is a `BoundaryChart Ω y` whose pulled-back boundary trace
`g_y u := wallTraceVal Ω w v (y + ch.Q.symm (insertLast u (ch.φ u)))` satisfies
`‖iteratedFDeriv ℝ m g_y 0‖ ≤ M` for `m ≤ 2`, then EVERYWHERE on `V (n + 1)`:
`‖liftWall Ω r_c hr_c w v x‖ ≤ C_lift * M` and `‖lap (liftWall Ω r_c hr_c w v) x‖ ≤ C_lift * M`! -/
theorem exists_liftWall_C2_bound {Ω : Set (V (n + 1))} (hΩ : Domain Ω) {r_c : ℝ} (hr_c : 0 < r_c)
    (hcol : ∀ x : V (n + 1), |sd Ω x| ≤ r_c → ContDiffAt ℝ ∞ (sd Ω) x ∧ retract Ω x ∈ frontier Ω) :
    ∃ C_lift : ℝ, 1 ≤ C_lift ∧
      ∀ (w : Wall) (v : Func (n + 1)), ContDiff ℝ ∞ v →
        ∀ M : ℝ, 0 ≤ M →
          (∀ y ∈ frontier Ω, ∃ ch : BoundaryChart Ω y, ∀ m ≤ 2,
            ‖iteratedFDeriv ℝ m (fun u : V n =>
              wallTraceVal Ω w v (y + ch.Q.symm (insertV (Fin.last n) u (ch.φ u)))) 0‖ ≤ M) →
          ∀ x : V (n + 1),
            ‖liftWall Ω r_c hr_c w v x‖ ≤ C_lift * M ∧
            ‖lap (liftWall Ω r_c hr_c w v) x‖ ≤ C_lift * M := by
  -- Compact collar K_half = {|sd Ω x| ≤ r_c / 2}
  let K_half : Set (V (n + 1)) := {x : V (n + 1) | |sd Ω x| ≤ r_c / 2}
  have hK_comp : IsCompact K_half := by
    obtain ⟨R, hR⟩ := hΩ.2.2.2.1.subset_closedBall (0 : V (n + 1))
    have hK_cl : IsClosed K_half := isClosed_le (Collar.sd_cont Ω).abs continuous_const
    refine (isCompact_closedBall (0 : V (n + 1)) (r_c / 2 + R)).of_isClosed_subset hK_cl fun x hx => ?_
    obtain ⟨y, hy, hxy⟩ := Analytic.exists_frontier_dist_le_abs_sd hΩ x
    have hy' : y ∈ closedBall (0 : V (n + 1)) R :=
      closure_minimal hR isClosed_closedBall (frontier_subset_closure hy)
    rw [mem_closedBall] at hy' ⊢
    refine (dist_triangle x y 0).trans (add_le_add ?_ hy')
    rw [dist_eq_norm]; exact hxy.trans hx
  -- Uniform C^2 bounds on retract Ω and liftWeight on K_half
  have hret_cd : ∀ x ∈ K_half, ContDiffAt ℝ ∞ (retract Ω) x := fun x hx =>
    retract_contDiffAt (fun z hz => (hcol z hz).1) (lt_of_le_of_lt hx (by linarith))
  have hret1_cont : ContinuousOn (fun x => ‖fderiv ℝ (retract Ω) x‖) K_half := fun x hx =>
    (((hret_cd x hx).fderiv_right (m := (0 : ℕ∞ω)) (by simp)).continuousAt.norm).continuousWithinAt
  have hret2_cont : ContinuousOn (fun x => ‖iteratedFDeriv ℝ 2 (retract Ω) x‖) K_half := fun x hx =>
    (((hret_cd x hx).iteratedFDeriv_right (m := 0) (i := 2) (by simp)).continuousAt.norm).continuousWithinAt
  obtain ⟨R1_raw, hR1_raw⟩ := hK_comp.exists_bound_of_continuousOn hret1_cont
  obtain ⟨R2_raw, hR2_raw⟩ := hK_comp.exists_bound_of_continuousOn hret2_cont
  let R1 : ℝ := max R1_raw 0
  let R2 : ℝ := max R2_raw 0
  have hR1_nn : 0 ≤ R1 := le_max_right _ _
  have hR2_nn : 0 ≤ R2 := le_max_right _ _
  have hR1 : ∀ x ∈ K_half, ‖fderiv ℝ (retract Ω) x‖ ≤ R1 := fun x hx => by
    have h := hR1_raw x hx; rw [Real.norm_of_nonneg (norm_nonneg _)] at h; exact h.trans (le_max_left _ _)
  have hR2 : ∀ x ∈ K_half, ‖iteratedFDeriv ℝ 2 (retract Ω) x‖ ≤ R2 := fun x hx => by
    have h := hR2_raw x hx; rw [Real.norm_of_nonneg (norm_nonneg _)] at h; exact h.trans (le_max_left _ _)
  -- Uniform C^2 bounds on liftWeight for both walls
  have hlw_cd : ∀ w : Wall, ContDiff ℝ ∞ (liftWeight Ω r_c hr_c w) := fun w =>
    liftWeight_contDiff hr_c (fun z hz => (hcol z hz).1) w
  have hA_exists : ∀ w : Wall, ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ K_half,
      ‖liftWeight Ω r_c hr_c w x‖ ≤ A ∧
      (∀ i : Fin (n + 1), ‖partialAt i (liftWeight Ω r_c hr_c w) x‖ ≤ A) ∧
      (∀ i : Fin (n + 1), ‖partialAt i (partialAt i (liftWeight Ω r_c hr_c w)) x‖ ≤ A) := fun w => by
    obtain ⟨A0, hA0⟩ := hK_comp.exists_bound_of_continuousOn (hlw_cd w).continuous.continuousOn
    choose A1 hA1 using fun i : Fin (n + 1) =>
      hK_comp.exists_bound_of_continuousOn (smooth_partial (hlw_cd w) i).continuous.continuousOn
    choose A2 hA2 using fun i : Fin (n + 1) =>
      hK_comp.exists_bound_of_continuousOn (smooth_partial (smooth_partial (hlw_cd w) i) i).continuous.continuousOn
    let A : ℝ := max (max A0 0) (max (Finset.univ.sup' Finset.univ_nonempty A1)
      (Finset.univ.sup' Finset.univ_nonempty A2))
    refine ⟨A, (le_max_right A0 0).trans (le_max_left _ _), fun x hx => ⟨?_, fun i => ?_, fun i => ?_⟩⟩
    · exact ((hA0 x hx).trans (le_max_left _ _)).trans (le_max_left _ _)
    · exact ((hA1 i x hx).trans (Finset.le_sup' A1 (Finset.mem_univ i))).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · exact ((hA2 i x hx).trans (Finset.le_sup' A2 (Finset.mem_univ i))).trans
        ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨AD, hAD_nn, hAD⟩ := hA_exists .dirichlet
  obtain ⟨AN, hAN_nn, hAN⟩ := hA_exists .neumann
  let A : ℝ := max AD AN
  have hA_nn : 0 ≤ A := hAD_nn.trans (le_max_left _ _)
  have hA : ∀ w : Wall, ∀ x ∈ K_half,
      ‖liftWeight Ω r_c hr_c w x‖ ≤ A ∧
      (∀ i : Fin (n + 1), ‖partialAt i (liftWeight Ω r_c hr_c w) x‖ ≤ A) ∧
      (∀ i : Fin (n + 1), ‖partialAt i (partialAt i (liftWeight Ω r_c hr_c w)) x‖ ≤ A) := by
    intro w x hx
    cases w
    · have h := hAD x hx
      exact ⟨h.1.trans (le_max_left _ _), fun i => (h.2.1 i).trans (le_max_left _ _),
        fun i => (h.2.2 i).trans (le_max_left _ _)⟩
    · have h := hAN x hx
      exact ⟨h.1.trans (le_max_right _ _), fun i => (h.2.1 i).trans (le_max_right _ _),
        fun i => (h.2.2 i).trans (le_max_right _ _)⟩
  let C_lift : ℝ := max 1 (max A ((n + 1 : ℝ) * A * (1 + 2 * R1 + R1 ^ 2 + R2)))
  refine ⟨C_lift, le_max_left _ _, fun w v hv M hM hbd x => ?_⟩
  by_cases hx : |sd Ω x| ≤ r_c / 2
  · have hx_lt : |sd Ω x| < r_c := lt_of_le_of_lt hx (by linarith)
    let y : V (n + 1) := retract Ω x
    have hy_fr : y ∈ frontier Ω := (hcol x hx_lt.le).2
    obtain ⟨ch, hchM⟩ := hbd y hy_fr
    let g_y : V n → ℂ := fun u =>
      wallTraceVal Ω w v (y + ch.Q.symm (insertV (Fin.last n) u (ch.φ u)))
    let Ly : V (n + 1) →L[ℝ] V n := (projLastCLM n).comp ch.Q.toContinuousLinearMap
    have hLy_norm : ∀ z : V (n + 1), ‖Ly z‖ ≤ ‖z‖ := fun z => by
      change ‖projLastCLM n (ch.Q z)‖ ≤ ‖z‖
      exact (norm_projLastCLM_le n (ch.Q z)).trans_eq (ch.Q.norm_map z)
    let u_map : V (n + 1) → V n := fun z => Ly (retract Ω z - y)
    have hu_x : u_map x = 0 := by simp [u_map, y]
    -- On a neighborhood of x, retract Ω z = y + ch.Q.symm (insertV (u_map z) (ch.φ (u_map z)))
    have hret_local : ∀ᶠ z in 𝓝 x,
        |sd Ω z| < r_c ∧ retract Ω z = y + ch.Q.symm (insertV (Fin.last n) (u_map z) (ch.φ (u_map z))) := by
      have hopen1 : IsOpen {z : V (n + 1) | |sd Ω z| < r_c} :=
        isOpen_lt (Collar.sd_cont Ω).abs continuous_const
      have hcont_ret : ContinuousAt (retract Ω) x := (hret_cd x hx).continuousAt
      have hev_dist : ∀ᶠ z in 𝓝 x, ‖retract Ω z - y‖ < ch.r :=
        (hcont_ret.sub continuousAt_const).norm.eventually (gt_mem_nhds (by simp [y, ch.hr_pos]))
      filter_upwards [hopen1.mem_nhds hx_lt, hev_dist] with z hz_lt hz_dist
      refine ⟨hz_lt, ?_⟩
      let q : V (n + 1) := ch.Q (retract Ω z - y)
      have hq_norm : ‖q‖ < ch.r := by rwa [ch.Q.norm_map]
      have hu_lt : u_map z ∈ ball (0 : V n) ch.r := by
        rw [mem_ball, dist_zero_right]
        exact (hLy_norm (retract Ω z - y)).trans_lt hz_dist
      have hs_lt : q (Fin.last n) ∈ Ioo (-ch.r) ch.r := by
        have habs : |q (Fin.last n)| ≤ ‖q‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le q (Fin.last n)
        exact abs_lt.mp (habs.trans_lt hq_norm)
      have hq_decomp : insertV (Fin.last n) (u_map z) (q (Fin.last n)) = q := by
        ext k
        rcases Fin.eq_self_or_eq_succAbove (Fin.last n) k with rfl | ⟨j, rfl⟩
        · simp [insertV_apply_self]
        · rw [insertV_apply_succAbove]; simp [u_map, Ly, projLastCLM, projV, q]
      have hpt_eq : y + ch.Q.symm (insertV (Fin.last n) (u_map z) (q (Fin.last n))) = retract Ω z := by
        rw [hq_decomp]; simp [q]
      have hfr_z : y + ch.Q.symm (insertV (Fin.last n) (u_map z) (q (Fin.last n))) ∈ frontier Ω := by
        rw [hpt_eq]; exact (hcol z hz_lt.le).2
      have hs_eq : q (Fin.last n) = ch.φ (u_map z) := (ch.hmem_fr (u_map z) hu_lt (q (Fin.last n)) hs_lt).mp hfr_z
      rw [← hs_eq, hpt_eq]
    -- Smoothness of g_y at 0 and u_map at x
    have hg_cd : ContDiffAt ℝ ∞ g_y 0 := by
      have hmap_cd : ContDiff ℝ ∞ (fun u : V n => y + ch.Q.symm (insertV (Fin.last n) u (ch.φ u))) :=
        contDiff_const.add (ch.Q.symm.toContinuousLinearMap.contDiff.comp
          ((insertLastCLM n).contDiff.comp (contDiff_id.prodMk ch.hφ_smooth)))
      cases w
      · exact hv.contDiffAt.comp 0 hmap_cd.contDiffAt
      · have hy0 : y + ch.Q.symm (insertV (Fin.last n) (0 : V n) (ch.φ 0)) = y := by
          rw [ch.hφ_zero, show insertV (Fin.last n) (0 : V n) (0 : ℝ) = 0 from map_zero (insertLastCLM n),
            map_zero, add_zero]
        have hsd_y : ContDiffAt ℝ ∞ (sd Ω) y := hΩ.2.2.2.2 y hy_fr
        have hnorm_y : ContDiffAt ℝ ∞ (normal Ω) y := by
          have heq : normal Ω = fun z => -gradient (sd Ω) z := by ext z; simp [normal]
          rw [heq]
          exact ((InnerProductSpace.toDual ℝ (V (n + 1))).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp y
            (hsd_y.fderiv_right (by simp))).neg
        have hfdv : ContDiffAt ℝ ∞ (fderiv ℝ v) ((fun u : V n => y + ch.Q.symm (insertV (Fin.last n) u (ch.φ u))) 0) := by
          dsimp only; rw [hy0]; exact hv.contDiffAt.fderiv_right (by simp)
        have hny : ContDiffAt ℝ ∞ (normal Ω) ((fun u : V n => y + ch.Q.symm (insertV (Fin.last n) u (ch.φ u))) 0) := by
          dsimp only; rw [hy0]; exact hnorm_y
        have h1 : ContDiffAt ℝ ∞ (fun u : V n => fderiv ℝ v (y + ch.Q.symm (insertV (Fin.last n) u (ch.φ u)))) 0 :=
          hfdv.comp 0 hmap_cd.contDiffAt
        have h2 : ContDiffAt ℝ ∞ (fun u : V n => normal Ω (y + ch.Q.symm (insertV (Fin.last n) u (ch.φ u)))) 0 :=
          ContDiffAt.comp (g := normal Ω)
            (f := fun u : V n => y + ch.Q.symm (insertV (Fin.last n) u (ch.φ u))) 0 hny hmap_cd.contDiffAt
        exact h1.clm_apply h2
    have hu_cd : ContDiffAt ℝ ∞ u_map x :=
      Ly.contDiff.contDiffAt.comp x ((hret_cd x hx).sub contDiffAt_const)
    -- Bounds on g_y at 0 for orders 0, 1, 2
    have hg0 : ‖g_y 0‖ ≤ M := by
      have h := hchM 0 (by omega); simpa [iteratedFDeriv_zero_eq_comp] using h
    have hg1 : ‖fderiv ℝ g_y 0‖ ≤ M := by
      have h := hchM 1 (by omega); simpa [norm_iteratedFDeriv_one] using h
    have hg2 : ‖iteratedFDeriv ℝ 2 g_y 0‖ ≤ M := hchM 2 le_rfl
    -- Bounds on u_map derivatives at x: ‖Du(x)‖ ≤ R1, ‖D²u(x)‖ ≤ R2
    have hDu_eq : fderiv ℝ u_map x = Ly.comp (fderiv ℝ (retract Ω) x) := by
      have hd := Ly.hasFDerivAt.comp x (((hret_cd x hx).differentiableAt (by simp)).hasFDerivAt.sub_const y)
      exact hd.fderiv
    have hDu_norm : ‖fderiv ℝ u_map x‖ ≤ R1 := by
      rw [hDu_eq]
      refine ContinuousLinearMap.opNorm_le_bound _ hR1_nn fun z => ?_
      change ‖Ly (fderiv ℝ (retract Ω) x z)‖ ≤ R1 * ‖z‖
      exact (hLy_norm _).trans (((fderiv ℝ (retract Ω) x).le_opNorm z).trans
        (mul_le_mul_of_nonneg_right (hR1 x hx) (norm_nonneg z)))
    have hD2u_norm : ∀ e : V (n + 1), ‖e‖ = 1 →
        ‖fderiv ℝ (fun z => fderiv ℝ u_map z e) x e‖ ≤ R2 := fun e he => by
      have hev_du : (fun z => fderiv ℝ u_map z e) =ᶠ[𝓝 x] fun z => Ly (fderiv ℝ (retract Ω) z e) := by
        have hopen : IsOpen {z : V (n + 1) | |sd Ω z| < r_c} :=
          isOpen_lt (Collar.sd_cont Ω).abs continuous_const
        filter_upwards [hopen.mem_nhds hx_lt] with z hz
        have hcdz := retract_contDiffAt (fun w hw => (hcol w hw).1) hz
        have hd := Ly.hasFDerivAt.comp z ((hcdz.differentiableAt (by simp)).hasFDerivAt.sub_const y)
        change fderiv ℝ (Ly ∘ fun w => retract Ω w - y) z e = _
        rw [hd.fderiv]; rfl
      rw [hev_du.fderiv_eq]
      have hre_diff : DifferentiableAt ℝ (fun z => fderiv ℝ (retract Ω) z e) x :=
        (((hret_cd x hx).fderiv_right (m := (1 : ℕ∞ω)) (by simp)).clm_apply contDiffAt_const).differentiableAt one_ne_zero
      change ‖fderiv ℝ (Ly ∘ fun z => fderiv ℝ (retract Ω) z e) x e‖ ≤ R2
      rw [(Ly.hasFDerivAt.comp x hre_diff.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]
      refine (hLy_norm _).trans ?_
      -- Relate fderiv (fun z => fderiv (retract Ω) z e) x e to iteratedFDeriv 2 (retract Ω) x ![e, e]
      let ev : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => V (n + 1)) (V (n + 1)) →L[ℝ] V (n + 1) :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => V (n + 1)) (V (n + 1)) (fun _ => e)
      have heq_ev : (fun z => fderiv ℝ (retract Ω) z e) = ev ∘ iteratedFDeriv ℝ 1 (retract Ω) := by
        ext z; simp [ev, iteratedFDeriv_one_apply]
      have hd1 : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 (retract Ω)) x :=
        ((hret_cd x hx).iteratedFDeriv_right (m := 1) (i := 1) (by simp)).differentiableAt one_ne_zero
      have h2eq : fderiv ℝ (fun z => fderiv ℝ (retract Ω) z e) x e =
          iteratedFDeriv ℝ 2 (retract Ω) x (fun _ => e) := by
        rw [heq_ev, (ev.hasFDerivAt.comp x hd1.hasFDerivAt).fderiv]
        rw [ContinuousLinearMap.comp_apply, iteratedFDeriv_succ_apply_left]
        rfl
      rw [h2eq]
      refine ((iteratedFDeriv ℝ 2 (retract Ω) x).le_opNorm _).trans ?_
      simp only [Fin.prod_univ_two, he, mul_one]
      exact hR2 x hx
    -- Now bound liftWall and lap (liftWall) at x
    let G : V (n + 1) → ℂ := fun z => g_y (u_map z)
    have hG_eq : liftWall Ω r_c hr_c w v =ᶠ[𝓝 x] fun z => liftWeight Ω r_c hr_c w z * G z := by
      filter_upwards [hret_local] with z ⟨hz_lt, hz_ret⟩
      simp only [liftWall, hz_lt, ↓reduceIte, G, g_y, hz_ret]
    have hval_bound : ‖liftWall Ω r_c hr_c w v x‖ ≤ C_lift * M := by
      rw [hG_eq.eq_of_nhds, norm_mul]
      have hG0 : ‖G x‖ ≤ M := by simp [G, hu_x, hg0]
      have hA0 := (hA w x hx).1
      calc ‖liftWeight Ω r_c hr_c w x‖ * ‖G x‖ ≤ A * M :=
            mul_le_mul hA0 hG0 (norm_nonneg _) hA_nn
        _ ≤ C_lift * M := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hM
    refine ⟨hval_bound, ?_⟩
    -- Bound ‖lap (liftWall) x‖ by bounding ‖partialAt i (partialAt i (liftWall)) x‖ for each i
    have hlift_cd := liftWall_contDiff hΩ hr_c hcol w hv
    rw [lap_eq_sum_partialAt hlift_cd x]
    have hterm_bound : ∀ i : Fin (n + 1),
        ‖partialAt i (partialAt i (liftWall Ω r_c hr_c w v)) x‖ ≤
          A * (1 + 2 * R1 + R1 ^ 2 + R2) * M := fun i =>
      partialAt_two_comp_mul_bound hA_nn hR1_nn hM (hlw_cd w) hg_cd hu_cd hu_x hG_eq
        hg0 hg1 hg2 hDu_norm hD2u_norm i (hA w x hx).1 ((hA w x hx).2.1 i) ((hA w x hx).2.2 i)
    calc ‖∑ i : Fin (n + 1), partialAt i (partialAt i (liftWall Ω r_c hr_c w v)) x‖
        ≤ ∑ i : Fin (n + 1), ‖partialAt i (partialAt i (liftWall Ω r_c hr_c w v)) x‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin (n + 1), (A * (1 + 2 * R1 + R1 ^ 2 + R2) * M) :=
          Finset.sum_le_sum fun i _ => hterm_bound i
      _ = ((n + 1 : ℝ) * A * (1 + 2 * R1 + R1 ^ 2 + R2)) * M := by
          simp [Finset.sum_const, Finset.card_univ]; ring
      _ ≤ C_lift * M := mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_right _ _)) hM
  · -- Outside K_half: liftWall vanishes identically on an open neighborhood of x!
    have hx_gt : r_c / 2 < |sd Ω x| := not_le.mp hx
    have hopen : IsOpen {z : V (n + 1) | r_c / 2 < |sd Ω z|} :=
      isOpen_lt continuous_const (Collar.sd_cont Ω).abs
    have hev : liftWall Ω r_c hr_c w v =ᶠ[𝓝 x] fun _ => 0 :=
      Filter.Eventually.mono (hopen.mem_nhds hx_gt) fun z hz =>
        liftWall_eq_zero_of_le Ω hr_c w v hz.le
    have hlift_cd := liftWall_contDiff hΩ hr_c hcol w hv
    have h0 : liftWall Ω r_c hr_c w v x = 0 := hev.eq_of_nhds
    have hlap0 : lap (liftWall Ω r_c hr_c w v) x = 0 := by
      rw [lap_eq_sum_partialAt hlift_cd x]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hp1 : partialAt i (liftWall Ω r_c hr_c w v) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hev.eventuallyEq_nhds] with z hz
        change fderiv ℝ (liftWall Ω r_c hr_c w v) z (axis i) = 0
        rw [hz.fderiv_eq]; simp
      change fderiv ℝ (partialAt i (liftWall Ω r_c hr_c w v)) x (axis i) = 0
      rw [hp1.fderiv_eq]; simp
    rw [h0, hlap0, norm_zero]
    have hCpos : 0 ≤ C_lift := zero_le_one.trans (le_max_left _ _)
    exact ⟨mul_nonneg hCpos hM, mul_nonneg hCpos hM⟩

end Weyl.Dyn
