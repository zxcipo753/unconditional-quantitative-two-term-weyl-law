module

public import TwoTermWeylLawLean.R10DynCollar

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal BigOperators ComplexConjugate Classical

namespace Weyl.Dyn

open Dirichlet Boundary MeasureId GaussDiv

variable {d n : ℕ}

/-! ## Section 1: Collar normal invariance and uniform geometric pack `HeatGeom` -/

/-- On the smooth collar `{|sd Ω x| ≤ r_c}`, `normal Ω (retract Ω x) = normal Ω x`. -/
theorem normal_retract_eq_of_collar {Ω : Set (V (n + 1))} (hΩ : Domain Ω) {r_c : ℝ}
    (hcol : ∀ x : V (n + 1), |sd Ω x| ≤ r_c →
      ContDiffAt ℝ ∞ (sd Ω) x ∧ ‖normal Ω x‖ = 1 ∧ retract Ω x ∈ frontier Ω)
    {x : V (n + 1)} (hx : |sd Ω x| ≤ r_c) :
    normal Ω (retract Ω x) = normal Ω x := by
  by_cases hs0 : sd Ω x = 0
  · simp [retract, hs0]
  have hret_x : retract Ω x ∈ frontier Ω := (hcol x hx).2.2
  have hnx : ‖normal Ω x‖ = 1 := (hcol x hx).2.1
  let γ : ℝ → V (n + 1) := fun s => x + s • normal Ω x
  have hγ_sd_le : ∀ s ∈ uIcc (0 : ℝ) (sd Ω x), |sd Ω (γ s)| ≤ r_c := fun s hs => by
    have hle : |sd Ω (γ s)| ≤ ‖γ s - retract Ω x‖ := by
      have ho := hΩ.2.2.1
      have hyc : retract Ω x ∈ Ωᶜ := fun h => hret_x.2 (by rwa [ho.interior_eq])
      by_cases hz : γ s ∈ Ω
      · rw [sd_inside hz, abs_of_nonneg infDist_nonneg, ← dist_eq_norm]
        exact infDist_le_dist_of_mem hyc
      · rw [sd, infDist_zero_of_mem (show γ s ∈ Ωᶜ from hz), zero_sub, abs_neg,
          abs_of_nonneg infDist_nonneg, ← dist_eq_norm]
        refine le_of_forall_pos_le_add fun ε hε => ?_
        obtain ⟨w, hwΩ, hwy⟩ := Metric.mem_closure_iff.mp hret_x.1 ε hε
        calc infDist (γ s) Ω ≤ dist (γ s) w := infDist_le_dist_of_mem hwΩ
          _ ≤ dist (γ s) (retract Ω x) + dist (retract Ω x) w := dist_triangle _ _ _
          _ ≤ dist (γ s) (retract Ω x) + ε := by linarith
    have hdiff : γ s - retract Ω x = (s - sd Ω x) • normal Ω x := by simp only [γ, retract]; module
    rw [hdiff, norm_smul, hnx, mul_one, Real.norm_eq_abs] at hle
    have habs : |s - sd Ω x| ≤ |sd Ω x| := by
      rcases le_or_gt 0 (sd Ω x) with hpos | hneg
      · rw [uIcc_of_le hpos] at hs
        rw [abs_of_nonpos (by linarith [hs.2]), abs_of_nonneg hpos]; linarith [hs.1]
      · rw [uIcc_of_ge hneg.le] at hs
        rw [abs_of_nonneg (by linarith [hs.1]), abs_of_neg hneg]; linarith [hs.2]
    exact hle.trans (habs.trans hx)
  let g : ℝ → ℝ := fun s => 1 - inner ℝ (normal Ω (γ s)) (normal Ω x)
  have hg_nn : ∀ s ∈ uIcc (0 : ℝ) (sd Ω x), 0 ≤ g s := fun s hs => by
    have hns := (hcol (γ s) (hγ_sd_le s hs)).2.1
    have hcs := (le_abs_self _).trans (abs_real_inner_le_norm (normal Ω (γ s)) (normal Ω x))
    rw [hns, hnx, mul_one] at hcs
    dsimp only [g]; linarith
  have hg_cont : ContinuousOn g (uIcc (0 : ℝ) (sd Ω x)) := fun s hs => by
    have hsd_cd := (hcol (γ s) (hγ_sd_le s hs)).1
    have hnorm_cont : ContinuousAt (normal Ω) (γ s) := by
      have heq : normal Ω = fun z => -gradient (sd Ω) z := by ext z; simp [normal]
      rw [heq]
      exact ((InnerProductSpace.toDual ℝ (V (n + 1))).symm.toContinuousLinearEquiv.continuous.continuousAt.comp
        (hsd_cd.continuousAt_fderiv (by simp))).neg
    have hγ_cont : ContinuousAt γ s := (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    exact (continuousAt_const.sub ((hnorm_cont.comp hγ_cont).inner continuousAt_const)).continuousWithinAt
  have hftc : (∫ s in (0 : ℝ)..(sd Ω x), g s) = 0 := by
    have hd : ∀ s ∈ uIcc (0 : ℝ) (sd Ω x), HasDerivAt (fun r => r + sd Ω (γ r)) (g s) s := fun s hs => by
      have hγ_d : HasDerivAt γ (normal Ω x) s := by
        simpa [γ] using ((hasDerivAt_id s).smul_const (normal Ω x)).const_add x
      have hsd_d := ((hcol (γ s) (hγ_sd_le s hs)).1.differentiableAt (by simp)).hasFDerivAt
      refine ((hasDerivAt_id s).add (hsd_d.comp_hasDerivAt s hγ_d)).congr_deriv ?_
      have hev := Variation.normal_eval Ω (γ s) (normal Ω x)
      dsimp only [g]; linarith
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hg_cont.intervalIntegrable]
    have h0 : γ 0 = x := by simp [γ]
    have h1 : γ (sd Ω x) = retract Ω x := rfl
    rw [h0, h1, sd_boundary hret_x]; ring
  have hg_end : g (sd Ω x) = 0 := by
    by_contra hne
    have hpos : 0 < g (sd Ω x) := lt_of_le_of_ne (hg_nn (sd Ω x) right_mem_uIcc) (Ne.symm hne)
    have hcont_at : ContinuousWithinAt g (uIcc (0 : ℝ) (sd Ω x)) (sd Ω x) := hg_cont _ right_mem_uIcc
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hcont_at.eventually (lt_mem_nhds (half_lt_self hpos)))
    rcases lt_or_gt_of_ne hs0 with hneg | hgt
    · let δ : ℝ := min (ε / 2) (-(sd Ω x) / 2)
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
    · let δ : ℝ := min (ε / 2) (sd Ω x / 2)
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
  have hinner1 : inner ℝ (normal Ω (retract Ω x)) (normal Ω x) = 1 := by
    change 1 - inner ℝ (normal Ω (retract Ω x)) (normal Ω x) = 0 at hg_end; linarith
  have hny : ‖normal Ω (retract Ω x)‖ = 1 := normal_norm hΩ hret_x
  have hsq : ‖normal Ω (retract Ω x) - normal Ω x‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hny, hnx, hinner1]; ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-- Uniform geometric data pack for the tangent-plane complex heat parametrix on `(Ω, D)`. -/
structure HeatGeom (Ω D : Set (V (n + 1))) where
  r_c : ℝ
  hr_c : 0 < r_c
  hcol : ∀ x : V (n + 1), |sd Ω x| ≤ r_c →
    ContDiffAt ℝ ∞ (sd Ω) x ∧ ‖normal Ω x‖ = 1 ∧ retract Ω x ∈ frontier Ω
  r₀ : ℝ
  B : ℕ → ℝ
  hr₀ : 0 < r₀
  hB_nn : ∀ m, 0 ≤ B m
  hatlas : ∀ y ∈ frontier Ω, ∃ ch : BoundaryChart Ω y, ch.r = r₀ ∧
    ∀ m : ℕ, ∀ u : V n, ‖iteratedFDeriv ℝ m ch.φ u‖ ≤ B m
  r_g : ℝ
  C_g : ℝ
  hr_g : 0 < r_g
  hC_g : 1 ≤ C_g
  hCg_rg : C_g * r_g ≤ 1 / 4
  hquad_lip : ∀ y₁ ∈ frontier Ω, ∀ y₂ ∈ frontier Ω, ‖y₂ - y₁‖ ≤ r_g →
    |⟪normal Ω y₁, y₂ - y₁⟫| ≤ C_g * ‖y₂ - y₁‖ ^ 2 ∧
    ‖normal Ω y₂ - normal Ω y₁‖ ≤ C_g * ‖y₂ - y₁‖
  δ_sep : ℝ
  hδ_sep : 0 < δ_sep
  hsep : ∀ x ∈ D, ∀ y ∈ frontier Ω \ D, δ_sep ≤ ‖x - y‖
  r₁ : ℝ
  hr₁ : 0 < r₁
  hr₁_rc : 4 * r₁ ≤ r_c
  hr₁_r0 : 4 * r₁ ≤ r₀
  hr₁_rg : 4 * r₁ ≤ r_g
  hr₁_sep : 4 * r₁ ≤ δ_sep
  hr₁_one : r₁ ≤ 1
  hr₁_B2 : B 2 * r₁ ≤ 1 / 4
  C_lift : ℝ
  hC_lift : 1 ≤ C_lift
  hlift_C2 : ∀ (w : ℝ), 0 < w → w ≤ min r_c 1 →
    ∀ (v : Func (n + 1)), ContDiff ℝ ∞ v →
    ∀ (x : V (n + 1)), |sd Ω x| ≤ w / 2 →
    ∀ (ch : BoundaryChart Ω (retract Ω x)) (M₀ M₁ M₂ : ℝ),
      0 ≤ M₀ → 0 ≤ M₁ → 0 ≤ M₂ →
      let g_y : V n → ℂ := fun u =>
        partTraceVal Ω D v (retract Ω x + ch.Q.symm (insertV (Fin.last n) u (ch.φ u)))
      ‖g_y 0‖ ≤ M₀ → ‖fderiv ℝ g_y 0‖ ≤ M₁ → ‖iteratedFDeriv ℝ 2 g_y 0‖ ≤ M₂ →
      if retract Ω x ∈ D then
        ‖liftPartition Ω D w v x‖ ≤ C_lift * M₀ ∧
        ‖lap (liftPartition Ω D w v) x‖ ≤ C_lift * (w⁻¹ ^ 2 * M₀ + w⁻¹ * M₁ + M₂)
      else
        ‖liftPartition Ω D w v x‖ ≤ C_lift * w * M₀ ∧
        ‖lap (liftPartition Ω D w v) x‖ ≤ C_lift * (w⁻¹ * M₀ + M₁ + w * M₂)
  C_col : ℝ
  hC_col : 0 < C_col
  hcol_vol : ∀ r : ℝ, 0 < r → (dx Ω).real {x : V (n + 1) | x ∈ Ω ∧ sd Ω x ≤ r} ≤ C_col * r
  C_norm : ℝ
  hC_norm : 1 ≤ C_norm
  hnorm_C2 : ∀ z : V (n + 1), |sd Ω z| ≤ r_c / 2 →
    ‖fderiv ℝ (normal Ω) z‖ ≤ C_norm ∧ ‖iteratedFDeriv ℝ 2 (normal Ω) z‖ ≤ C_norm

theorem exists_heatGeom {Ω D : Set (V (n + 1))} (hΩ : Domain Ω) (hD : Partition Ω D) :
    Nonempty (HeatGeom Ω D) := by
  obtain ⟨r_c, _, hr_c, _, hcol_all⟩ := exists_smooth_collar hΩ
  have hcol : ∀ x : V (n + 1), |sd Ω x| ≤ r_c →
      ContDiffAt ℝ ∞ (sd Ω) x ∧ ‖normal Ω x‖ = 1 ∧ retract Ω x ∈ frontier Ω :=
    fun x hx => ⟨(hcol_all x hx).1, (hcol_all x hx).2.1, (hcol_all x hx).2.2.1⟩
  obtain ⟨r₀, B, hr₀, hB_nn, hatlas⟩ := exists_uniform_boundary_atlas hΩ
  obtain ⟨r_g, C_g, hr_g, hC_g, hCg_rg, hquad_lip⟩ := exists_frontier_quadratic_normal_bound hΩ
  obtain ⟨δ_sep, hδ_sep, hsep⟩ := partition_sep hΩ hD
  obtain ⟨C_lift, hC_lift, hlift_C2⟩ :=
    exists_liftPartition_scaled_C2_bound hΩ hD hr_c (fun x hx => ⟨(hcol x hx).1, (hcol x hx).2.2⟩)
  obtain ⟨C_col, hC_col, hcol_vol⟩ := exists_collar_volume_bound hΩ
  -- Uniform C^2 bound on normal Ω on the compact collar K_half = {|sd Ω z| ≤ r_c / 2}
  let K_half : Set (V (n + 1)) := {z : V (n + 1) | |sd Ω z| ≤ r_c / 2}
  have hK_comp : IsCompact K_half := by
    obtain ⟨R, hR⟩ := hΩ.2.2.2.1.subset_closedBall (0 : V (n + 1))
    refine (isCompact_closedBall (0 : V (n + 1)) (r_c / 2 + R)).of_isClosed_subset
      (isClosed_le (Collar.sd_cont Ω).abs continuous_const) fun z hz => ?_
    obtain ⟨y, hy, hzy⟩ := Analytic.exists_frontier_dist_le_abs_sd hΩ z
    have hy' : y ∈ closedBall (0 : V (n + 1)) R :=
      closure_minimal hR isClosed_closedBall (frontier_subset_closure hy)
    rw [mem_closedBall] at hy' ⊢
    exact (dist_triangle z y 0).trans (add_le_add (by rw [dist_eq_norm]; exact hzy.trans hz) hy')
  have hnorm_cd : ∀ z ∈ K_half, ContDiffAt ℝ ∞ (normal Ω) z := fun z hz => by
    have heq : normal Ω = fun w => -gradient (sd Ω) w := by ext w; simp [normal]
    rw [heq]
    exact ((InnerProductSpace.toDual ℝ (V (n + 1))).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp z
      (((hcol z (hz.trans (by linarith))).1).fderiv_right (by simp))).neg
  obtain ⟨N1, hN1⟩ := hK_comp.exists_bound_of_continuousOn fun z hz =>
    (((hnorm_cd z hz).fderiv_right (m := (0 : ℕ∞ω)) (by simp)).continuousAt.norm).continuousWithinAt
  obtain ⟨N2, hN2⟩ := hK_comp.exists_bound_of_continuousOn fun z hz =>
    (((hnorm_cd z hz).iteratedFDeriv_right (m := 0) (i := 2) (by simp)).continuousAt.norm).continuousWithinAt
  let C_norm : ℝ := max (max N1 N2) 1
  let r₁ : ℝ := min (min (min (r_c / 4) (r₀ / 4)) (min (r_g / 4) (δ_sep / 4)))
    (min 1 (1 / (4 * (B 2 + 1))))
  have hr₁ : 0 < r₁ := lt_min (lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (by positivity))) (lt_min zero_lt_one (by have := hB_nn 2; positivity))
  refine ⟨⟨r_c, hr_c, hcol, r₀, B, hr₀, hB_nn, hatlas, r_g, C_g, hr_g, hC_g, hCg_rg, hquad_lip,
    δ_sep, hδ_sep, hsep, r₁, hr₁, ?_, ?_, ?_, ?_, (min_le_right _ _).trans (min_le_left _ _), ?_,
    C_lift, hC_lift, hlift_C2, C_col, hC_col, hcol_vol, C_norm, le_max_right _ _, fun z hz => ?_⟩⟩
  · have h : r₁ ≤ r_c / 4 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    linarith
  · have h : r₁ ≤ r₀ / 4 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    linarith
  · have h : r₁ ≤ r_g / 4 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  · have h : r₁ ≤ δ_sep / 4 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  · have h : r₁ ≤ 1 / (4 * (B 2 + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have hB2_nn := hB_nn 2
    have h1 := mul_le_mul_of_nonneg_left h hB2_nn
    have h2 : B 2 * (1 / (4 * (B 2 + 1))) ≤ 1 / 4 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    exact h1.trans h2
  · have h1 := hN1 z hz; rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    have h2 := hN2 z hz; rw [Real.norm_of_nonneg (norm_nonneg _)] at h2
    exact ⟨h1.trans ((le_max_left _ _).trans (le_max_left _ _)),
      h2.trans ((le_max_right _ _).trans (le_max_left _ _))⟩

/-! ## Section 2: Tangent-plane complex heat parametrix `heatParam` and exact structural properties -/

/-- Spatial localization bump `χ_loc = 1` on `‖z‖ ≤ r₁/4`, `= 0` on `‖z‖ ≥ r₁/2`. -/
def locBump {Ω D : Set (V (n + 1))} (G : HeatGeom Ω D) : ContDiffBump (0 : V (n + 1)) :=
  ⟨G.r₁ / 4, G.r₁ / 2, by have := G.hr₁; positivity, by linarith [G.hr₁]⟩

/-- Collar cutoff bump `χ_col = 1` on `|t| ≤ r₁/4`, `= 0` on `|t| ≥ r₁/2`. -/
def colBump {Ω D : Set (V (n + 1))} (G : HeatGeom Ω D) : ContDiffBump (0 : ℝ) :=
  ⟨G.r₁ / 4, G.r₁ / 2, by have := G.hr₁; positivity, by linarith [G.hr₁]⟩

/-- Gaussian length scale `L(α') = ‖α'‖ / √(α'.re)` and time-scaled collar width `w(α', s) = 2 √s L(α')`. -/
def gaussLen (α' : ℂ) : ℝ := ‖α'‖ / Real.sqrt α'.re

def scaleW (α' : ℂ) (s : ℝ) : ℝ := 2 * Real.sqrt s * gaussLen α'

theorem gaussLen_pos {α' : ℂ} (hα : 0 < α'.re) : 0 < gaussLen α' := by
  have hα0 : α' ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hα; linarith
  exact div_pos (norm_pos_iff.mpr hα0) (Real.sqrt_pos.mpr hα)

theorem scaleW_pos {α' : ℂ} (hα : 0 < α'.re) {s : ℝ} (hs : 0 < s) : 0 < scaleW α' s :=
  mul_pos (mul_pos zero_lt_two (Real.sqrt_pos.mpr hs)) (gaussLen_pos hα)

theorem scaleW_le_rc {Ω D : Set (V (n + 1))} (G : HeatGeom Ω D) {α' : ℂ} (hα : 0 < α'.re)
    (hL : gaussLen α' ≤ G.r₁ / 8) {s : ℝ} (hs1 : s ≤ 1) : scaleW α' s ≤ G.r_c := by
  have hsq : Real.sqrt s ≤ 1 := Real.sqrt_le_one.mpr hs1
  have hL_nn : 0 ≤ gaussLen α' := (gaussLen_pos hα).le
  have h1 : scaleW α' s ≤ G.r₁ / 4 := by
    unfold scaleW
    nlinarith [Real.sqrt_nonneg s]
  linarith [G.hr₁_rc, G.hr₁]

/-- Direct + tangent-plane reflected complex heat parametrix before boundary lift. -/
def heatParamBase {Ω D : Set (V (n + 1))} (G : HeatGeom Ω D) (α' : ℂ) (s : ℝ)
    (x y : V (n + 1)) : ℂ :=
  ((locBump G (y - x) : ℝ) : ℂ) * cGauss (n + 1) ((s : ℂ) * α') (y - x) +
  ((colBump G (sd Ω x) * locBump G (y - x) * partSign D (retract Ω x) : ℝ) : ℂ) *
    cGauss (n + 1) ((s : ℂ) * α') (y - reflectPt Ω x)

/-- Smooth mixed-partition boundary lift of `heatParamBase` with collar thickness `scaleW α' s`. -/
def heatParamLift {Ω D : Set (V (n + 1))} (G : HeatGeom Ω D) (α' : ℂ) (s : ℝ)
    (x y : V (n + 1)) : ℂ :=
  liftPartition Ω D (scaleW α' s) (heatParamBase G α' s x) y

/-- Full tangent-plane complex heat parametrix satisfying exact `PartitionBC Ω D` in `y`. -/
def heatParam {Ω D : Set (V (n + 1))} (G : HeatGeom Ω D) (α' : ℂ) (s : ℝ)
    (x y : V (n + 1)) : ℂ :=
  heatParamBase G α' s x y - heatParamLift G α' s x y

theorem heatParamBase_contDiff_y {Ω D : Set (V (n + 1))} (G : HeatGeom Ω D) (α' : ℂ) (s : ℝ)
    (x : V (n + 1)) : ContDiff ℝ ∞ (heatParamBase G α' s x) := by
  unfold heatParamBase
  have hloc : ContDiff ℝ ∞ (fun y : V (n + 1) => ((locBump G (y - x) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((locBump G).contDiff.comp (contDiff_id.sub contDiff_const))
  have hg1 : ContDiff ℝ ∞ (fun y : V (n + 1) => cGauss (n + 1) ((s : ℂ) * α') (y - x)) :=
    (cGauss_contDiff (n + 1) _).comp (contDiff_id.sub contDiff_const)
  have hg2 : ContDiff ℝ ∞ (fun y : V (n + 1) => cGauss (n + 1) ((s : ℂ) * α') (y - reflectPt Ω x)) :=
    (cGauss_contDiff (n + 1) _).comp (contDiff_id.sub contDiff_const)
  have hcoef2 : ContDiff ℝ ∞ (fun y : V (n + 1) =>
      ((colBump G (sd Ω x) * locBump G (y - x) * partSign D (retract Ω x) : ℝ) : ℂ)) := by
    have heq : (fun y : V (n + 1) => ((colBump G (sd Ω x) * locBump G (y - x) * partSign D (retract Ω x) : ℝ) : ℂ)) =
        fun y => ((colBump G (sd Ω x) * partSign D (retract Ω x) : ℝ) : ℂ) * ((locBump G (y - x) : ℝ) : ℂ) := by
      ext y; push_cast; ring
    rw [heq]; exact contDiff_const.mul hloc
  exact (hloc.mul hg1).add (hcoef2.mul hg2)

theorem heatParam_contDiff_y {Ω D : Set (V (n + 1))} (hΩ : Domain Ω) (hD : Partition Ω D)
    (G : HeatGeom Ω D) {α' : ℂ} (hα : 0 < α'.re) (hL : gaussLen α' ≤ G.r₁ / 8)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (x : V (n + 1)) :
    ContDiff ℝ ∞ (heatParam G α' s x) :=
  (heatParamBase_contDiff_y G α' s x).sub
    (liftPartition_contDiff hΩ hD (scaleW_pos hα hs) (scaleW_le_rc G hα hL hs1)
      (fun z hz => ⟨(G.hcol z hz).1, (G.hcol z hz).2.2⟩) (heatParamBase_contDiff_y G α' s x))

theorem heatParam_partitionBC {Ω D : Set (V (n + 1))} (hΩ : Domain Ω) (hD : Partition Ω D)
    (G : HeatGeom Ω D) {α' : ℂ} (hα : 0 < α'.re) (hL : gaussLen α' ≤ G.r₁ / 8)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (x : V (n + 1)) :
    PartitionBC Ω D (heatParam G α' s x) :=
  sub_liftPartition_partitionBC hΩ hD (scaleW_pos hα hs) (scaleW_le_rc G hα hL hs1)
    (fun z hz => ⟨(G.hcol z hz).1, (G.hcol z hz).2.2⟩) (heatParamBase_contDiff_y G α' s x)

theorem heatParamBase_conj {Ω D : Set (V (n + 1))} (G : HeatGeom Ω D) {α' : ℂ} (hα : 0 < α'.re)
    {s : ℝ} (hs : 0 < s) (x y : V (n + 1)) :
    conj (heatParamBase G (conj α') s x y) = heatParamBase G α' s x y := by
  have hsα_re : 0 < ((s : ℂ) * α').re := by
    have : ((s : ℂ) * α').re = s * α'.re := by simp
    rw [this]; positivity
  have hconj_arg : (s : ℂ) * conj α' = conj ((s : ℂ) * α') := by simp [Complex.conj_ofReal]
  unfold heatParamBase
  rw [map_add, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, hconj_arg,
    cGauss_conj (n + 1) hsα_re, cGauss_conj (n + 1) hsα_re]

theorem heatParam_conj {Ω D : Set (V (n + 1))} (G : HeatGeom Ω D) {α' : ℂ} (hα : 0 < α'.re)
    {s : ℝ} (hs : 0 < s) (x y : V (n + 1)) :
    conj (heatParam G (conj α') s x y) = heatParam G α' s x y := by
  have hsc : scaleW (conj α') s = scaleW α' s := by
    simp [scaleW, gaussLen]
  unfold heatParam heatParamLift
  rw [map_sub, heatParamBase_conj G hα hs x y,
    liftPartition_conj Ω D (scaleW (conj α') s) (heatParamBase_contDiff_y G (conj α') s x) y, hsc]
  congr 1
  have hfun : (fun z => conj (heatParamBase G (conj α') s x z)) = heatParamBase G α' s x :=
    funext fun z => heatParamBase_conj G hα hs x z
  rw [hfun]

/-- Exact time derivative of `heatParamBase G α' s x y` for `s > 0`. -/
def heatParamBaseDt {Ω D : Set (V (n + 1))} (G : HeatGeom Ω D) (α' : ℂ) (s : ℝ)
    (x y : V (n + 1)) : ℂ :=
  ((locBump G (y - x) : ℝ) : ℂ) * (α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (y - x)) +
  ((colBump G (sd Ω x) * locBump G (y - x) * partSign D (retract Ω x) : ℝ) : ℂ) *
    (α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (y - reflectPt Ω x))

theorem heatParamBase_hasDerivAt_time {Ω D : Set (V (n + 1))} (G : HeatGeom Ω D)
    {α' : ℂ} (hα : 0 < α'.re) {s : ℝ} (hs : 0 < s) (x y : V (n + 1)) :
    HasDerivAt (fun r => heatParamBase G α' r x y) (heatParamBaseDt G α' s x y) s := by
  unfold heatParamBase heatParamBaseDt
  exact ((cGauss_hasDerivAt_time (n + 1) hα hs (y - x)).const_mul _).fun_add
    ((cGauss_hasDerivAt_time (n + 1) hα hs (y - reflectPt Ω x)).const_mul _)

/-- Helper: `cGauss (n + 1) ((r : ℂ) * α') (y - p)` has spatial `fderiv` differentiable in `r > 0`
matching `fderiv ℝ (fun z => α' * lap (cGauss ...) (z - p)) y v`. -/
private theorem cGauss_fderiv_hasDerivAt_time {α' : ℂ} (hα : 0 < α'.re) {s : ℝ} (hs : 0 < s)
    (p y v : V (n + 1)) :
    HasDerivAt (fun r : ℝ => fderiv ℝ (fun z => cGauss (n + 1) ((r : ℂ) * α') (z - p)) y v)
      (fderiv ℝ (fun z => α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (z - p)) y v) s := by
  have hα0 : α' ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hα; linarith
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hsα0 : (s : ℂ) * α' ≠ 0 := mul_ne_zero hs0 hα0
  -- Express fderiv along v explicitly via cGauss_partialAt: -(⟪y - p, v⟫ / (2 r α')) * cGauss(r α', y - p)!
  have hfderiv_eq : ∀ r : ℝ, 0 < r →
      fderiv ℝ (fun z => cGauss (n + 1) ((r : ℂ) * α') (z - p)) y v =
        (-((inner ℝ (y - p) v : ℝ) : ℂ) / (2 * ((r : ℂ) * α'))) * cGauss (n + 1) ((r : ℂ) * α') (y - p) := by
    intro r hr
    have hrα0 : (r : ℂ) * α' ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hα0
    have hdecomp : v = ∑ i : Fin (n + 1), v i • axis i := by
      ext k; simp [axis, EuclideanSpace.single, Pi.single_apply]
    conv_lhs => rw [hdecomp, map_sum]
    have hterm : ∀ i : Fin (n + 1),
        fderiv ℝ (fun z => cGauss (n + 1) ((r : ℂ) * α') (z - p)) y (v i • axis i) =
          (-(((y - p) i * v i : ℝ) : ℂ) / (2 * ((r : ℂ) * α'))) * cGauss (n + 1) ((r : ℂ) * α') (y - p) := fun i => by
      rw [map_smul, Complex.real_smul]
      have hcomp := ((cGauss_contDiff (n + 1) ((r : ℂ) * α')).differentiable (by simp) (y - p)).hasFDerivAt.comp y
        ((hasFDerivAt_id y).sub_const p)
      change ((v i : ℝ) : ℂ) * (fderiv ℝ (cGauss (n + 1) ((r : ℂ) * α') ∘ fun x => id x - p) y (axis i)) = _
      rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
      change ((v i : ℝ) : ℂ) * partialAt i (cGauss (n + 1) ((r : ℂ) * α')) (y - p) = _
      rw [cGauss_partialAt (n + 1) hrα0 (y - p) i]
      push_cast; ring
    simp_rw [hterm, ← Finset.sum_mul, ← Finset.sum_div]
    congr 2
    rw [PiLp.inner_apply]
    have hsum : (∑ i : Fin (n + 1), -(((y - p) i * v i : ℝ) : ℂ)) =
        -(((∑ i : Fin (n + 1), inner ℝ ((y - p) i) (v i) : ℝ) : ℂ)) := by
      rw [Finset.sum_neg_distrib]; push_cast
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_; simp [mul_comm]
    exact hsum
  -- Compute the RHS fderiv explicitly too!
  have hrhs_eq : fderiv ℝ (fun z => α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (z - p)) y v =
      (((inner ℝ (y - p) v : ℝ) : ℂ) / (2 * (s : ℂ) ^ 2 * α')) * cGauss (n + 1) ((s : ℂ) * α') (y - p) +
      (-((inner ℝ (y - p) v : ℝ) : ℂ) / (2 * ((s : ℂ) * α'))) * (α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (y - p)) := by
    have hlap_eq : (fun z => α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (z - p)) =
        fun z => (-((n + 1 : ℕ) : ℂ) / (2 * (s : ℂ)) + (4 * (s : ℂ) ^ 2 * α')⁻¹ * ((‖z - p‖ ^ 2 : ℝ) : ℂ)) *
          cGauss (n + 1) ((s : ℂ) * α') (z - p) := by
      ext z; rw [cGauss_lap (n + 1) hsα0 (z - p)]; field_simp [hs0, hα0]
    rw [hlap_eq]
    have hnsq : HasFDerivAt (fun z : V (n + 1) => ‖z - p‖ ^ 2)
        ((2 : ℝ) • innerSL ℝ (y - p)) y := by
      have h1 := ((hasFDerivAt_id y).sub_const p).norm_sq
      refine h1.congr_fderiv ?_
      ext w; change (2 : ℕ) • ⟪y - p, w⟫ = (2 : ℝ) * ⟪y - p, w⟫; simp [nsmul_eq_mul]
    have hc1 : HasFDerivAt (fun z : V (n + 1) => -((n + 1 : ℕ) : ℂ) / (2 * (s : ℂ)) +
        (4 * (s : ℂ) ^ 2 * α')⁻¹ * ((‖z - p‖ ^ 2 : ℝ) : ℂ))
        ((4 * (s : ℂ) ^ 2 * α')⁻¹ • (Complex.ofRealCLM.comp ((2 : ℝ) • innerSL ℝ (y - p)))) y := by
      have h1 := (Complex.ofRealCLM.hasFDerivAt.comp y hnsq).const_smul (4 * (s : ℂ) ^ 2 * α')⁻¹
      exact h1.const_add (-((n + 1 : ℕ) : ℂ) / (2 * (s : ℂ)))
    have hc2 : HasFDerivAt (fun z : V (n + 1) => cGauss (n + 1) ((s : ℂ) * α') (z - p))
        (fderiv ℝ (fun z => cGauss (n + 1) ((s : ℂ) * α') (z - p)) y) y :=
      (((cGauss_contDiff (n + 1) _).comp (contDiff_id.sub contDiff_const)).differentiable (by simp) y).hasFDerivAt
    have hprod := hc1.mul hc2
    change fderiv ℝ ((fun z => -((n + 1 : ℕ) : ℂ) / (2 * (s : ℂ)) +
        (4 * (s : ℂ) ^ 2 * α')⁻¹ * ((‖z - p‖ ^ 2 : ℝ) : ℂ)) *
      (fun z => cGauss (n + 1) ((s : ℂ) * α') (z - p))) y v = _
    rw [hprod.fderiv]
    change (-((n + 1 : ℕ) : ℂ) / (2 * (s : ℂ)) + (4 * (s : ℂ) ^ 2 * α')⁻¹ * ((‖y - p‖ ^ 2 : ℝ) : ℂ)) *
        fderiv ℝ (fun z => cGauss (n + 1) ((s : ℂ) * α') (z - p)) y v +
      cGauss (n + 1) ((s : ℂ) * α') (y - p) *
        ((4 * (s : ℂ) ^ 2 * α')⁻¹ * (((2 * inner ℝ (y - p) v : ℝ) : ℂ))) = _
    rw [hfderiv_eq s hs, cGauss_lap (n + 1) hsα0 (y - p)]
    push_cast; field_simp [hs0, hα0]; ring
  rw [hrhs_eq]
  have hev : (fun r : ℝ => fderiv ℝ (fun z => cGauss (n + 1) ((r : ℂ) * α') (z - p)) y v) =ᶠ[𝓝 s]
      fun r : ℝ => (-((inner ℝ (y - p) v : ℝ) : ℂ) / (2 * ((r : ℂ) * α'))) * cGauss (n + 1) ((r : ℂ) * α') (y - p) :=
    Filter.Eventually.mono (lt_mem_nhds hs) fun r hr => hfderiv_eq r hr
  have hd_coef : HasDerivAt (fun r : ℝ => -((inner ℝ (y - p) v : ℝ) : ℂ) / (2 * ((r : ℂ) * α')))
      (((inner ℝ (y - p) v : ℝ) : ℂ) / (2 * (s : ℂ) ^ 2 * α')) s := by
    have hlin : HasDerivAt (fun r : ℝ => 2 * ((r : ℂ) * α')) (2 * α') s := by
      have h1 := ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const α').const_mul (2 : ℂ)
      exact h1.congr_deriv (by simp)
    have hinv := (hlin.inv (mul_ne_zero two_ne_zero hsα0)).const_mul (-((inner ℝ (y - p) v : ℝ) : ℂ))
    have heq : (fun r : ℝ => -((inner ℝ (y - p) v : ℝ) : ℂ) / (2 * ((r : ℂ) * α'))) =
        fun r : ℝ => -((inner ℝ (y - p) v : ℝ) : ℂ) * (2 * ((r : ℂ) * α'))⁻¹ := by
      ext r; rw [div_eq_mul_inv]
    rw [heq]
    exact hinv.congr_deriv (by field_simp [hs0, hα0])
  exact ((hd_coef.mul (cGauss_hasDerivAt_time (n + 1) hα hs (y - p))).congr_of_eventuallyEq hev).congr_deriv (by ring)

/-- Exact time derivative of `partTraceVal Ω D (heatParamBase G α' r x) y` at `y ∈ frontier Ω`. -/
theorem partTraceVal_heatParamBase_hasDerivAt_time {Ω D : Set (V (n + 1))} (G : HeatGeom Ω D)
    {α' : ℂ} (hα : 0 < α'.re) {s : ℝ} (hs : 0 < s) (x y : V (n + 1)) :
    HasDerivAt (fun r => partTraceVal Ω D (heatParamBase G α' r x) y)
      (partTraceVal Ω D (heatParamBaseDt G α' s x) y) s := by
  unfold partTraceVal
  split_ifs
  · exact heatParamBase_hasDerivAt_time G hα hs x y
  · -- Neumann trace: fderiv in y along normal Ω y commutes with ∂_r!
    let c1 : Func (n + 1) := fun z => ((locBump G (z - x) : ℝ) : ℂ)
    let c2 : Func (n + 1) := fun z => ((colBump G (sd Ω x) * locBump G (z - x) * partSign D (retract Ω x) : ℝ) : ℂ)
    have hc1_cd : ContDiff ℝ ∞ c1 :=
      Complex.ofRealCLM.contDiff.comp ((locBump G).contDiff.comp (contDiff_id.sub contDiff_const))
    have hc2_cd : ContDiff ℝ ∞ c2 := by
      have heq : c2 = fun z => ((colBump G (sd Ω x) * partSign D (retract Ω x) : ℝ) : ℂ) * c1 z := by
        ext z; dsimp only [c1, c2]; push_cast; ring
      rw [heq]; exact contDiff_const.mul hc1_cd
    let ν : V (n + 1) := normal Ω y
    have hprod_eq : ∀ (f₁ f₂ : Func (n + 1)), ContDiff ℝ ∞ f₁ → ContDiff ℝ ∞ f₂ →
        fderiv ℝ (fun z => c1 z * f₁ z + c2 z * f₂ z) y ν =
          (fderiv ℝ c1 y ν * f₁ y + c1 y * fderiv ℝ f₁ y ν) +
          (fderiv ℝ c2 y ν * f₂ y + c2 y * fderiv ℝ f₂ y ν) := fun f₁ f₂ hf₁ hf₂ => by
      have hd1 := (hc1_cd.differentiable (by simp) y).hasFDerivAt.mul (hf₁.differentiable (by simp) y).hasFDerivAt
      have hd2 := (hc2_cd.differentiable (by simp) y).hasFDerivAt.mul (hf₂.differentiable (by simp) y).hasFDerivAt
      change fderiv ℝ (c1 * f₁ + c2 * f₂) y ν = _
      rw [(hd1.add hd2).fderiv]
      change (c1 y * fderiv ℝ f₁ y ν + f₁ y * fderiv ℝ c1 y ν) +
        (c2 y * fderiv ℝ f₂ y ν + f₂ y * fderiv ℝ c2 y ν) = _
      ring
    have heq_r : (fun r : ℝ => fderiv ℝ (heatParamBase G α' r x) y ν) = fun r : ℝ =>
        (fderiv ℝ c1 y ν * cGauss (n + 1) ((r : ℂ) * α') (y - x) +
          c1 y * fderiv ℝ (fun z => cGauss (n + 1) ((r : ℂ) * α') (z - x)) y ν) +
        (fderiv ℝ c2 y ν * cGauss (n + 1) ((r : ℂ) * α') (y - reflectPt Ω x) +
          c2 y * fderiv ℝ (fun z => cGauss (n + 1) ((r : ℂ) * α') (z - reflectPt Ω x)) y ν) := by
      ext r
      exact hprod_eq _ _ ((cGauss_contDiff (n + 1) _).comp (contDiff_id.sub contDiff_const))
        ((cGauss_contDiff (n + 1) _).comp (contDiff_id.sub contDiff_const))
    have hrhs : fderiv ℝ (heatParamBaseDt G α' s x) y ν =
        (fderiv ℝ c1 y ν * (α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (y - x)) +
          c1 y * fderiv ℝ (fun z => α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (z - x)) y ν) +
        (fderiv ℝ c2 y ν * (α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (y - reflectPt Ω x)) +
          c2 y * fderiv ℝ (fun z => α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (z - reflectPt Ω x)) y ν) :=
      hprod_eq _ _ (contDiff_const.mul ((smooth_lap (cGauss_contDiff (n + 1) _)).comp (contDiff_id.sub contDiff_const)))
        (contDiff_const.mul ((smooth_lap (cGauss_contDiff (n + 1) _)).comp (contDiff_id.sub contDiff_const)))
    rw [heq_r, hrhs]
    have h1 := ((cGauss_hasDerivAt_time (n + 1) hα hs (y - x)).const_mul (fderiv ℝ c1 y ν)).fun_add
      ((cGauss_fderiv_hasDerivAt_time hα hs x y ν).const_mul (c1 y))
    have h2 := ((cGauss_hasDerivAt_time (n + 1) hα hs (y - reflectPt Ω x)).const_mul (fderiv ℝ c2 y ν)).fun_add
      ((cGauss_fderiv_hasDerivAt_time hα hs (reflectPt Ω x) y ν).const_mul (c2 y))
    exact h1.fun_add h2

/-- Pointwise time derivative of `heatParamLift` for `s > 0`. -/
def heatParamLiftDt {Ω D : Set (V (n + 1))} (G : HeatGeom Ω D) (α' : ℂ) (s : ℝ)
    (x y : V (n + 1)) : ℂ :=
  let w : ℝ := scaleW α' s
  let w' : ℝ := gaussLen α' / Real.sqrt s
  let dtBump : ℝ := -((sd Ω y * w') / w ^ 2) * deriv unitCollarBump (sd Ω y / w)
  if |sd Ω y| < w then
    if retract Ω y ∈ D then
      ((dtBump : ℝ) : ℂ) * partTraceVal Ω D (heatParamBase G α' s x) (retract Ω y) +
      ((unitCollarBump (sd Ω y / w) : ℝ) : ℂ) * partTraceVal Ω D (heatParamBaseDt G α' s x) (retract Ω y)
    else
      (((-sd Ω y) * dtBump : ℝ) : ℂ) * partTraceVal Ω D (heatParamBase G α' s x) (retract Ω y) +
      (((-sd Ω y) * unitCollarBump (sd Ω y / w) : ℝ) : ℂ) * partTraceVal Ω D (heatParamBaseDt G α' s x) (retract Ω y)
  else 0

theorem heatParam_hasDerivAt_time {Ω D : Set (V (n + 1))} (G : HeatGeom Ω D)
    {α' : ℂ} (hα : 0 < α'.re) (hL : gaussLen α' ≤ G.r₁ / 8)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (x y : V (n + 1)) :
    HasDerivAt (fun r => heatParam G α' r x y)
      (heatParamBaseDt G α' s x y - heatParamLiftDt G α' s x y) s := by
  have hw_d : HasDerivAt (scaleW α') (gaussLen α' / Real.sqrt s) s := by
    unfold scaleW
    have h1 := ((Real.hasDerivAt_sqrt hs.ne').const_mul (2 : ℝ)).mul_const (gaussLen α')
    refine h1.congr_deriv ?_; ring
  have hwr : scaleW α' s ≤ G.r_c := scaleW_le_rc G hα hL hs1
  have hlift_d := liftPartition_hasDerivAt_time_scaled Ω D (scaleW α') (fun r => gaussLen α' / Real.sqrt r)
    (fun r => heatParamBase G α' r x) (fun r => heatParamBaseDt G α' r x)
    (scaleW_pos hα hs) hw_d
    (fun z _ => partTraceVal_heatParamBase_hasDerivAt_time G hα hs x z)
    (fun z hz => (G.hcol z (lt_of_lt_of_le hz hwr).le).2.2) y
  exact (heatParamBase_hasDerivAt_time G hα hs x y).fun_sub hlift_d

/-! ## Section 3: Generic Gaussian absorption and `C^2` calculus helpers -/

/-- For every `k : ℕ`, `t^k * exp(-t^2)` is uniformly bounded on `[0, ∞)`. -/
theorem pow_mul_exp_neg_sq_le (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → t ^ k * Real.exp (-(t ^ 2)) ≤ C := by
  have hlim : Tendsto (fun t : ℝ => t ^ k * Real.exp (-(t ^ 2))) atTop (𝓝 0) := by
    have hle : ∀ᶠ t : ℝ in atTop, ‖t ^ k * Real.exp (-(t ^ 2))‖ ≤ t ^ k * Real.exp (-t) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hle
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k))
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds zero_lt_one))
  let R' : ℝ := max R 0
  have hcont : ContinuousOn (fun t : ℝ => t ^ k * Real.exp (-(t ^ 2))) (Icc 0 R') :=
    ((continuous_pow k).mul (Real.continuous_exp.comp ((continuous_pow 2).neg))).continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t ht => ?_⟩
  by_cases hle : t ≤ R'
  · have h1 := hM t ⟨ht, hle⟩
    rw [Real.norm_of_nonneg (by positivity)] at h1
    exact h1.trans (le_max_left _ _)
  · exact (hR t ((le_max_left R 0).trans (not_le.mp hle).le)).le.trans (le_max_right _ _)

/-- For every `k : ℕ` and `c > 0`, `exp(-c / t^2) ≤ C * t^k` for all `t > 0`. -/
theorem exp_neg_div_sq_le_pow (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → Real.exp (-c / t ^ 2) ≤ C * t ^ k := by
  obtain ⟨C₀, hC₀, hbd⟩ := pow_mul_exp_neg_sq_le k
  refine ⟨C₀ / (Real.sqrt c) ^ k, div_pos hC₀ (pow_pos (Real.sqrt_pos.mpr hc) k), fun t ht => ?_⟩
  let u : ℝ := Real.sqrt c / t
  have hu_nn : 0 ≤ u := by positivity
  have hu_sq : u ^ 2 = c / t ^ 2 := by
    dsimp only [u]; rw [div_pow, Real.sq_sqrt hc.le]
  have h1 := hbd u hu_nn
  rw [hu_sq] at h1
  rw [show -c / t ^ 2 = -(c / t ^ 2) by ring]
  have h2 : (Real.sqrt c / t) ^ k = (Real.sqrt c) ^ k / t ^ k := div_pow _ _ _
  rw [h2] at h1
  have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ t ^ k / (Real.sqrt c) ^ k)
  have hsc : (Real.sqrt c) ^ k ≠ 0 := pow_ne_zero k (Real.sqrt_pos.mpr hc).ne'
  have htk : t ^ k ≠ 0 := pow_ne_zero k ht.ne'
  have hlhs : t ^ k / (Real.sqrt c) ^ k * ((Real.sqrt c) ^ k / t ^ k * Real.exp (-(c / t ^ 2))) =
      Real.exp (-(c / t ^ 2)) := by field_simp [hsc, htk]
  rw [hlhs] at hmul
  linarith [show t ^ k / (Real.sqrt c) ^ k * C₀ = C₀ / (Real.sqrt c) ^ k * t ^ k by ring]

/-- Exact integral representation `e^{-a} - e^{-b} = (b - a) ∫_0^1 e^{-((1 - θ) a + θ b)} dθ`. -/
theorem cexp_sub_cexp_eq_integral (a b : ℂ) :
    Complex.exp (-a) - Complex.exp (-b) =
      (b - a) * ∫ θ in (0 : ℝ)..1, Complex.exp (-((1 - (θ : ℂ)) * a + (θ : ℂ) * b)) := by
  let f : ℝ → ℂ := fun θ => Complex.exp (-((1 - (θ : ℂ)) * a + (θ : ℂ) * b))
  have hf_d : ∀ θ : ℝ, HasDerivAt f (-(b - a) * f θ) θ := fun θ => by
    have hlin : HasDerivAt (fun r : ℝ => -((1 - (r : ℂ)) * a + (r : ℂ) * b)) (-(b - a)) θ := by
      have h1 : HasDerivAt (fun r : ℝ => (1 - (r : ℂ)) * a) (-a) θ := by
        have ha1 := ((Complex.ofRealCLM.hasDerivAt (x := θ)).neg.const_add (1 : ℂ)).mul_const a
        refine (ha1.congr_of_eventuallyEq (Eventually.of_forall fun r => by simp only [Pi.neg_apply, Complex.ofRealCLM_apply]; ring)).congr_deriv (by simp)
      have h2 : HasDerivAt (fun r : ℝ => (r : ℂ) * b) b θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const b
      exact ((h1.fun_add h2).neg).congr_deriv (by ring)
    exact (hlin.cexp).congr_deriv (by dsimp only [f]; ring)
  have hf_cont : Continuous f := by dsimp only [f]; fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hf_d θ)
    ((continuous_const.mul hf_cont).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at hftc
  have hf0 : f 0 = Complex.exp (-a) := by simp [f]
  have hf1 : f 1 = Complex.exp (-b) := by simp [f]
  rw [hf0, hf1] at hftc
  linear_combination hftc

/-- Exact `C^2` derivative bounds for `u ↦ Complex.exp (-q u)` at `u = 0`. -/
theorem iteratedFDeriv_two_cexp_neg_bound {q : V n → ℂ} (hq : ContDiffAt ℝ ∞ q 0)
    {D₁ D₂ R : ℝ} (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (h1 : ‖fderiv ℝ q 0‖ ≤ D₁) (h2 : ‖iteratedFDeriv ℝ 2 q 0‖ ≤ D₂) (hre : R ≤ (q 0).re) :
    ‖Complex.exp (-q 0)‖ ≤ Real.exp (-R) ∧
    ‖fderiv ℝ (fun u => Complex.exp (-q u)) 0‖ ≤ D₁ * Real.exp (-R) ∧
    ‖iteratedFDeriv ℝ 2 (fun u => Complex.exp (-q u)) 0‖ ≤ (D₂ + D₁ ^ 2) * Real.exp (-R) := by
  have hexp0 : ‖Complex.exp (-q 0)‖ ≤ Real.exp (-R) := by
    rw [Complex.norm_exp, Complex.neg_re]; exact Real.exp_le_exp.mpr (by linarith)
  have hfd_eq : (fun u : V n => fderiv ℝ (fun z => Complex.exp (-q z)) u) =ᶠ[𝓝 (0 : V n)]
      fun u => (-Complex.exp (-q u)) • fderiv ℝ q u := by
    have hopen := (hq.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).eventually (by simp)
    filter_upwards [hopen] with u hu
    have hd := ((hu.differentiableAt (by norm_num)).hasFDerivAt.neg).cexp
    change fderiv ℝ (fun x => Complex.exp ((-q) x)) u = _
    rw [hd.fderiv]
    ext v; simp [smul_eq_mul]
  have hfd0 : ‖fderiv ℝ (fun u => Complex.exp (-q u)) 0‖ ≤ D₁ * Real.exp (-R) := by
    rw [hfd_eq.eq_of_nhds, norm_smul, norm_neg]
    calc ‖Complex.exp (-q 0)‖ * ‖fderiv ℝ q 0‖
        ≤ Real.exp (-R) * D₁ := mul_le_mul hexp0 h1 (norm_nonneg _) (Real.exp_pos _).le
      _ = D₁ * Real.exp (-R) := mul_comm _ _
  refine ⟨hexp0, hfd0, ?_⟩
  have h2_rew : ‖iteratedFDeriv ℝ 2 (fun u => Complex.exp (-q u)) 0‖ =
      ‖fderiv ℝ (fderiv ℝ (fun u => Complex.exp (-q u))) 0‖ := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
  rw [h2_rew, hfd_eq.fderiv_eq]
  have hd_e : HasFDerivAt (fun u : V n => -Complex.exp (-q u))
      ((Complex.exp (-q 0)) • fderiv ℝ q 0) 0 := by
    have h1 := ((hq.differentiableAt (by simp)).hasFDerivAt.neg).cexp.neg
    refine h1.congr_fderiv ?_
    ext v; simp [smul_eq_mul]
  have hd_q : HasFDerivAt (fderiv ℝ q) (fderiv ℝ (fderiv ℝ q) 0) 0 :=
    ((hq.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  have hsm := hd_e.smul hd_q
  change ‖fderiv ℝ ((fun u => -Complex.exp (-q u)) • fderiv ℝ q) 0‖ ≤ _
  rw [hsm.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  change ‖(-Complex.exp (-q 0)) • (fderiv ℝ (fderiv ℝ q) 0 v) +
      ((Complex.exp (-q 0) * fderiv ℝ q 0 v) • fderiv ℝ q 0)‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  have ht1 : ‖(-Complex.exp (-q 0)) • (fderiv ℝ (fderiv ℝ q) 0 v)‖ ≤ D₂ * Real.exp (-R) * ‖v‖ := by
    rw [norm_smul, norm_neg]
    have h2' : ‖fderiv ℝ (fderiv ℝ q) 0‖ ≤ D₂ := by
      rwa [show ‖fderiv ℝ (fderiv ℝ q) 0‖ = ‖iteratedFDeriv ℝ 2 q 0‖ by
        rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]]
    have hv := ((fderiv ℝ (fderiv ℝ q) 0).le_opNorm v).trans (mul_le_mul_of_nonneg_right h2' (norm_nonneg v))
    calc ‖Complex.exp (-q 0)‖ * ‖fderiv ℝ (fderiv ℝ q) 0 v‖
        ≤ Real.exp (-R) * (D₂ * ‖v‖) := mul_le_mul hexp0 hv (norm_nonneg _) (Real.exp_pos _).le
      _ = D₂ * Real.exp (-R) * ‖v‖ := by ring
  have ht2 : ‖(Complex.exp (-q 0) * fderiv ℝ q 0 v) • fderiv ℝ q 0‖ ≤ D₁ ^ 2 * Real.exp (-R) * ‖v‖ := by
    rw [norm_smul, norm_mul]
    have hv := ((fderiv ℝ q 0).le_opNorm v).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg v))
    calc ‖Complex.exp (-q 0)‖ * ‖fderiv ℝ q 0 v‖ * ‖fderiv ℝ q 0‖
        ≤ (Real.exp (-R) * (D₁ * ‖v‖)) * D₁ :=
          mul_le_mul (mul_le_mul hexp0 hv (norm_nonneg _) (Real.exp_pos _).le) h1 (norm_nonneg _) (by positivity)
      _ = D₁ ^ 2 * Real.exp (-R) * ‖v‖ := by ring
  linarith

/-- Product `C^2` derivative bounds for `u ↦ f u * g u` at `u = 0`. -/
theorem iteratedFDeriv_two_mul_bound {f g : V n → ℂ} (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0)
    {F₀ F₁ F₂ G₀ G₁ G₂ : ℝ} (hF₀ : 0 ≤ F₀) (hF₁ : 0 ≤ F₁) (_hF₂ : 0 ≤ F₂)
    (hG₀ : 0 ≤ G₀) (hG₁ : 0 ≤ G₁) (_hG₂ : 0 ≤ G₂)
    (hf0 : ‖f 0‖ ≤ F₀) (hf1 : ‖fderiv ℝ f 0‖ ≤ F₁) (hf2 : ‖iteratedFDeriv ℝ 2 f 0‖ ≤ F₂)
    (hg0 : ‖g 0‖ ≤ G₀) (hg1 : ‖fderiv ℝ g 0‖ ≤ G₁) (hg2 : ‖iteratedFDeriv ℝ 2 g 0‖ ≤ G₂) :
    ‖f 0 * g 0‖ ≤ F₀ * G₀ ∧
    ‖fderiv ℝ (fun u => f u * g u) 0‖ ≤ F₁ * G₀ + F₀ * G₁ ∧
    ‖iteratedFDeriv ℝ 2 (fun u => f u * g u) 0‖ ≤ F₂ * G₀ + 2 * F₁ * G₁ + F₀ * G₂ := by
  have hm0 : ‖f 0 * g 0‖ ≤ F₀ * G₀ := by
    rw [norm_mul]; exact mul_le_mul hf0 hg0 (norm_nonneg _) hF₀
  have hfd_eq : (fun u : V n => fderiv ℝ (fun z => f z * g z) u) =ᶠ[𝓝 (0 : V n)]
      fun u => f u • fderiv ℝ g u + g u • fderiv ℝ f u := by
    have h1 := (hf.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).eventually (by simp)
    have h2 := (hg.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).eventually (by simp)
    filter_upwards [h1, h2] with u hfu hgu
    have hd := (hfu.differentiableAt (by norm_num)).hasFDerivAt.mul (hgu.differentiableAt (by norm_num)).hasFDerivAt
    change fderiv ℝ (f * g) u = _; rw [hd.fderiv]
  have hm1 : ‖fderiv ℝ (fun u => f u * g u) 0‖ ≤ F₁ * G₀ + F₀ * G₁ := by
    rw [hfd_eq.eq_of_nhds]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    have h1 := mul_le_mul hf0 hg1 (norm_nonneg _) hF₀
    have h2 := mul_le_mul hg0 hf1 (norm_nonneg _) hG₀
    linarith
  refine ⟨hm0, hm1, ?_⟩
  rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, hfd_eq.fderiv_eq]
  have hd_f := (hf.differentiableAt (by simp)).hasFDerivAt
  have hd_g := (hg.differentiableAt (by simp)).hasFDerivAt
  have hd_df := ((hf.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  have hd_dg := ((hg.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  have htot := (hd_f.smul hd_dg).add (hd_g.smul hd_df)
  change ‖fderiv ℝ ((f • fderiv ℝ g) + (g • fderiv ℝ f)) 0‖ ≤ _
  rw [htot.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  change ‖(f 0 • fderiv ℝ (fderiv ℝ g) 0 v + fderiv ℝ f 0 v • fderiv ℝ g 0) +
      (g 0 • fderiv ℝ (fderiv ℝ f) 0 v + fderiv ℝ g 0 v • fderiv ℝ f 0)‖ ≤ _
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
  have hf2' : ‖fderiv ℝ (fderiv ℝ f) 0‖ ≤ F₂ := by
    rwa [show ‖fderiv ℝ (fderiv ℝ f) 0‖ = ‖iteratedFDeriv ℝ 2 f 0‖ by
      rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]]
  have hg2' : ‖fderiv ℝ (fderiv ℝ g) 0‖ ≤ G₂ := by
    rwa [show ‖fderiv ℝ (fderiv ℝ g) 0‖ = ‖iteratedFDeriv ℝ 2 g 0‖ by
      rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]]
  have t1 : ‖f 0 • fderiv ℝ (fderiv ℝ g) 0 v‖ ≤ F₀ * G₂ * ‖v‖ := by
    rw [norm_smul]
    have hv := ((fderiv ℝ (fderiv ℝ g) 0).le_opNorm v).trans (mul_le_mul_of_nonneg_right hg2' (norm_nonneg v))
    calc ‖f 0‖ * ‖fderiv ℝ (fderiv ℝ g) 0 v‖ ≤ F₀ * (G₂ * ‖v‖) := mul_le_mul hf0 hv (norm_nonneg _) hF₀
      _ = F₀ * G₂ * ‖v‖ := by ring
  have t2 : ‖fderiv ℝ f 0 v • fderiv ℝ g 0‖ ≤ F₁ * G₁ * ‖v‖ := by
    rw [norm_smul]
    have hv := ((fderiv ℝ f 0).le_opNorm v).trans (mul_le_mul_of_nonneg_right hf1 (norm_nonneg v))
    calc ‖fderiv ℝ f 0 v‖ * ‖fderiv ℝ g 0‖ ≤ (F₁ * ‖v‖) * G₁ := mul_le_mul hv hg1 (norm_nonneg _) (by positivity)
      _ = F₁ * G₁ * ‖v‖ := by ring
  have t3 : ‖g 0 • fderiv ℝ (fderiv ℝ f) 0 v‖ ≤ F₂ * G₀ * ‖v‖ := by
    rw [norm_smul]
    have hv := ((fderiv ℝ (fderiv ℝ f) 0).le_opNorm v).trans (mul_le_mul_of_nonneg_right hf2' (norm_nonneg v))
    calc ‖g 0‖ * ‖fderiv ℝ (fderiv ℝ f) 0 v‖ ≤ G₀ * (F₂ * ‖v‖) := mul_le_mul hg0 hv (norm_nonneg _) hG₀
      _ = F₂ * G₀ * ‖v‖ := by ring
  have t4 : ‖fderiv ℝ g 0 v • fderiv ℝ f 0‖ ≤ F₁ * G₁ * ‖v‖ := by
    rw [norm_smul]
    have hv := ((fderiv ℝ g 0).le_opNorm v).trans (mul_le_mul_of_nonneg_right hg1 (norm_nonneg v))
    calc ‖fderiv ℝ g 0 v‖ * ‖fderiv ℝ f 0‖ ≤ (G₁ * ‖v‖) * F₁ := mul_le_mul hv hf1 (norm_nonneg _) (by positivity)
      _ = F₁ * G₁ * ‖v‖ := by ring
  linarith

/-- Integrability of the Euclidean Gaussian `z ↦ exp(-c ‖z‖² / L²)` on `V d`. -/
theorem integrable_exp_neg_norm_sq_div (d : ℕ) {c L : ℝ} (hc : 0 < c) (hL : 0 < L) :
    Integrable (fun z : V d => Real.exp (-c * ‖z‖ ^ 2 / L ^ 2)) := by
  let a : ℝ := Real.sqrt c / L
  have ha : a ≠ 0 := div_ne_zero (Real.sqrt_pos.mpr hc).ne' hL.ne'
  have h1 : Integrable (fun z : V d => Real.pi ^ ((d : ℝ) / 2) * gauss (a • z) ^ 2) :=
    ((integrable_gauss_sq d).comp_smul ha).const_mul _
  refine h1.congr (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [gauss_sq_eq, ← mul_assoc, ← Real.rpow_add Real.pi_pos,
    show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul,
    norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
  congr 1
  dsimp only [a]; rw [div_pow, Real.sq_sqrt hc.le]; ring

/-- Exact `L¹` integral of the Gaussian `z ↦ exp(-c ‖z‖² / L²)` over `V d`:
`∫ z : V d, exp(-c ‖z‖² / L²) = (π / c)^{d/2} * L^d` for `c > 0, L > 0`. -/
theorem integral_exp_neg_norm_sq_div (d : ℕ) {c L : ℝ} (hc : 0 < c) (hL : 0 < L) :
    (∫ z : V d, Real.exp (-c * ‖z‖ ^ 2 / L ^ 2)) = (Real.pi / c) ^ ((d : ℝ) / 2) * L ^ d := by
  have heq : (fun z : V d => Real.exp (-c * ‖z‖ ^ 2 / L ^ 2)) =
      fun z => Real.exp (-(c / L ^ 2) * ‖z‖ ^ 2) := by
    ext z; congr 1; ring
  rw [heq]
  have h1 : (∫ z : V d, Real.exp (-(c / L ^ 2) * ‖z‖ ^ 2)) =
      (Real.pi / (c / L ^ 2)) ^ ((d : ℝ) / 2) := by
    have hcomp := GaussianFourier.integral_cexp_neg_mul_sq_norm (V := V d) (b := ((c / L ^ 2 : ℝ) : ℂ))
      (by rw [Complex.ofReal_re]; positivity)
    have hre := congrArg Complex.re hcomp
    have hfun : (fun x : V d => Complex.exp (-((c / L ^ 2 : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2)) =
        fun x => ((Real.exp (-(c / L ^ 2) * ‖x‖ ^ 2) : ℝ) : ℂ) := by
      ext x; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    have hint_r : Integrable (fun x : V d => Real.exp (-(c / L ^ 2) * ‖x‖ ^ 2)) := by
      refine (integrable_exp_neg_norm_sq_div d hc hL).congr (Eventually.of_forall fun x => ?_)
      dsimp only; congr 1; ring
    have hlhs : (∫ x : V d, Complex.exp (-((c / L ^ 2 : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2)).re =
        ∫ x : V d, Real.exp (-(c / L ^ 2) * ‖x‖ ^ 2) := by
      rw [hfun]
      have hcomm := Complex.reCLM.integral_comp_comm (Complex.ofRealCLM.integrable_comp hint_r)
      have h2 := hcomm.symm
      simp only [Complex.reCLM_apply, Complex.ofRealCLM_apply, Complex.ofReal_re] at h2
      exact h2
    rw [hlhs] at hre
    rw [hre, finrank_euclideanSpace_fin]
    have hdiv : ((Real.pi : ℂ) / ((c / L ^ 2 : ℝ) : ℂ)) = (((Real.pi / (c / L ^ 2) : ℝ) : ℂ)) := by push_cast; rfl
    rw [hdiv, show ((d : ℂ) / 2) = (((d : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by positivity), Complex.ofReal_re]
  rw [h1, div_div_eq_mul_div, mul_comm Real.pi (L ^ 2), mul_div_assoc,
    Real.mul_rpow (sq_nonneg L) (by positivity), ← Real.rpow_natCast L 2,
    ← Real.rpow_mul hL.le, show ((2 : ℕ) : ℝ) * ((d : ℝ) / 2) = (d : ℝ) by push_cast; ring,
    Real.rpow_natCast, mul_comm]

/-- **Reflected Point Lower Distance Bound**: for `x ∈ Ω` with `sd Ω x ≤ G.r₁ / 2` and any
`y ∈ closure Ω` with `‖y - x‖ ≤ G.r₁ / 2`, we have `sd Ω x / 2 ≤ ‖y - reflectPt Ω x‖`. -/
theorem reflectPt_dist_ge_half_sd {Ω D : Set (V (n + 1))} (hΩ : Domain Ω) (G : HeatGeom Ω D)
    {x y : V (n + 1)} (hx : x ∈ Ω) (hsd_le : sd Ω x ≤ G.r₁ / 2)
    (hy : y ∈ closure Ω) (hxy : ‖y - x‖ ≤ G.r₁ / 2) :
    sd Ω x / 2 ≤ ‖y - reflectPt Ω x‖ := by
  have hsd_pos : 0 < sd Ω x := (sd_positive hΩ.2.2.1 (Collar.exterior_nonempty hΩ)).mpr hx
  have hsd_rc : |sd Ω x| ≤ G.r_c := by rw [abs_of_pos hsd_pos]; linarith [G.hr₁_rc]
  have hret_fr : retract Ω x ∈ frontier Ω := (G.hcol x hsd_rc).2.2
  have hnx : ‖normal Ω x‖ = 1 := (G.hcol x hsd_rc).2.1
  have hnorm_ret : normal Ω (retract Ω x) = normal Ω x := normal_retract_eq_of_collar hΩ G.hcol hsd_rc
  obtain ⟨ch, hchr, hchB⟩ := G.hatlas (retract Ω x) hret_fr
  have hy_ret : ‖y - retract Ω x‖ ≤ G.r₁ := by
    have h1 : y - retract Ω x = (y - x) - sd Ω x • normal Ω x := by unfold retract; module
    rw [h1]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, hnx, mul_one, Real.norm_of_nonneg hsd_pos.le]; linarith
  have hy_r0 : ‖y - retract Ω x‖ < ch.r := by rw [hchr]; linarith [G.hr₁_r0, G.hr₁]
  let q : V (n + 1) := ch.Q (y - retract Ω x)
  have hq_norm : ‖q‖ = ‖y - retract Ω x‖ := ch.Q.norm_map _
  let u : V n := projLastCLM n q
  let t : ℝ := q (Fin.last n)
  have hu_le : ‖u‖ ≤ ‖y - retract Ω x‖ := by rw [← hq_norm]; exact norm_projLastCLM_le n q
  have hq_eq : insertV (Fin.last n) u t = q := by
    ext k
    rcases Fin.eq_self_or_eq_succAbove (Fin.last n) k with rfl | ⟨j, rfl⟩
    · simp [insertV_apply_self, t]
    · rw [insertV_apply_succAbove]; simp [u, projLastCLM, projV]
  have ht_ge : ch.φ u ≤ t := by
    by_contra hlt
    have hlt' : t < ch.φ u := not_le.mp hlt
    have hopen : ∀ᶠ w : V (n + 1) in 𝓝 y, w ∉ Ω := by
      have hcont : ContinuousAt (fun w : V (n + 1) =>
          ch.Q (w - retract Ω x) (Fin.last n) - ch.φ (projLastCLM n (ch.Q (w - retract Ω x)))) y := by
        have hq_c : Continuous (fun w : V (n + 1) => ch.Q (w - retract Ω x)) :=
          ch.Q.continuous.comp (continuous_id.sub continuous_const)
        exact ((PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).comp hq_c).continuousAt.sub
          ((ch.hφ_smooth.continuous.comp ((projLastCLM n).continuous.comp hq_c)).continuousAt)
      have hlt_w : ∀ᶠ w : V (n + 1) in 𝓝 y,
          ch.Q (w - retract Ω x) (Fin.last n) - ch.φ (projLastCLM n (ch.Q (w - retract Ω x))) < 0 :=
        hcont.eventually (gt_mem_nhds (by change t - ch.φ u < 0; linarith))
      have hdist_w : ∀ᶠ w : V (n + 1) in 𝓝 y, ‖w - retract Ω x‖ < ch.r :=
        ((continuous_id.sub continuous_const).norm.continuousAt).eventually (gt_mem_nhds hy_r0)
      filter_upwards [hlt_w, hdist_w] with w hw1 hw2 hwΩ
      let qw := ch.Q (w - retract Ω x)
      let uw := projLastCLM n qw
      let tw := qw (Fin.last n)
      have huw : uw ∈ ball (0 : V n) ch.r := by
        rw [mem_ball, dist_zero_right]
        exact (norm_projLastCLM_le n qw).trans_lt (by rwa [ch.Q.norm_map])
      have htw : tw ∈ Ioo (-ch.r) ch.r := by
        have habs : |tw| ≤ ‖qw‖ := by simpa [tw, Real.norm_eq_abs] using PiLp.norm_apply_le qw (Fin.last n)
        exact abs_lt.mp (habs.trans_lt (by rwa [ch.Q.norm_map]))
      have hqw_eq : retract Ω x + ch.Q.symm (insertV (Fin.last n) uw tw) = w := by
        have h1 : insertV (Fin.last n) uw tw = qw := by
          ext k
          rcases Fin.eq_self_or_eq_succAbove (Fin.last n) k with rfl | ⟨j, rfl⟩
          · simp [insertV_apply_self, tw]
          · rw [insertV_apply_succAbove]; simp [uw, projLastCLM, projV]
        rw [h1]; simp [qw]
      have hgt := (ch.hmem_Ω uw huw tw htw).mp (hqw_eq.symm ▸ hwΩ)
      linarith
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hopen
    obtain ⟨w, hwΩ, hwy⟩ := Metric.mem_closure_iff.mp hy r hr
    exact hball (by rwa [mem_ball, dist_comm]) hwΩ
  have hQ_ref : ch.Q (y - reflectPt Ω x) = insertV (Fin.last n) u (t + sd Ω x) := by
    have hsub : y - reflectPt Ω x = (y - retract Ω x) + sd Ω x • (-normal Ω (retract Ω x)) := by
      rw [hnorm_ret]; unfold reflectPt retract; module
    have hq_eq' : ch.Q (y - retract Ω x) = insertV (Fin.last n) u t := hq_eq.symm
    rw [hsub, map_add, map_smul, ch.hQ_normal, hq_eq']
    ext k
    rcases Fin.eq_self_or_eq_succAbove (Fin.last n) k with rfl | ⟨j, rfl⟩
    · simp [insertV_apply_self, axis, EuclideanSpace.single]
    · rw [PiLp.add_apply, PiLp.smul_apply, insertV_apply_succAbove, insertV_apply_succAbove]
      simp [axis, EuclideanSpace.single]
  have hnorm_sq : ‖y - reflectPt Ω x‖ ^ 2 = ‖u‖ ^ 2 + (t + sd Ω x) ^ 2 := by
    rw [← ch.Q.norm_map, hQ_ref, norm_sq_insertV]
  have hφ_bound : |ch.φ u| ≤ (1 / 4 : ℝ) * ‖u‖ := by
    have hlip : ∀ v : V n, ‖fderiv ℝ ch.φ v‖ ≤ G.B 2 * ‖v‖ := fun v => by
      have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (fun z _ => (ch.hφ_smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z)
        (fun z _ => by rw [show ‖fderiv ℝ (fderiv ℝ ch.φ) z‖ = ‖iteratedFDeriv ℝ 2 ch.φ z‖ by
          rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]]; exact hchB 2 z)
        convex_univ (mem_univ (0 : V n)) (mem_univ v)
      simpa [ch.hφ_deriv] using hmv
    have hquad : |ch.φ u| ≤ G.B 2 * ‖u‖ ^ 2 := by
      have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (f := ch.φ) (C := G.B 2 * ‖u‖)
        (fun z _ => ch.hφ_smooth.differentiable (by simp) z)
        (fun z hz => (hlip z).trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) (G.hB_nn 2)))
        (convex_closedBall (0 : V n) ‖u‖) (mem_closedBall_self (norm_nonneg u)) (by rw [mem_closedBall_zero_iff])
      rw [ch.hφ_zero, sub_zero, Real.norm_eq_abs, sub_zero] at hmv
      linarith [show G.B 2 * ‖u‖ * ‖u‖ = G.B 2 * ‖u‖ ^ 2 by ring]
    have hu_r1 : ‖u‖ ≤ G.r₁ := hu_le.trans hy_ret
    have hB2_u : G.B 2 * ‖u‖ ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_left hu_r1 (G.hB_nn 2)).trans G.hr₁_B2
    calc |ch.φ u| ≤ G.B 2 * ‖u‖ ^ 2 := hquad
      _ = (G.B 2 * ‖u‖) * ‖u‖ := by ring
      _ ≤ (1 / 4) * ‖u‖ := mul_le_mul_of_nonneg_right hB2_u (norm_nonneg u)
  have hsq_ge : (sd Ω x / 2) ^ 2 ≤ ‖y - reflectPt Ω x‖ ^ 2 := by
    rw [hnorm_sq]
    by_cases ht_ge2 : -(sd Ω x / 2) ≤ t
    · nlinarith [sq_nonneg ‖u‖]
    · have hlt2 : ch.φ u < -(sd Ω x / 2) := lt_of_le_of_lt ht_ge (not_le.mp ht_ge2)
      have habs_ge : sd Ω x / 2 ≤ |ch.φ u| := by rw [abs_of_neg (by linarith)]; linarith
      have hu_ge : 2 * sd Ω x ≤ ‖u‖ := by linarith
      nlinarith [sq_nonneg (t + sd Ω x)]
  exact le_of_sq_le_sq hsq_ge (norm_nonneg _)

/-- Scaled norm identity for `cGauss d ((s : ℂ) * α') z` in terms of `L = gaussLen α'`. -/
theorem norm_cGauss_scaled (d : ℕ) {α' : ℂ} (hα : 0 < α'.re) {s : ℝ} (hs : 0 < s) (z : V d) :
    ‖cGauss d ((s : ℂ) * α') z‖ =
      (4 * Real.pi * (s * ‖α'‖)) ^ (-(d : ℝ) / 2) * Real.exp (-(‖z‖ ^ 2) / (4 * s * gaussLen α' ^ 2)) := by
  have hα0 : α' ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hα; linarith
  have hsα_re : 0 < ((s : ℂ) * α').re := by
    have : ((s : ℂ) * α').re = s * α'.re := by simp
    rw [this]; positivity
  have hL_sq : gaussLen α' ^ 2 = ‖α'‖ ^ 2 / α'.re := by
    unfold gaussLen; rw [div_pow, Real.sq_sqrt hα.le]
  rw [norm_cGauss d hsα_re z, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
  congr 2
  have hre : ((s : ℂ) * α').re = s * α'.re := by simp
  rw [hre, mul_pow, hL_sq]
  field_simp [hs.ne', hα.ne', (norm_pos_iff.mpr hα0).ne']

private theorem tendsto_const_mul_nhdsGT_zero (C : ℝ) :
    Tendsto (fun s : ℝ => C * s) (𝓝[>] 0) (𝓝 0) := by
  simpa [mul_zero] using (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0)).const_mul C

private theorem heatParam_tendsto_delta_ref {Ω D : Set (V (n + 1))} (hΩ : Domain Ω)
    (G : HeatGeom Ω D) {α' : ℂ} (hα : 0 < α'.re) {x : V (n + 1)} (hx : x ∈ Ω)
    {φ : Func (n + 1)} (hφ : Continuous φ) :
    Tendsto (fun s : ℝ => ∫ y, ((colBump G (sd Ω x) * locBump G (y - x) * partSign D (retract Ω x) : ℝ) : ℂ) *
      cGauss (n + 1) ((s : ℂ) * α') (y - reflectPt Ω x) * conj (φ y) ∂dx Ω) (𝓝[>] 0) (𝓝 0) := by
  have := finite_dx hΩ.2.2.2.1
  have hsd_pos : 0 < sd Ω x := (sd_positive hΩ.2.2.1 (Collar.exterior_nonempty hΩ)).mpr hx
  have hα0 : α' ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hα; linarith
  have hα_norm : 0 < ‖α'‖ := norm_pos_iff.mpr hα0
  let L : ℝ := gaussLen α'
  have hL_pos : 0 < L := gaussLen_pos hα
  obtain ⟨Mφ₀, hMφ₀⟩ := hΩ.2.2.2.1.isCompact_closure.exists_bound_of_continuousOn hφ.continuousOn
  let Mφ : ℝ := max Mφ₀ 1
  have hMφ_pos : 0 < Mφ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let V_Ω : ℝ := (dx Ω).real univ
  obtain ⟨C_e, hC_e, hexp_bd⟩ := exp_neg_div_sq_le_pow (n + 3) (show 0 < (sd Ω x / 2) ^ 2 / (4 * L ^ 2) by positivity)
  have hbound : ∀ s : ℝ, 0 < s →
      ‖∫ y, ((colBump G (sd Ω x) * locBump G (y - x) * partSign D (retract Ω x) : ℝ) : ℂ) *
        cGauss (n + 1) ((s : ℂ) * α') (y - reflectPt Ω x) * conj (φ y) ∂dx Ω‖ ≤
      V_Ω * Mφ * (4 * Real.pi * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e * s := fun s hs => by
    by_cases hsd_le : sd Ω x ≤ G.r₁ / 2
    · have hpt : ∀ y ∈ Ω, ‖((colBump G (sd Ω x) * locBump G (y - x) * partSign D (retract Ω x) : ℝ) : ℂ) *
          cGauss (n + 1) ((s : ℂ) * α') (y - reflectPt Ω x) * conj (φ y)‖ ≤
          Mφ * (4 * Real.pi * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e * s := fun y hy => by
        by_cases hloc : ‖y - x‖ ≤ G.r₁ / 2
        · have hdist := reflectPt_dist_ge_half_sd hΩ G hx hsd_le (subset_closure hy) hloc
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul]
          have hc1 : |colBump G (sd Ω x)| ≤ 1 := by rw [abs_of_nonneg (colBump G).nonneg]; exact (colBump G).le_one
          have hc2 : |locBump G (y - x)| ≤ 1 := by rw [abs_of_nonneg (locBump G).nonneg]; exact (locBump G).le_one
          have hc3 : |partSign D (retract Ω x)| ≤ 1 := by unfold partSign; split_ifs <;> norm_num
          have hcoef : |colBump G (sd Ω x)| * |locBump G (y - x)| * |partSign D (retract Ω x)| ≤ 1 := by
            have h12 : |colBump G (sd Ω x)| * |locBump G (y - x)| ≤ 1 :=
              (mul_le_mul hc1 hc2 (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
            exact (mul_le_mul h12 hc3 (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
          have hφy : ‖conj (φ y)‖ ≤ Mφ := by
            rw [Complex.norm_conj]; exact (hMφ₀ y (subset_closure hy)).trans (le_max_left _ _)
          rw [norm_cGauss_scaled (n + 1) hα hs (y - reflectPt Ω x)]
          have hexp1 : Real.exp (-(‖y - reflectPt Ω x‖ ^ 2) / (4 * s * L ^ 2)) ≤
              Real.exp (-((sd Ω x / 2) ^ 2 / (4 * L ^ 2)) / (Real.sqrt s) ^ 2) := by
            refine Real.exp_le_exp.mpr ?_
            rw [Real.sq_sqrt hs.le,
              show -((sd Ω x / 2) ^ 2 / (4 * L ^ 2)) / s = -((sd Ω x / 2) ^ 2) / (4 * s * L ^ 2) by ring,
              neg_div, neg_div, neg_le_neg_iff]
            exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hdist 2) (by positivity)
          have hexp2 := hexp_bd (Real.sqrt s) (Real.sqrt_pos.mpr hs)
          have hpow_split : (4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) * (Real.sqrt s) ^ (n + 3) =
              (4 * Real.pi * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) * s := by
            rw [show 4 * Real.pi * (s * ‖α'‖) = s * (4 * Real.pi * ‖α'‖) by ring,
              Real.mul_rpow hs.le (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_natCast,
              ← Real.rpow_mul hs.le]
            calc s ^ (-((n + 1 : ℕ) : ℝ) / 2) * (4 * Real.pi * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
                  s ^ ((1 / 2 : ℝ) * ((n + 3 : ℕ) : ℝ))
                = (4 * Real.pi * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
                  (s ^ (-((n + 1 : ℕ) : ℝ) / 2) * s ^ ((1 / 2 : ℝ) * ((n + 3 : ℕ) : ℝ))) := by ring
              _ = (4 * Real.pi * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) * s := by
                  rw [← Real.rpow_add hs, show -((n + 1 : ℕ) : ℝ) / 2 + (1 / 2 : ℝ) * ((n + 3 : ℕ) : ℝ) = 1 by push_cast; ring,
                    Real.rpow_one]
          have hg_bd : (4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
              Real.exp (-(‖y - reflectPt Ω x‖ ^ 2) / (4 * s * L ^ 2)) ≤
              (4 * Real.pi * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e * s := by
            calc (4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
                  Real.exp (-(‖y - reflectPt Ω x‖ ^ 2) / (4 * s * L ^ 2))
                ≤ (4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) * (C_e * (Real.sqrt s) ^ (n + 3)) :=
                  mul_le_mul_of_nonneg_left (hexp1.trans hexp2) (by positivity)
              _ = C_e * ((4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) * (Real.sqrt s) ^ (n + 3)) := by ring
              _ = (4 * Real.pi * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e * s := by rw [hpow_split]; ring
          calc |colBump G (sd Ω x)| * |locBump G (y - x)| * |partSign D (retract Ω x)| *
                ((4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
                  Real.exp (-(‖y - reflectPt Ω x‖ ^ 2) / (4 * s * L ^ 2))) * ‖conj (φ y)‖
              ≤ 1 * ((4 * Real.pi * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e * s) * Mφ :=
                mul_le_mul (mul_le_mul hcoef hg_bd (by positivity) zero_le_one) hφy (norm_nonneg _) (by positivity)
            _ = Mφ * (4 * Real.pi * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e * s := by ring
        · have hb0 : locBump G (y - x) = 0 :=
            (locBump G).zero_of_le_dist (by rw [dist_zero_right]; dsimp [locBump]; exact (not_le.mp hloc).le)
          simp [hb0]; positivity
      have hint : Integrable (fun y => ‖((colBump G (sd Ω x) * locBump G (y - x) * partSign D (retract Ω x) : ℝ) : ℂ) *
          cGauss (n + 1) ((s : ℂ) * α') (y - reflectPt Ω x) * conj (φ y)‖) (dx Ω) := by
        have hc : Continuous (fun y : V (n + 1) => ((colBump G (sd Ω x) * locBump G (y - x) * partSign D (retract Ω x) : ℝ) : ℂ) *
            cGauss (n + 1) ((s : ℂ) * α') (y - reflectPt Ω x) * conj (φ y)) :=
          ((Complex.continuous_ofReal.comp ((continuous_const.mul ((locBump G).continuous.comp (continuous_id.sub continuous_const))).mul continuous_const)).mul
            ((cGauss_contDiff (n + 1) _).continuous.comp (continuous_id.sub continuous_const))).mul
            (continuous_star.comp hφ)
        exact ((bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 hc).integrable (by norm_num)).norm
      calc ‖∫ y, ((colBump G (sd Ω x) * locBump G (y - x) * partSign D (retract Ω x) : ℝ) : ℂ) *
              cGauss (n + 1) ((s : ℂ) * α') (y - reflectPt Ω x) * conj (φ y) ∂dx Ω‖
          ≤ ∫ y, ‖((colBump G (sd Ω x) * locBump G (y - x) * partSign D (retract Ω x) : ℝ) : ℂ) *
              cGauss (n + 1) ((s : ℂ) * α') (y - reflectPt Ω x) * conj (φ y)‖ ∂dx Ω :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _y, Mφ * (4 * Real.pi * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e * s ∂dx Ω :=
            integral_mono_ae hint (integrable_const _) ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono hpt)
        _ = V_Ω * Mφ * (4 * Real.pi * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e * s := by
            rw [integral_const, smul_eq_mul]; ring
    · have hb0 : colBump G (sd Ω x) = 0 :=
        (colBump G).zero_of_le_dist (by rw [Real.dist_eq, sub_zero, abs_of_pos hsd_pos]; dsimp [colBump]; exact (not_le.mp hsd_le).le)
      simp [hb0]; positivity
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (eventually_nhdsWithin_of_forall fun s hs => hbound s hs)
      (tendsto_const_mul_nhdsGT_zero _))

private theorem heatParam_tendsto_delta_lift {Ω D : Set (V (n + 1))} (hΩ : Domain Ω) (hD : Partition Ω D)
    (G : HeatGeom Ω D) {α' : ℂ} (hα : 0 < α'.re) (hL : gaussLen α' ≤ G.r₁ / 8)
    {x : V (n + 1)} (hx : x ∈ Ω) {φ : Func (n + 1)} (hφ : Continuous φ) :
    Tendsto (fun s : ℝ => ∫ y, heatParamLift G α' s x y * conj (φ y) ∂dx Ω) (𝓝[>] 0) (𝓝 0) := by
  have := finite_dx hΩ.2.2.2.1
  have hsd_pos : 0 < sd Ω x := (sd_positive hΩ.2.2.1 (Collar.exterior_nonempty hΩ)).mpr hx
  have hα0 : α' ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hα; linarith
  have hα_norm : 0 < ‖α'‖ := norm_pos_iff.mpr hα0
  have hr₁_pos : 0 < G.r₁ := G.hr₁
  let L : ℝ := gaussLen α'
  have hL_pos : 0 < L := gaussLen_pos hα
  obtain ⟨Mφ₀, hMφ₀⟩ := hΩ.2.2.2.1.isCompact_closure.exists_bound_of_continuousOn hφ.continuousOn
  let Mφ : ℝ := max Mφ₀ 1
  have hMφ_pos : 0 < Mφ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let V_Ω : ℝ := (dx Ω).real univ
  have hloc_cd : ContDiff ℝ ∞ (locBump G : V (n + 1) → ℝ) := (locBump G).contDiff
  obtain ⟨Mloc₀, hMloc₀⟩ := (isCompact_closedBall (0 : V (n + 1)) G.r₁).exists_bound_of_continuousOn
    (hloc_cd.fderiv_right (m := (0 : ℕ∞ω)) (by simp)).continuous.continuousOn
  let Mloc : ℝ := max Mloc₀ 1
  have hMloc_nn : 0 ≤ Mloc := zero_le_one.trans (le_max_right _ _)
  have hMloc_bd : ∀ z : V (n + 1), ‖fderiv ℝ (locBump G) z‖ ≤ Mloc := fun z => by
    by_cases hz : ‖z‖ ≤ G.r₁
    · exact (hMloc₀ z (by rw [mem_closedBall, dist_zero_right]; exact hz)).trans (le_max_left _ _)
    · have hgt : G.r₁ / 2 < ‖z‖ := by linarith [not_le.mp hz, G.hr₁]
      have hev : (locBump G : V (n + 1) → ℝ) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with w hw
        exact (locBump G).zero_of_le_dist (by rw [dist_zero_right]; dsimp [locBump]; exact hw.le)
      rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]; exact hMloc_nn
  obtain ⟨C_e, hC_e, hexp_bd⟩ := exp_neg_div_sq_le_pow (n + 5) (show 0 < (sd Ω x / 2) ^ 2 / (4 * L ^ 2) by positivity)
  let C_tr : ℝ := 2 * (1 + Mloc + ((n + 1 : ℝ) * (G.r₁ + 1) / (2 * ‖α'‖))) *
    (4 * Real.pi * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e
  have hCtr_nn : 0 ≤ C_tr := by dsimp only [C_tr]; positivity
  have hbound : ∀ s : ℝ, 0 < s → s ≤ 1 →
      ‖∫ y, heatParamLift G α' s x y * conj (φ y) ∂dx Ω‖ ≤ V_Ω * Mφ * (1 + 2 * L) * C_tr * s := fun s hs hs1 => by
    have hsα_ne : (s : ℂ) * α' ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne') hα0
    have hwr : scaleW α' s ≤ G.r_c := scaleW_le_rc G hα hL hs1
    have htr_bd : ∀ y_b ∈ frontier Ω, ‖partTraceVal Ω D (heatParamBase G α' s x) y_b‖ ≤ C_tr * s := fun y_b hy_b => by
      by_cases hdist_gt : G.r₁ / 2 < ‖y_b - x‖
      · have hev0 : heatParamBase G α' s x =ᶠ[𝓝 y_b] fun _ => 0 := by
          have hopen : IsOpen {z : V (n + 1) | G.r₁ / 2 < ‖z - x‖} :=
            isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
          filter_upwards [hopen.mem_nhds hdist_gt] with z hz
          have hb0 : locBump G (z - x) = 0 :=
            (locBump G).zero_of_le_dist (by rw [dist_zero_right]; dsimp [locBump]; exact hz.le)
          simp [heatParamBase, hb0]
        unfold partTraceVal
        split_ifs
        · rw [hev0.eq_of_nhds, norm_zero]; positivity
        · simp [hev0.fderiv_eq]; positivity
      · have hdist_le : ‖y_b - x‖ ≤ G.r₁ / 2 := not_lt.mp hdist_gt
        have hybx_ge : sd Ω x / 2 ≤ ‖y_b - x‖ := by
          have hyc : y_b ∈ Ωᶜ := fun h => hy_b.2 (by rwa [hΩ.2.2.1.interior_eq])
          have h1 : sd Ω x ≤ ‖y_b - x‖ := by
            rw [sd_inside hx, ← dist_eq_norm, dist_comm]; exact infDist_le_dist_of_mem hyc
          linarith
        have hcG_bd : ∀ p : V (n + 1), sd Ω x / 2 ≤ ‖y_b - p‖ → ‖y_b - p‖ ≤ G.r₁ + 1 →
            ‖cGauss (n + 1) ((s : ℂ) * α') (y_b - p)‖ ≤
              (4 * Real.pi * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e * s ^ 2 ∧
            ‖fderiv ℝ (fun z => cGauss (n + 1) ((s : ℂ) * α') (z - p)) y_b (normal Ω y_b)‖ ≤
              ((n + 1 : ℝ) * (G.r₁ + 1) / (2 * ‖α'‖)) *
                (4 * Real.pi * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e * s := fun p hp_lo hp_hi => by
          have hexp1 : Real.exp (-(‖y_b - p‖ ^ 2) / (4 * s * L ^ 2)) ≤
              Real.exp (-((sd Ω x / 2) ^ 2 / (4 * L ^ 2)) / (Real.sqrt s) ^ 2) := by
            refine Real.exp_le_exp.mpr ?_
            rw [Real.sq_sqrt hs.le,
              show -((sd Ω x / 2) ^ 2 / (4 * L ^ 2)) / s = -((sd Ω x / 2) ^ 2) / (4 * s * L ^ 2) by ring,
              neg_div, neg_div, neg_le_neg_iff]
            exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hp_lo 2) (by positivity)
          have hexp2 := hexp_bd (Real.sqrt s) (Real.sqrt_pos.mpr hs)
          have hpow_split : (4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) * (Real.sqrt s) ^ (n + 5) =
              (4 * Real.pi * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) * s ^ 2 := by
            rw [show 4 * Real.pi * (s * ‖α'‖) = s * (4 * Real.pi * ‖α'‖) by ring,
              Real.mul_rpow hs.le (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_natCast,
              ← Real.rpow_mul hs.le]
            calc s ^ (-((n + 1 : ℕ) : ℝ) / 2) * (4 * Real.pi * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
                  s ^ ((1 / 2 : ℝ) * ((n + 5 : ℕ) : ℝ))
                = (4 * Real.pi * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
                  (s ^ (-((n + 1 : ℕ) : ℝ) / 2) * s ^ ((1 / 2 : ℝ) * ((n + 5 : ℕ) : ℝ))) := by ring
              _ = (4 * Real.pi * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) * s ^ 2 := by
                  rw [← Real.rpow_add hs, show -((n + 1 : ℕ) : ℝ) / 2 + (1 / 2 : ℝ) * ((n + 5 : ℕ) : ℝ) = (2 : ℕ) by push_cast; ring,
                    Real.rpow_natCast]
          have hg0 : ‖cGauss (n + 1) ((s : ℂ) * α') (y_b - p)‖ ≤
              (4 * Real.pi * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e * s ^ 2 := by
            rw [norm_cGauss_scaled (n + 1) hα hs (y_b - p)]
            calc (4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) * Real.exp (-(‖y_b - p‖ ^ 2) / (4 * s * L ^ 2))
                ≤ (4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) * (C_e * (Real.sqrt s) ^ (n + 5)) :=
                  mul_le_mul_of_nonneg_left (hexp1.trans hexp2) (by positivity)
              _ = C_e * ((4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) * (Real.sqrt s) ^ (n + 5)) := by ring
              _ = (4 * Real.pi * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e * s ^ 2 := by rw [hpow_split]; ring
          refine ⟨hg0, ?_⟩
          have hdecomp : normal Ω y_b = ∑ i : Fin (n + 1), normal Ω y_b i • axis i := by
            ext k; simp [axis, EuclideanSpace.single, Pi.single_apply]
          have hcomp := ((cGauss_contDiff (n + 1) ((s : ℂ) * α')).differentiable (by simp) (y_b - p)).hasFDerivAt.comp y_b
            ((hasFDerivAt_id y_b).sub_const p)
          change ‖fderiv ℝ (cGauss (n + 1) ((s : ℂ) * α') ∘ fun z => id z - p) y_b (normal Ω y_b)‖ ≤ _
          rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hdecomp, map_sum]
          refine (norm_sum_le _ _).trans ?_
          have hti : ∀ i : Fin (n + 1),
              ‖fderiv ℝ (cGauss (n + 1) ((s : ℂ) * α')) (y_b - p) (normal Ω y_b i • axis i)‖ ≤
                ((G.r₁ + 1) / (2 * ‖α'‖)) * (4 * Real.pi * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e * s := fun i => by
            rw [map_smul, norm_smul, Real.norm_eq_abs]
            change |normal Ω y_b i| * ‖partialAt i (cGauss (n + 1) ((s : ℂ) * α')) (y_b - p)‖ ≤ _
            rw [cGauss_partialAt (n + 1) hsα_ne (y_b - p) i, norm_mul, norm_div, norm_neg,
              Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul, Complex.norm_ofNat,
              Complex.norm_real, Real.norm_of_nonneg hs.le]
            have hni : |normal Ω y_b i| ≤ 1 := by
              have h1 : |normal Ω y_b i| ≤ ‖normal Ω y_b‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (normal Ω y_b) i
              rwa [normal_norm hΩ hy_b] at h1
            have hzi : |(y_b - p) i| ≤ G.r₁ + 1 :=
              (show |(y_b - p) i| ≤ ‖y_b - p‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y_b - p) i).trans hp_hi
            have hdiv_le : |(y_b - p) i| / (2 * (s * ‖α'‖)) ≤ (G.r₁ + 1) / (2 * (s * ‖α'‖)) :=
              div_le_div_of_nonneg_right hzi (by positivity)
            calc |normal Ω y_b i| * (|(y_b - p) i| / (2 * (s * ‖α'‖)) * ‖cGauss (n + 1) ((s : ℂ) * α') (y_b - p)‖)
                ≤ 1 * ((G.r₁ + 1) / (2 * (s * ‖α'‖)) * ((4 * Real.pi * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e * s ^ 2)) :=
                  mul_le_mul hni (mul_le_mul hdiv_le hg0 (norm_nonneg _) (by positivity)) (by positivity) zero_le_one
              _ = ((G.r₁ + 1) / (2 * ‖α'‖)) * (4 * Real.pi * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e * s := by
                  field_simp [hs.ne', hα_norm.ne']
          calc (∑ i : Fin (n + 1), ‖fderiv ℝ (cGauss (n + 1) ((s : ℂ) * α')) (y_b - p) (normal Ω y_b i • axis i)‖)
              ≤ ∑ _i : Fin (n + 1), ((G.r₁ + 1) / (2 * ‖α'‖)) * (4 * Real.pi * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e * s :=
                Finset.sum_le_sum fun i _ => hti i
            _ = ((n + 1 : ℝ) * (G.r₁ + 1) / (2 * ‖α'‖)) * (4 * Real.pi * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e * s := by
                simp [Finset.sum_const, Finset.card_univ]; ring
        have h1 := hcG_bd x hybx_ge (by linarith [G.hr₁])
        have h2_term : ‖((colBump G (sd Ω x) * partSign D (retract Ω x) : ℝ) : ℂ)‖ *
            ‖cGauss (n + 1) ((s : ℂ) * α') (y_b - reflectPt Ω x)‖ ≤
              (4 * Real.pi * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e * s ^ 2 ∧
            ‖((colBump G (sd Ω x) * partSign D (retract Ω x) : ℝ) : ℂ)‖ *
            ‖fderiv ℝ (fun z => cGauss (n + 1) ((s : ℂ) * α') (z - reflectPt Ω x)) y_b (normal Ω y_b)‖ ≤
              ((n + 1 : ℝ) * (G.r₁ + 1) / (2 * ‖α'‖)) *
                (4 * Real.pi * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e * s := by
          by_cases hsd_le : sd Ω x ≤ G.r₁ / 2
          · have href_lo := reflectPt_dist_ge_half_sd hΩ G hx hsd_le (frontier_subset_closure hy_b) hdist_le
            have hsd_rc : |sd Ω x| ≤ G.r_c := by rw [abs_of_pos hsd_pos]; linarith [G.hr₁_rc]
            have href_hi : ‖y_b - reflectPt Ω x‖ ≤ G.r₁ + 1 := by
              have hsub : y_b - reflectPt Ω x = (y_b - x) - (2 * sd Ω x) • normal Ω x := by unfold reflectPt; module
              rw [hsub]
              refine (norm_sub_le _ _).trans ?_
              rw [norm_smul, (G.hcol x hsd_rc).2.1, mul_one, Real.norm_of_nonneg (by positivity)]
              linarith [G.hr₁_one]
            have h2 := hcG_bd (reflectPt Ω x) href_lo href_hi
            have hc_le : ‖((colBump G (sd Ω x) * partSign D (retract Ω x) : ℝ) : ℂ)‖ ≤ 1 := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
              have ha : |colBump G (sd Ω x)| ≤ 1 := by rw [abs_of_nonneg (colBump G).nonneg]; exact (colBump G).le_one
              have hb : |partSign D (retract Ω x)| ≤ 1 := by unfold partSign; split_ifs <;> norm_num
              exact (mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
            exact ⟨(mul_le_mul hc_le h2.1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _),
              (mul_le_mul hc_le h2.2 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)⟩
          · have hb0 : colBump G (sd Ω x) = 0 :=
              (colBump G).zero_of_le_dist (by rw [Real.dist_eq, sub_zero, abs_of_pos hsd_pos]; dsimp [colBump]; exact (not_le.mp hsd_le).le)
            simp [hb0]; constructor <;> positivity
        have hs2_le : s ^ 2 ≤ s := by nlinarith
        have hloc_le : ‖((locBump G (y_b - x) : ℝ) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_of_nonneg (locBump G).nonneg]; exact (locBump G).le_one
        unfold partTraceVal
        split_ifs
        · unfold heatParamBase
          refine (norm_add_le _ _).trans ?_
          have ht1 : ‖((locBump G (y_b - x) : ℝ) : ℂ) * cGauss (n + 1) ((s : ℂ) * α') (y_b - x)‖ ≤
              (4 * Real.pi * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e * s := by
            rw [norm_mul]
            calc ‖((locBump G (y_b - x) : ℝ) : ℂ)‖ * ‖cGauss (n + 1) ((s : ℂ) * α') (y_b - x)‖
                ≤ 1 * ((4 * Real.pi * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e * s ^ 2) :=
                  mul_le_mul hloc_le h1.1 (norm_nonneg _) zero_le_one
              _ ≤ (4 * Real.pi * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e * s := by
                  rw [one_mul]; exact mul_le_mul_of_nonneg_left hs2_le (by positivity)
          have ht2 : ‖((colBump G (sd Ω x) * locBump G (y_b - x) * partSign D (retract Ω x) : ℝ) : ℂ) *
              cGauss (n + 1) ((s : ℂ) * α') (y_b - reflectPt Ω x)‖ ≤
              (4 * Real.pi * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e * s := by
            have hrew : ((colBump G (sd Ω x) * locBump G (y_b - x) * partSign D (retract Ω x) : ℝ) : ℂ) *
                cGauss (n + 1) ((s : ℂ) * α') (y_b - reflectPt Ω x) =
                ((locBump G (y_b - x) : ℝ) : ℂ) * (((colBump G (sd Ω x) * partSign D (retract Ω x) : ℝ) : ℂ) *
                  cGauss (n + 1) ((s : ℂ) * α') (y_b - reflectPt Ω x)) := by push_cast; ring
            rw [hrew, norm_mul, norm_mul]
            calc ‖((locBump G (y_b - x) : ℝ) : ℂ)‖ * (‖((colBump G (sd Ω x) * partSign D (retract Ω x) : ℝ) : ℂ)‖ *
                  ‖cGauss (n + 1) ((s : ℂ) * α') (y_b - reflectPt Ω x)‖)
                ≤ 1 * ((4 * Real.pi * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e * s ^ 2) :=
                  mul_le_mul hloc_le h2_term.1 (by positivity) zero_le_one
              _ ≤ (4 * Real.pi * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e * s := by
                  rw [one_mul]; exact mul_le_mul_of_nonneg_left hs2_le (by positivity)
          have hsum_le : 2 * ((4 * Real.pi * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e * s) ≤ C_tr * s := by
            dsimp only [C_tr]
            have hM_nn : 0 ≤ Mloc + (n + 1 : ℝ) * (G.r₁ + 1) / (2 * ‖α'‖) := by positivity
            have hpre_nn : 0 ≤ (4 * Real.pi * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e * s := by positivity
            nlinarith
          linarith
        · let chi : Func (n + 1) := fun z => ((locBump G (z - x) : ℝ) : ℂ)
          let gcomb : Func (n + 1) := fun z => cGauss (n + 1) ((s : ℂ) * α') (z - x) +
            ((colBump G (sd Ω x) * partSign D (retract Ω x) : ℝ) : ℂ) *
              cGauss (n + 1) ((s : ℂ) * α') (z - reflectPt Ω x)
          have hbase_eq : heatParamBase G α' s x = chi * gcomb := by
            ext z; unfold heatParamBase; simp only [Pi.mul_apply, chi, gcomb]; push_cast; ring
          rw [hbase_eq]
          have hchi_d : HasFDerivAt chi
              (Complex.ofRealCLM.comp (fderiv ℝ (locBump G) (y_b - x))) y_b := by
            have h1 := ((hloc_cd.differentiable (by simp) (y_b - x)).hasFDerivAt.comp y_b
              ((hasFDerivAt_id y_b).sub_const x))
            have h2 := Complex.ofRealCLM.hasFDerivAt.comp y_b h1
            refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun z => rfl)).congr_fderiv ?_
            ext v; simp
          have hgcomb_d : HasFDerivAt gcomb
              (fderiv ℝ (fun z => cGauss (n + 1) ((s : ℂ) * α') (z - x)) y_b +
                ((colBump G (sd Ω x) * partSign D (retract Ω x) : ℝ) : ℂ) •
                  fderiv ℝ (fun z => cGauss (n + 1) ((s : ℂ) * α') (z - reflectPt Ω x)) y_b) y_b := by
            have hd1 : HasFDerivAt (fun z : V (n + 1) => cGauss (n + 1) ((s : ℂ) * α') (z - x))
                (fderiv ℝ (fun z => cGauss (n + 1) ((s : ℂ) * α') (z - x)) y_b) y_b :=
              (((cGauss_contDiff (n + 1) ((s : ℂ) * α')).comp (contDiff_id.sub contDiff_const)).differentiable (by simp) y_b).hasFDerivAt
            have hd2 : HasFDerivAt (fun z : V (n + 1) => cGauss (n + 1) ((s : ℂ) * α') (z - reflectPt Ω x))
                (fderiv ℝ (fun z => cGauss (n + 1) ((s : ℂ) * α') (z - reflectPt Ω x)) y_b) y_b :=
              (((cGauss_contDiff (n + 1) ((s : ℂ) * α')).comp (contDiff_id.sub contDiff_const)).differentiable (by simp) y_b).hasFDerivAt
            exact hd1.fun_add (hd2.const_mul _)
          rw [(hchi_d.mul hgcomb_d).fderiv]
          change ‖chi y_b * (fderiv ℝ (fun z => cGauss (n + 1) ((s : ℂ) * α') (z - x)) y_b (normal Ω y_b) +
              ((colBump G (sd Ω x) * partSign D (retract Ω x) : ℝ) : ℂ) *
                fderiv ℝ (fun z => cGauss (n + 1) ((s : ℂ) * α') (z - reflectPt Ω x)) y_b (normal Ω y_b)) +
            gcomb y_b * (Complex.ofRealCLM (fderiv ℝ (locBump G) (y_b - x) (normal Ω y_b)))‖ ≤ _
          refine (norm_add_le _ _).trans ?_
          have hdchi_le : ‖Complex.ofRealCLM (fderiv ℝ (locBump G) (y_b - x) (normal Ω y_b))‖ ≤ Mloc := by
            rw [Complex.ofRealCLM_apply, Complex.norm_real]
            calc ‖fderiv ℝ (locBump G) (y_b - x) (normal Ω y_b)‖
                ≤ ‖fderiv ℝ (locBump G) (y_b - x)‖ * ‖normal Ω y_b‖ := (fderiv ℝ (locBump G) (y_b - x)).le_opNorm _
              _ = ‖fderiv ℝ (locBump G) (y_b - x)‖ := by rw [normal_norm hΩ hy_b, mul_one]
              _ ≤ Mloc := hMloc_bd _
          have h2_d : ‖((colBump G (sd Ω x) * partSign D (retract Ω x) : ℝ) : ℂ) *
              fderiv ℝ (fun z => cGauss (n + 1) ((s : ℂ) * α') (z - reflectPt Ω x)) y_b (normal Ω y_b)‖ ≤
              ((n + 1 : ℝ) * (G.r₁ + 1) / (2 * ‖α'‖)) *
                (4 * Real.pi * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e * s := by
            rw [norm_mul]; exact h2_term.2
          have hpart1 : ‖chi y_b * (fderiv ℝ (fun z => cGauss (n + 1) ((s : ℂ) * α') (z - x)) y_b (normal Ω y_b) +
              ((colBump G (sd Ω x) * partSign D (retract Ω x) : ℝ) : ℂ) *
                fderiv ℝ (fun z => cGauss (n + 1) ((s : ℂ) * α') (z - reflectPt Ω x)) y_b (normal Ω y_b))‖ ≤
              2 * ((n + 1 : ℝ) * (G.r₁ + 1) / (2 * ‖α'‖)) *
                (4 * Real.pi * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e * s := by
            rw [norm_mul]
            have hsum := (norm_add_le _ _).trans (add_le_add h1.2 h2_d)
            have hmul := mul_le_mul hloc_le hsum (norm_nonneg _) zero_le_one
            dsimp only [chi]; linarith
          have h2_v : ‖((colBump G (sd Ω x) * partSign D (retract Ω x) : ℝ) : ℂ) *
              cGauss (n + 1) ((s : ℂ) * α') (y_b - reflectPt Ω x)‖ ≤
              (4 * Real.pi * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e * s ^ 2 := by
            rw [norm_mul]; exact h2_term.1
          have hpart2 : ‖gcomb y_b * (Complex.ofRealCLM (fderiv ℝ (locBump G) (y_b - x) (normal Ω y_b)))‖ ≤
              2 * Mloc * (4 * Real.pi * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e * s := by
            rw [norm_mul]
            have hgc : ‖gcomb y_b‖ ≤ 2 * ((4 * Real.pi * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e * s) := by
              have hsum := (norm_add_le _ _).trans (add_le_add h1.1 h2_v)
              have h2s : 2 * ((4 * Real.pi * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e * s ^ 2) ≤
                  2 * ((4 * Real.pi * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e * s) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs2_le (by positivity)) (by norm_num)
              dsimp only [gcomb]; linarith
            have hmul := mul_le_mul hgc hdchi_le (norm_nonneg _) (by positivity)
            linarith
          have hcomb : 2 * ((n + 1 : ℝ) * (G.r₁ + 1) / (2 * ‖α'‖)) *
              (4 * Real.pi * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e * s +
              2 * Mloc * (4 * Real.pi * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e * s ≤ C_tr * s := by
            dsimp only [C_tr]
            have hpre_nn : 0 ≤ (4 * Real.pi * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e * s := by positivity
            nlinarith
          linarith
    have hpt : ∀ y ∈ Ω, ‖heatParamLift G α' s x y * conj (φ y)‖ ≤ Mφ * (1 + 2 * L) * C_tr * s := fun y hy => by
      rw [norm_mul]
      have hφy : ‖conj (φ y)‖ ≤ Mφ := by
        rw [Complex.norm_conj]; exact (hMφ₀ y (subset_closure hy)).trans (le_max_left _ _)
      have hlift_pt : ‖heatParamLift G α' s x y‖ ≤ (1 + 2 * L) * C_tr * s := by
        unfold heatParamLift liftPartition
        split_ifs with hlt
        · rw [norm_mul]
          have hret_fr : retract Ω y ∈ frontier Ω := (G.hcol y (lt_of_lt_of_le hlt hwr).le).2.2
          have hwt : ‖liftPartWeight Ω D (scaleW α' s) y‖ ≤ 1 + 2 * L := by
            unfold liftPartWeight
            have hb1 : |unitCollarBump (sd Ω y / scaleW α' s)| ≤ 1 := by
              rw [abs_of_nonneg unitCollarBump.nonneg]; exact unitCollarBump.le_one
            split_ifs
            · rw [Complex.norm_real, Real.norm_eq_abs]; linarith
            · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg]
              have hw_le : scaleW α' s ≤ 2 * L := by
                have hsq : Real.sqrt s ≤ 1 := Real.sqrt_le_one.mpr hs1
                unfold scaleW; nlinarith [Real.sqrt_nonneg s]
              calc |sd Ω y| * |unitCollarBump (sd Ω y / scaleW α' s)|
                  ≤ scaleW α' s * 1 := mul_le_mul hlt.le hb1 (abs_nonneg _) (scaleW_pos hα hs).le
                _ ≤ 1 + 2 * L := by linarith
          calc ‖liftPartWeight Ω D (scaleW α' s) y‖ * ‖partTraceVal Ω D (heatParamBase G α' s x) (retract Ω y)‖
              ≤ (1 + 2 * L) * (C_tr * s) := mul_le_mul hwt (htr_bd (retract Ω y) hret_fr) (norm_nonneg _) (by positivity)
            _ = (1 + 2 * L) * C_tr * s := by ring
        · rw [norm_zero]; positivity
      calc ‖heatParamLift G α' s x y‖ * ‖conj (φ y)‖
          ≤ ((1 + 2 * L) * C_tr * s) * Mφ := mul_le_mul hlift_pt hφy (norm_nonneg _) (by positivity)
        _ = Mφ * (1 + 2 * L) * C_tr * s := by ring
    have hint : Integrable (fun y => ‖heatParamLift G α' s x y * conj (φ y)‖) (dx Ω) := by
      have hc : Continuous (fun y : V (n + 1) => heatParamLift G α' s x y * conj (φ y)) :=
        (liftPartition_contDiff hΩ hD (scaleW_pos hα hs) hwr
          (fun z hz => ⟨(G.hcol z hz).1, (G.hcol z hz).2.2⟩) (heatParamBase_contDiff_y G α' s x)).continuous.mul
          (continuous_star.comp hφ)
      exact ((bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 hc).integrable (by norm_num)).norm
    calc ‖∫ y, heatParamLift G α' s x y * conj (φ y) ∂dx Ω‖
        ≤ ∫ y, ‖heatParamLift G α' s x y * conj (φ y)‖ ∂dx Ω := norm_integral_le_integral_norm _
      _ ≤ ∫ _y, Mφ * (1 + 2 * L) * C_tr * s ∂dx Ω :=
          integral_mono_ae hint (integrable_const _) ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono hpt)
      _ = V_Ω * Mφ * (1 + 2 * L) * C_tr * s := by rw [integral_const, smul_eq_mul]; ring
  have hev : ∀ᶠ s : ℝ in 𝓝[>] 0,
      ‖∫ y, heatParamLift G α' s x y * conj (φ y) ∂dx Ω‖ ≤ V_Ω * Mφ * (1 + 2 * L) * C_tr * s := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
    exact hbound s hs.1 hs.2
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hev (tendsto_const_mul_nhdsGT_zero _))

private theorem heatParam_tendsto_delta_dir {Ω D : Set (V (n + 1))} (hΩ : Domain Ω)
    (G : HeatGeom Ω D) {α' : ℂ} (hα : 0 < α'.re) {x : V (n + 1)} (hx : x ∈ Ω)
    {φ : Func (n + 1)} (hφ : Continuous φ) :
    Tendsto (fun s : ℝ => ∫ y, ((locBump G (y - x) : ℝ) : ℂ) *
      cGauss (n + 1) ((s : ℂ) * α') (y - x) * conj (φ y) ∂dx Ω) (𝓝[>] 0) (𝓝 (conj (φ x))) := by
  have hsd_pos : 0 < sd Ω x := (sd_positive hΩ.2.2.1 (Collar.exterior_nonempty hΩ)).mpr hx
  have hα0 : α' ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hα; linarith
  have hα_norm : 0 < ‖α'‖ := norm_pos_iff.mpr hα0
  let L : ℝ := gaussLen α'
  have hL_pos : 0 < L := gaussLen_pos hα
  let ρ : ℝ := ‖α'‖ / α'.re
  have hρ_pos : 0 < ρ := div_pos hα_norm hα
  have hL_sq : L ^ 2 = ‖α'‖ ^ 2 / α'.re := by
    dsimp only [L, gaussLen]; rw [div_pow, Real.sq_sqrt hα.le]
  obtain ⟨Mφ₀, hMφ₀⟩ := hΩ.2.2.2.1.isCompact_closure.exists_bound_of_continuousOn hφ.continuousOn
  let Mφ : ℝ := max Mφ₀ 1
  have hMφ_pos : 0 < Mφ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let d_r : ℝ := ((n + 1 : ℕ) : ℝ)
  let ρd : ℝ := ρ ^ (d_r / 2)
  have hρd_pos : 0 < ρd := by dsimp only [ρd]; positivity
  obtain ⟨δ₀, hδ₀, hball_φ⟩ := Metric.continuousAt_iff.mp (hφ.continuousAt (x := x)) (ε / (2 * (ρd + 1))) (by positivity)
  let δ : ℝ := min δ₀ (min (sd Ω x / 2) (G.r₁ / 4))
  have hδ_pos : 0 < δ := lt_min hδ₀ (lt_min (half_pos hsd_pos) (by have := G.hr₁; positivity))
  have hball_sub_Ω : ball x δ ⊆ Ω := fun y hy => by
    rw [mem_ball, dist_eq_norm] at hy
    have h1 : ‖y - x‖ < sd Ω x := hy.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (by linarith)))
    by_contra hnot
    have hle : sd Ω x ≤ dist x y := by rw [sd_inside hx]; exact infDist_le_dist_of_mem hnot
    rw [dist_eq_norm, norm_sub_rev] at hle; linarith
  have hball_loc1 : ∀ y ∈ ball x δ, locBump G (y - x) = 1 := fun y hy =>
    (locBump G).one_of_mem_closedBall (by
      rw [mem_closedBall, dist_zero_right]
      rw [mem_ball, dist_eq_norm] at hy
      dsimp [locBump]
      exact hy.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
  let C_tail : ℝ := 2 * Mφ * (2 : ℝ) ^ (d_r / 2) * ρd
  have hlim_exp : Tendsto (fun s : ℝ => C_tail * Real.exp (-(δ ^ 2) / (8 * s * L ^ 2))) (𝓝[>] 0) (𝓝 0) := by
    have hneg : -(δ ^ 2 / (8 * L ^ 2)) < 0 := neg_lt_zero.mpr (by positivity)
    have hlim_inv : Tendsto (fun s : ℝ => -(δ ^ 2 / (8 * L ^ 2)) * s⁻¹) (𝓝[>] 0) atBot :=
      Tendsto.const_mul_atTop_of_neg hneg tendsto_inv_nhdsGT_zero
    have h1 := (Real.tendsto_exp_atBot.comp hlim_inv).const_mul C_tail
    rw [mul_zero] at h1
    refine h1.congr fun s => ?_
    simp only [Function.comp_apply]; congr 2; ring
  filter_upwards [self_mem_nhdsWithin, hlim_exp.eventually (gt_mem_nhds (half_pos hε))] with s hs htail_lt
  have hs_pos : 0 < s := hs
  have hsα_re : 0 < ((s : ℂ) * α').re := by
    have : ((s : ℂ) * α').re = s * α'.re := by simp
    rw [this]; positivity
  have hsqrtL_pos : 0 < Real.sqrt s * L := mul_pos (Real.sqrt_pos.mpr hs_pos) hL_pos
  have hpow_L : (Real.sqrt s * L) ^ (n + 1) = (s * L ^ 2) ^ (d_r / 2) := by
    rw [← Real.rpow_natCast (Real.sqrt s * L) (n + 1),
      show ((n + 1 : ℕ) : ℝ) = 2 * (d_r / 2) by dsimp only [d_r]; ring,
      Real.rpow_mul hsqrtL_pos.le, show (Real.sqrt s * L) ^ (2 : ℝ) = s * L ^ 2 by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow, Real.sq_sqrt hs_pos.le]]
  have htot1 : (∫ y : V (n + 1), cGauss (n + 1) ((s : ℂ) * α') (y - x)) = 1 := by
    rw [integral_sub_right_eq_self (μ := volume) (cGauss (n + 1) ((s : ℂ) * α')) x,
      integral_cGauss_eq_one (n + 1) hsα_re]
  have hL1_norm : (∫ y : V (n + 1), ‖cGauss (n + 1) ((s : ℂ) * α') (y - x)‖) = ρd := by
    rw [integral_sub_right_eq_self (μ := volume) (fun z => ‖cGauss (n + 1) ((s : ℂ) * α') z‖) x]
    simp_rw [norm_cGauss_scaled (n + 1) hα hs_pos]
    rw [integral_const_mul]
    have hg := integral_exp_neg_norm_sq_div (n + 1) (c := 1 / 4) (L := Real.sqrt s * L) (by norm_num) hsqrtL_pos
    have hfun_eq : (fun z : V (n + 1) => Real.exp (-(‖z‖ ^ 2) / (4 * s * L ^ 2))) =
        fun z => Real.exp (-(1 / 4) * ‖z‖ ^ 2 / (Real.sqrt s * L) ^ 2) := by
      ext z; rw [mul_pow, Real.sq_sqrt hs_pos.le]; congr 1; ring
    rw [hfun_eq, hg, div_div_eq_mul_div, div_one, show Real.pi * 4 = 4 * Real.pi by ring, hpow_L,
      show (((n + 1 : ℕ) : ℝ) / 2) = d_r / 2 from rfl,
      show (-((n + 1 : ℕ) : ℝ) / 2) = -(d_r / 2) by dsimp only [d_r]; ring,
      ← Real.mul_rpow (by positivity) (by positivity),
      show 4 * Real.pi * (s * L ^ 2) = (4 * Real.pi * (s * ‖α'‖)) * ρ by
        dsimp only [ρ]; rw [hL_sq]; field_simp [hα.ne', hα_norm.ne'],
      Real.mul_rpow (by positivity) hρ_pos.le, ← mul_assoc,
      ← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero, one_mul]
  have hint_cG : Integrable (fun y : V (n + 1) => cGauss (n + 1) ((s : ℂ) * α') (y - x)) := by
    have h1 := integrable_exp_neg_norm_sq_div (n + 1) (c := 1 / 4) (L := Real.sqrt s * L) (by norm_num) hsqrtL_pos
    have hdom := (h1.const_mul ((4 * Real.pi * (s * ‖α'‖)) ^ (-d_r / 2))).comp_sub_right x
    have hc_cG : Continuous (fun y : V (n + 1) => cGauss (n + 1) ((s : ℂ) * α') (y - x)) :=
      ((cGauss_contDiff (n + 1) ((s : ℂ) * α')).comp (contDiff_id.sub contDiff_const)).continuous
    refine hdom.mono' hc_cG.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    refine le_of_eq ?_
    rw [norm_cGauss_scaled (n + 1) hα hs_pos (y - x), mul_pow, Real.sq_sqrt hs_pos.le]
    congr 2; ring
  have htail_norm : (∫ y in (ball x δ)ᶜ, ‖cGauss (n + 1) ((s : ℂ) * α') (y - x)‖) ≤
      (2 : ℝ) ^ (d_r / 2) * ρd * Real.exp (-(δ ^ 2) / (8 * s * L ^ 2)) := by
    have hint_rhs : Integrable (fun y : V (n + 1) =>
        (4 * Real.pi * (s * ‖α'‖)) ^ (-d_r / 2) * Real.exp (-(δ ^ 2) / (8 * s * L ^ 2)) *
          Real.exp (-(1 / 8) * ‖y - x‖ ^ 2 / (Real.sqrt s * L) ^ 2)) :=
      ((integrable_exp_neg_norm_sq_div (n + 1) (c := 1 / 8) (L := Real.sqrt s * L) (by norm_num) hsqrtL_pos).comp_sub_right x).const_mul _
    have hpt : ∀ y ∈ (ball x δ)ᶜ, ‖cGauss (n + 1) ((s : ℂ) * α') (y - x)‖ ≤
        (4 * Real.pi * (s * ‖α'‖)) ^ (-d_r / 2) * Real.exp (-(δ ^ 2) / (8 * s * L ^ 2)) *
          Real.exp (-(1 / 8) * ‖y - x‖ ^ 2 / (Real.sqrt s * L) ^ 2) := fun y hy => by
      rw [mem_compl_iff, mem_ball, dist_eq_norm, not_lt] at hy
      rw [norm_cGauss_scaled (n + 1) hα hs_pos (y - x), mul_assoc ((4 * Real.pi * (s * ‖α'‖)) ^ _), ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      rw [mul_pow, Real.sq_sqrt hs_pos.le]
      have hsq : δ ^ 2 ≤ ‖y - x‖ ^ 2 := pow_le_pow_left₀ hδ_pos.le hy 2
      have hden : 0 < 8 * s * L ^ 2 := by positivity
      rw [show -(‖y - x‖ ^ 2) / (4 * s * L ^ 2) = -(2 * ‖y - x‖ ^ 2) / (8 * s * L ^ 2) by field_simp [hs_pos.ne', hL_pos.ne']; ring,
        show -(δ ^ 2) / (8 * s * L ^ 2) + -(1 / 8) * ‖y - x‖ ^ 2 / (s * L ^ 2) = -(δ ^ 2 + ‖y - x‖ ^ 2) / (8 * s * L ^ 2) by ring]
      exact div_le_div_of_nonneg_right (by linarith) hden.le
    calc (∫ y in (ball x δ)ᶜ, ‖cGauss (n + 1) ((s : ℂ) * α') (y - x)‖)
        ≤ ∫ y in (ball x δ)ᶜ, (4 * Real.pi * (s * ‖α'‖)) ^ (-d_r / 2) * Real.exp (-(δ ^ 2) / (8 * s * L ^ 2)) *
            Real.exp (-(1 / 8) * ‖y - x‖ ^ 2 / (Real.sqrt s * L) ^ 2) :=
          setIntegral_mono_on hint_cG.norm.integrableOn hint_rhs.integrableOn isOpen_ball.measurableSet.compl hpt
      _ ≤ ∫ y : V (n + 1), (4 * Real.pi * (s * ‖α'‖)) ^ (-d_r / 2) * Real.exp (-(δ ^ 2) / (8 * s * L ^ 2)) *
            Real.exp (-(1 / 8) * ‖y - x‖ ^ 2 / (Real.sqrt s * L) ^ 2) :=
          setIntegral_le_integral hint_rhs (Eventually.of_forall fun _ => by positivity)
      _ = (4 * Real.pi * (s * ‖α'‖)) ^ (-d_r / 2) * Real.exp (-(δ ^ 2) / (8 * s * L ^ 2)) *
            ∫ z : V (n + 1), Real.exp (-(1 / 8) * ‖z‖ ^ 2 / (Real.sqrt s * L) ^ 2) := by
          rw [integral_const_mul]
          congr 1
          exact integral_sub_right_eq_self (μ := volume)
            (fun z : V (n + 1) => Real.exp (-(1 / 8) * ‖z‖ ^ 2 / (Real.sqrt s * L) ^ 2)) x
      _ = (2 : ℝ) ^ (d_r / 2) * ρd * Real.exp (-(δ ^ 2) / (8 * s * L ^ 2)) := by
          rw [integral_exp_neg_norm_sq_div (n + 1) (c := 1 / 8) (L := Real.sqrt s * L) (by norm_num) hsqrtL_pos,
            div_div_eq_mul_div, div_one, show Real.pi * 8 = 2 * (4 * Real.pi) by ring, hpow_L,
            show (((n + 1 : ℕ) : ℝ) / 2) = d_r / 2 from rfl,
            ← Real.mul_rpow (by positivity) (by positivity),
            show 2 * (4 * Real.pi) * (s * L ^ 2) = 2 * ((4 * Real.pi * (s * ‖α'‖)) * ρ) by
              dsimp only [ρ]; rw [hL_sq]; field_simp [hα.ne', hα_norm.ne'],
            Real.mul_rpow zero_le_two (by positivity), Real.mul_rpow (by positivity) hρ_pos.le,
            show -d_r / 2 = -(d_r / 2) by ring]
          calc (4 * Real.pi * (s * ‖α'‖)) ^ (-(d_r / 2)) * Real.exp (-(δ ^ 2) / (8 * s * L ^ 2)) *
                ((2 : ℝ) ^ (d_r / 2) * ((4 * Real.pi * (s * ‖α'‖)) ^ (d_r / 2) * ρd))
              = ((4 * Real.pi * (s * ‖α'‖)) ^ (-(d_r / 2)) * (4 * Real.pi * (s * ‖α'‖)) ^ (d_r / 2)) *
                ((2 : ℝ) ^ (d_r / 2) * ρd * Real.exp (-(δ ^ 2) / (8 * s * L ^ 2))) := by ring
            _ = (2 : ℝ) ^ (d_r / 2) * ρd * Real.exp (-(δ ^ 2) / (8 * s * L ^ 2)) := by
                rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero, one_mul]
  have hdiff_eq : (∫ y, ((locBump G (y - x) : ℝ) : ℂ) * cGauss (n + 1) ((s : ℂ) * α') (y - x) * conj (φ y) ∂dx Ω) - conj (φ x) =
      ∫ y : V (n + 1), cGauss (n + 1) ((s : ℂ) * α') (y - x) *
        (Ω.indicator (fun z => ((locBump G (z - x) : ℝ) : ℂ) * conj (φ z)) y - conj (φ x)) := by
    have h1 : (∫ y, ((locBump G (y - x) : ℝ) : ℂ) * cGauss (n + 1) ((s : ℂ) * α') (y - x) * conj (φ y) ∂dx Ω) =
        ∫ y : V (n + 1), cGauss (n + 1) ((s : ℂ) * α') (y - x) *
          Ω.indicator (fun z => ((locBump G (z - x) : ℝ) : ℂ) * conj (φ z)) y := by
      unfold dx
      rw [← integral_indicator hΩ.2.2.1.measurableSet]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ Ω <;> simp [hy]; ring
    have h2 : conj (φ x) = ∫ y : V (n + 1), cGauss (n + 1) ((s : ℂ) * α') (y - x) * conj (φ x) := by
      rw [integral_mul_const, htot1, one_mul]
    have hi1 : Integrable (fun y : V (n + 1) => cGauss (n + 1) ((s : ℂ) * α') (y - x) *
        Ω.indicator (fun z => ((locBump G (z - x) : ℝ) : ℂ) * conj (φ z)) y) := by
      refine (hint_cG.norm.const_mul Mφ).mono' ?_ (Eventually.of_forall fun y => ?_)
      · exact hint_cG.aestronglyMeasurable.mul
          (((Complex.continuous_ofReal.comp ((locBump G).continuous.comp (continuous_id.sub continuous_const))).mul
            (continuous_star.comp hφ)).aestronglyMeasurable.indicator hΩ.2.2.1.measurableSet)
      · rw [norm_mul]
        by_cases hy : y ∈ Ω
        · rw [indicator_of_mem hy, norm_mul, Complex.norm_real, Real.norm_of_nonneg (locBump G).nonneg, Complex.norm_conj]
          have hprod : locBump G (y - x) * ‖φ y‖ ≤ Mφ :=
            (mul_le_mul (locBump G).le_one ((hMφ₀ y (subset_closure hy)).trans (le_max_left _ _))
              (norm_nonneg _) zero_le_one).trans_eq (one_mul Mφ)
          rw [mul_comm Mφ]; exact mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
        · rw [indicator_of_notMem hy, norm_zero, mul_zero]; positivity
    have hi2 : Integrable (fun y : V (n + 1) => cGauss (n + 1) ((s : ℂ) * α') (y - x) * conj (φ x)) :=
      hint_cG.mul_const _
    conv_lhs => rw [h1, h2]
    rw [← integral_sub hi1 hi2]
    refine integral_congr_ae (Eventually.of_forall fun y => by ring)
  rw [dist_eq_norm, hdiff_eq]
  have hpt_bd : ∀ y : V (n + 1),
      ‖cGauss (n + 1) ((s : ℂ) * α') (y - x) *
        (Ω.indicator (fun z => ((locBump G (z - x) : ℝ) : ℂ) * conj (φ z)) y - conj (φ x))‖ ≤
      (ε / (2 * (ρd + 1))) * ‖cGauss (n + 1) ((s : ℂ) * α') (y - x)‖ +
      (ball x δ)ᶜ.indicator (fun z => (2 * Mφ) * ‖cGauss (n + 1) ((s : ℂ) * α') (z - x)‖) y := fun y => by
    rw [norm_mul]
    by_cases hyb : y ∈ ball x δ
    · have hyΩ : y ∈ Ω := hball_sub_Ω hyb
      have hb1 : locBump G (y - x) = 1 := hball_loc1 y hyb
      rw [indicator_of_mem hyΩ, hb1, Complex.ofReal_one, one_mul,
        indicator_of_notMem (by simp [hyb]), add_zero, ← map_sub, Complex.norm_conj]
      have hlt_φ : ‖φ y - φ x‖ ≤ ε / (2 * (ρd + 1)) := by
        have := hball_φ (by rw [mem_ball] at hyb; exact hyb.trans_le (min_le_left _ _))
        rw [dist_eq_norm] at this; exact this.le
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hlt_φ (norm_nonneg _)
    · rw [indicator_of_mem (mem_compl hyb)]
      have hbound_ind : ‖Ω.indicator (fun z => ((locBump G (z - x) : ℝ) : ℂ) * conj (φ z)) y - conj (φ x)‖ ≤ 2 * Mφ := by
        refine (norm_sub_le _ _).trans ?_
        have hφx : ‖conj (φ x)‖ ≤ Mφ := by
          rw [Complex.norm_conj]; exact (hMφ₀ x (subset_closure hx)).trans (le_max_left _ _)
        have h1 : ‖Ω.indicator (fun z => ((locBump G (z - x) : ℝ) : ℂ) * conj (φ z)) y‖ ≤ Mφ := by
          by_cases hyΩ : y ∈ Ω
          · rw [indicator_of_mem hyΩ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (locBump G).nonneg, Complex.norm_conj]
            exact (mul_le_mul (locBump G).le_one ((hMφ₀ y (subset_closure hyΩ)).trans (le_max_left _ _))
              (norm_nonneg _) zero_le_one).trans_eq (one_mul Mφ)
          · rw [indicator_of_notMem hyΩ, norm_zero]; exact hMφ_pos.le
        linarith
      have hle2 : ‖cGauss (n + 1) ((s : ℂ) * α') (y - x)‖ *
          ‖Ω.indicator (fun z => ((locBump G (z - x) : ℝ) : ℂ) * conj (φ z)) y - conj (φ x)‖ ≤
          (2 * Mφ) * ‖cGauss (n + 1) ((s : ℂ) * α') (y - x)‖ := by
        rw [mul_comm (2 * Mφ)]
        exact mul_le_mul_of_nonneg_left hbound_ind (norm_nonneg _)
      have hpos1 : 0 ≤ (ε / (2 * (ρd + 1))) * ‖cGauss (n + 1) ((s : ℂ) * α') (y - x)‖ := by positivity
      linarith
  have hi_r1 : Integrable (fun y : V (n + 1) => (ε / (2 * (ρd + 1))) * ‖cGauss (n + 1) ((s : ℂ) * α') (y - x)‖) :=
    hint_cG.norm.const_mul _
  have hi_r2 : Integrable (fun y : V (n + 1) => (ball x δ)ᶜ.indicator
      (fun z => (2 * Mφ) * ‖cGauss (n + 1) ((s : ℂ) * α') (z - x)‖) y) :=
    (hint_cG.norm.const_mul (2 * Mφ)).indicator isOpen_ball.measurableSet.compl
  have hi_lhs : Integrable (fun y : V (n + 1) => ‖cGauss (n + 1) ((s : ℂ) * α') (y - x) *
      (Ω.indicator (fun z => ((locBump G (z - x) : ℝ) : ℂ) * conj (φ z)) y - conj (φ x))‖) := by
    refine (hi_r1.add hi_r2).mono' ?_ (Eventually.of_forall fun y => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt_bd y)
    exact (hint_cG.aestronglyMeasurable.mul
      ((((Complex.continuous_ofReal.comp ((locBump G).continuous.comp (continuous_id.sub continuous_const))).mul
        (continuous_star.comp hφ)).aestronglyMeasurable.indicator hΩ.2.2.1.measurableSet).sub
        aestronglyMeasurable_const)).norm
  have hnorm_le : ‖∫ y : V (n + 1), cGauss (n + 1) ((s : ℂ) * α') (y - x) *
        (Ω.indicator (fun z => ((locBump G (z - x) : ℝ) : ℂ) * conj (φ z)) y - conj (φ x))‖ ≤
      (ε / (2 * (ρd + 1))) * ρd + C_tail * Real.exp (-(δ ^ 2) / (8 * s * L ^ 2)) := by
    calc ‖∫ y : V (n + 1), cGauss (n + 1) ((s : ℂ) * α') (y - x) *
          (Ω.indicator (fun z => ((locBump G (z - x) : ℝ) : ℂ) * conj (φ z)) y - conj (φ x))‖
        ≤ ∫ y : V (n + 1), ‖cGauss (n + 1) ((s : ℂ) * α') (y - x) *
          (Ω.indicator (fun z => ((locBump G (z - x) : ℝ) : ℂ) * conj (φ z)) y - conj (φ x))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y : V (n + 1), ((ε / (2 * (ρd + 1))) * ‖cGauss (n + 1) ((s : ℂ) * α') (y - x)‖ +
            (ball x δ)ᶜ.indicator (fun z => (2 * Mφ) * ‖cGauss (n + 1) ((s : ℂ) * α') (z - x)‖) y) :=
          integral_mono hi_lhs (hi_r1.add hi_r2) hpt_bd
      _ = (ε / (2 * (ρd + 1))) * (∫ y : V (n + 1), ‖cGauss (n + 1) ((s : ℂ) * α') (y - x)‖) +
            (2 * Mφ) * (∫ y in (ball x δ)ᶜ, ‖cGauss (n + 1) ((s : ℂ) * α') (y - x)‖) := by
          rw [integral_add hi_r1 hi_r2, integral_const_mul,
            integral_indicator isOpen_ball.measurableSet.compl, integral_const_mul]
      _ ≤ (ε / (2 * (ρd + 1))) * ρd + C_tail * Real.exp (-(δ ^ 2) / (8 * s * L ^ 2)) := by
          rw [hL1_norm]
          refine add_le_add le_rfl ?_
          have := mul_le_mul_of_nonneg_left htail_norm (by positivity : (0 : ℝ) ≤ 2 * Mφ)
          dsimp only [C_tail]; linarith
  have hfirst_lt : (ε / (2 * (ρd + 1))) * ρd < ε / 2 := by
    have h1 : ρd / (ρd + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    calc (ε / (2 * (ρd + 1))) * ρd = (ε / 2) * (ρd / (ρd + 1)) := by field_simp
      _ < (ε / 2) * 1 := mul_lt_mul_of_pos_left h1 (half_pos hε)
      _ = ε / 2 := mul_one _
  linarith

/-- **Exact Delta Initial-Value Limit for `heatParam`**: for every `x ∈ Ω`, `0 < α'.re`,
`gaussLen α' ≤ G.r₁ / 8`, and continuous `φ : Func (n + 1)`,
`Tendsto (fun s => pair Ω (heatParam G α' s x) φ) (𝓝[>] 0) (𝓝 (conj (φ x)))`! -/
theorem heatParam_tendsto_delta {Ω D : Set (V (n + 1))} (hΩ : Domain Ω) (hD : Partition Ω D)
    (G : HeatGeom Ω D) {α' : ℂ} (hα : 0 < α'.re) (hL : gaussLen α' ≤ G.r₁ / 8)
    {x : V (n + 1)} (hx : x ∈ Ω) {φ : Func (n + 1)} (hφ : Continuous φ) :
    Tendsto (fun s : ℝ => pair Ω (heatParam G α' s x) φ) (𝓝[>] 0) (𝓝 (conj (φ x))) := by
  have := finite_dx hΩ.2.2.2.1
  have hI_dir := heatParam_tendsto_delta_dir hΩ G hα hx hφ
  have hI_ref := heatParam_tendsto_delta_ref hΩ G hα hx hφ
  have hI_lift := heatParam_tendsto_delta_lift hΩ hD G hα hL hx hφ
  have hcomb := (hI_dir.add hI_ref).sub hI_lift
  rw [add_zero, sub_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
  have h1 : Integrable (fun y => ((locBump G (y - x) : ℝ) : ℂ) * cGauss (n + 1) ((s : ℂ) * α') (y - x) * conj (φ y)) (dx Ω) := by
    have hc : Continuous (fun y : V (n + 1) => ((locBump G (y - x) : ℝ) : ℂ) *
        cGauss (n + 1) ((s : ℂ) * α') (y - x) * conj (φ y)) :=
      ((Complex.continuous_ofReal.comp ((locBump G).continuous.comp (continuous_id.sub continuous_const))).mul
        ((cGauss_contDiff (n + 1) _).continuous.comp (continuous_id.sub continuous_const))).mul
        (continuous_star.comp hφ)
    exact (bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 hc).integrable (by norm_num)
  have h2 : Integrable (fun y => ((colBump G (sd Ω x) * locBump G (y - x) * partSign D (retract Ω x) : ℝ) : ℂ) *
      cGauss (n + 1) ((s : ℂ) * α') (y - reflectPt Ω x) * conj (φ y)) (dx Ω) := by
    have hc : Continuous (fun y : V (n + 1) => ((colBump G (sd Ω x) * locBump G (y - x) * partSign D (retract Ω x) : ℝ) : ℂ) *
        cGauss (n + 1) ((s : ℂ) * α') (y - reflectPt Ω x) * conj (φ y)) :=
      ((Complex.continuous_ofReal.comp ((continuous_const.mul ((locBump G).continuous.comp (continuous_id.sub continuous_const))).mul continuous_const)).mul
        ((cGauss_contDiff (n + 1) _).continuous.comp (continuous_id.sub continuous_const))).mul
        (continuous_star.comp hφ)
    exact (bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 hc).integrable (by norm_num)
  have h3 : Integrable (fun y => heatParamLift G α' s x y * conj (φ y)) (dx Ω) := by
    have hc : Continuous (fun y : V (n + 1) => heatParamLift G α' s x y * conj (φ y)) :=
      (liftPartition_contDiff hΩ hD (scaleW_pos hα hs.1) (scaleW_le_rc G hα hL hs.2)
        (fun z hz => ⟨(G.hcol z hz).1, (G.hcol z hz).2.2⟩) (heatParamBase_contDiff_y G α' s x)).continuous.mul
        (continuous_star.comp hφ)
    exact (bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 hc).integrable (by norm_num)
  have h12 : Integrable (fun y => heatParamBase G α' s x y * conj (φ y)) (dx Ω) :=
    (h1.add h2).congr (Eventually.of_forall fun y => by dsimp only [Pi.add_apply, heatParamBase]; ring)
  symm
  unfold pair heatParam
  have heq : (fun y => (heatParamBase G α' s x y - heatParamLift G α' s x y) * conj (φ y)) =
      fun y => heatParamBase G α' s x y * conj (φ y) - heatParamLift G α' s x y * conj (φ y) := by
    ext y; ring
  rw [heq, integral_sub h12 h3]
  congr 1
  have heq2 : (fun y => heatParamBase G α' s x y * conj (φ y)) =
      fun y => ((locBump G (y - x) : ℝ) : ℂ) * cGauss (n + 1) ((s : ℂ) * α') (y - x) * conj (φ y) +
        ((colBump G (sd Ω x) * locBump G (y - x) * partSign D (retract Ω x) : ℝ) : ℂ) *
          cGauss (n + 1) ((s : ℂ) * α') (y - reflectPt Ω x) * conj (φ y) := by
    ext y; unfold heatParamBase; ring
  rw [heq2, integral_add h1 h2]

end Weyl.Dyn
