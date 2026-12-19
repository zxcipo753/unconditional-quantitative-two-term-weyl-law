module

public import TwoTermWeylLawLean.R10DynHeatLift

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal BigOperators ComplexConjugate Classical

namespace Weyl.Dyn

open Dirichlet Boundary MeasureId GaussDiv

variable {d n : ℕ}

/-! ## Section 1: Core collar exponential and difference `C^2` bounds -/

/-- Exact norm of the complex Gaussian prefactor `(4 π s α')^{-d/2}`. -/
theorem norm_cGauss_prefactor (d : ℕ) {α' : ℂ} (hα : 0 < α'.re) {s : ℝ} (hs : 0 < s) :
    ‖(4 * (Real.pi : ℂ) * ((s : ℂ) * α')) ^ (-(d : ℂ) / 2)‖ =
      (4 * Real.pi * (s * ‖α'‖)) ^ (-(d : ℝ) / 2) := by
  have h1 := norm_cGauss_scaled d hα hs (0 : V d)
  simp only [cGauss, norm_zero, zero_pow two_ne_zero, Complex.ofReal_zero, neg_zero, zero_div,
    Complex.exp_zero, mul_one, Real.exp_zero] at h1
  exact h1

/-- Helper 2B.1: Sharp raw-`exp(-3 d₀² / (16 t²))` `C^2` bounds for `E₁(u) = exp(-q₁ u)` and
`ΔE(u) = exp(-q₁ u) - exp(-q₂ u)` in the collar regime `sd Ω x < G.r₁ / 4`, `‖y_b - x‖ < G.r₁ / 4`. -/
private theorem collar_exp_and_diff_C2_bounds {Ω D : Set (V (n + 1))} (hΩ : Domain Ω) (G : HeatGeom Ω D) :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ {α' : ℂ}, 0 < α'.re → gaussLen α' ≤ G.r₁ / 8 →
      ∀ {s : ℝ}, 0 < s → s ≤ 1 →
      ∀ {x y_b : V (n + 1)}, x ∈ Ω → sd Ω x < G.r₁ / 4 → y_b ∈ frontier Ω → ‖y_b - x‖ < G.r₁ / 4 →
      ∀ (ch : BoundaryChart Ω y_b), ‖iteratedFDeriv ℝ 2 ch.φ 0‖ ≤ G.B 2 →
        let ρ : ℝ := ‖α'‖ / α'.re
        let t : ℝ := Real.sqrt s * gaussLen α'
        let d₀ : ℝ := Real.sqrt (‖y_b - retract Ω x‖ ^ 2 + (sd Ω x) ^ 2)
        let exp3 : ℝ := Real.exp (-(3 * d₀ ^ 2) / (16 * t ^ 2))
        let q₁ : V n → ℂ := fun u => (4 * ((s : ℂ) * α'))⁻¹ * ((‖chartSurf ch u - x‖ ^ 2 : ℝ) : ℂ)
        let q₂ : V n → ℂ := fun u => (4 * ((s : ℂ) * α'))⁻¹ * ((‖chartSurf ch u - reflectPt Ω x‖ ^ 2 : ℝ) : ℂ)
        let E₁ : V n → ℂ := fun u => Complex.exp (-q₁ u)
        let ΔE : V n → ℂ := fun u => Complex.exp (-q₁ u) - Complex.exp (-q₂ u)
        (ContDiffAt ℝ ∞ E₁ 0 ∧ ‖E₁ 0‖ ≤ exp3 ∧
          ‖fderiv ℝ E₁ 0‖ ≤ K * ρ * t⁻¹ * (d₀ / t) * exp3 ∧
          ‖iteratedFDeriv ℝ 2 E₁ 0‖ ≤ K * ρ ^ 2 * t⁻¹ ^ 2 * (1 + (d₀ / t) ^ 2) * exp3) ∧
        (ContDiffAt ℝ ∞ ΔE 0 ∧
          ‖ΔE 0‖ ≤ K * ρ * t * (d₀ / t) ^ 3 * exp3 ∧
          ‖fderiv ℝ ΔE 0‖ ≤ K * ρ ^ 2 * ((d₀ / t) ^ 2 + (d₀ / t) ^ 4) * exp3 ∧
          ‖iteratedFDeriv ℝ 2 ΔE 0‖ ≤
            K * ρ ^ 3 * t⁻¹ * ((d₀ / t) ^ 1 + (d₀ / t) ^ 3 + (d₀ / t) ^ 5) * exp3) ∧
        (‖Complex.exp (-q₂ 0)‖ ≤ exp3 ∧ d₀ ≤ 1 ∧ ‖y_b - x‖ ≤ 2 * d₀ ∧
          ‖y_b - reflectPt Ω x‖ ≤ 2 * d₀ ∧
          |‖y_b - reflectPt Ω x‖ ^ 2 - ‖y_b - x‖ ^ 2| ≤ 4 * G.C_g * d₀ ^ 3) := by
  let C_q : ℝ := (1 + 2 * G.B 2) / 2
  let K : ℝ := max 1 (max C_q (max (G.B 2) (G.C_g * (C_q + 2))))
  have hK_ge1 : 1 ≤ K := le_max_left _ _
  refine ⟨K, hK_ge1, fun {α'} hα _hL {s} hs _hs1 {x y_b} hx hsdx hy_b hxy ch hB2 => ?_⟩
  intro ρ t d₀ exp3 q₁ q₂ E₁ ΔE
  have hα0 : α' ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hα; linarith
  have hαn : 0 < ‖α'‖ := norm_pos_iff.mpr hα0
  have hL_pos : 0 < gaussLen α' := gaussLen_pos hα
  have ht_pos : 0 < t := mul_pos (Real.sqrt_pos.mpr hs) hL_pos
  have ht_sq : t ^ 2 = s * gaussLen α' ^ 2 := by dsimp only [t]; rw [mul_pow, Real.sq_sqrt hs.le]
  have hρ_ge1 : 1 ≤ ρ := by dsimp only [ρ]; rw [one_le_div hα]; exact Complex.re_le_norm α'
  have hρ_pos : 0 < ρ := by linarith
  have h4sα : ‖4 * ((s : ℂ) * α')‖ = 4 * t ^ 2 / ρ := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hs.le,
      ht_sq, gaussLen_sq_eq hα]; dsimp only [ρ]; field_simp [hα.ne', hαn.ne']
  have hsd_pos : 0 < sd Ω x := (sd_positive hΩ.2.2.1 (Collar.exterior_nonempty hΩ)).mpr hx
  have hsd_rc : |sd Ω x| ≤ G.r_c := by rw [abs_of_pos hsd_pos]; linarith [G.hr₁_rc]
  have hret_fr : retract Ω x ∈ frontier Ω := (G.hcol x hsd_rc).2.2
  have hnx : ‖normal Ω x‖ = 1 := (G.hcol x hsd_rc).2.1
  have hnorm_ret : normal Ω (retract Ω x) = normal Ω x := normal_retract_eq_of_collar hΩ G.hcol hsd_rc
  have hr_le_r1h : ‖y_b - retract Ω x‖ ≤ G.r₁ / 2 := by
    have hsub : y_b - retract Ω x = (y_b - x) - sd Ω x • normal Ω x := by unfold retract; module
    rw [hsub]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, hnx, mul_one, Real.norm_of_nonneg hsd_pos.le]; linarith
  have hr_le_rg : ‖y_b - retract Ω x‖ ≤ G.r_g := by linarith [G.hr₁_rg, G.hr₁]
  have hql := G.hquad_lip (retract Ω x) hret_fr y_b hy_b hr_le_rg
  have h34 := norm_sq_boundary_ge_three_fourths (by linarith [G.hC_g]) G.hCg_rg hsd_pos.le hnx hnorm_ret hr_le_rg hql.1
  have hd0_nn : 0 ≤ d₀ := Real.sqrt_nonneg _
  have hd0_sq : d₀ ^ 2 = ‖y_b - retract Ω x‖ ^ 2 + (sd Ω x) ^ 2 := Real.sq_sqrt (by positivity)
  have hd0_le1 : d₀ ≤ 1 := by
    refine le_of_sq_le_sq ?_ zero_le_one
    have h1 : ‖y_b - retract Ω x‖ ^ 2 ≤ (G.r₁ / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hr_le_r1h 2
    have h2 : (sd Ω x) ^ 2 ≤ (G.r₁ / 4) ^ 2 := pow_le_pow_left₀ hsd_pos.le hsdx.le 2
    have hr1_sq : G.r₁ ^ 2 ≤ 1 := pow_le_one₀ G.hr₁.le G.hr₁_one
    rw [hd0_sq]; linarith [show (G.r₁ / 2) ^ 2 + (G.r₁ / 4) ^ 2 = (5 / 16 : ℝ) * G.r₁ ^ 2 by ring]
  have hybx_le : ‖y_b - x‖ ≤ 2 * d₀ := by
    have hsub : y_b - x = (y_b - retract Ω x) + sd Ω x • normal Ω x := by unfold retract; module
    have h1 : ‖y_b - x‖ ≤ ‖y_b - retract Ω x‖ + sd Ω x := by
      rw [hsub]; refine (norm_add_le _ _).trans ?_; rw [norm_smul, hnx, mul_one, Real.norm_of_nonneg hsd_pos.le]
    refine le_of_sq_le_sq ?_ (by positivity)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [mul_pow, hd0_sq]; nlinarith [sq_nonneg (‖y_b - retract Ω x‖ - sd Ω x)]
  have href_le : ‖y_b - reflectPt Ω x‖ ≤ 2 * d₀ := by
    have hsub : y_b - reflectPt Ω x = (y_b - retract Ω x) - sd Ω x • normal Ω x := by unfold reflectPt retract; module
    have h1 : ‖y_b - reflectPt Ω x‖ ≤ ‖y_b - retract Ω x‖ + sd Ω x := by
      rw [hsub]; refine (norm_sub_le _ _).trans ?_; rw [norm_smul, hnx, mul_one, Real.norm_of_nonneg hsd_pos.le]
    refine le_of_sq_le_sq ?_ (by positivity)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [mul_pow, hd0_sq]; nlinarith [sq_nonneg (‖y_b - retract Ω x‖ - sd Ω x)]
  have hre_gen : ∀ p : V (n + 1), (3 / 4 : ℝ) * d₀ ^ 2 ≤ ‖y_b - p‖ ^ 2 →
      3 * d₀ ^ 2 / (16 * t ^ 2) ≤ (((4 * ((s : ℂ) * α'))⁻¹ * ((‖y_b - p‖ ^ 2 : ℝ) : ℂ))).re := fun p hp => by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.inv_re, Complex.normSq_eq_norm_sq, h4sα]
    have h4re : (4 * ((s : ℂ) * α')).re = 4 * s * α'.re := by simp; ring
    rw [h4re, ht_sq, gaussLen_sq_eq hα]
    have hsimp : 4 * s * α'.re / (4 * (s * (‖α'‖ * (‖α'‖ / α'.re))) / ρ) ^ 2 * ‖y_b - p‖ ^ 2 =
        ‖y_b - p‖ ^ 2 / (4 * (s * (‖α'‖ * (‖α'‖ / α'.re)))) := by
      dsimp only [ρ]; field_simp [hs.ne', hα.ne', hαn.ne']
    rw [hsimp]
    calc 3 * d₀ ^ 2 / (16 * (s * (‖α'‖ * (‖α'‖ / α'.re))))
        = ((3 / 4 : ℝ) * d₀ ^ 2) / (4 * (s * (‖α'‖ * (‖α'‖ / α'.re)))) := by ring
      _ ≤ ‖y_b - p‖ ^ 2 / (4 * (s * (‖α'‖ * (‖α'‖ / α'.re)))) :=
          div_le_div_of_nonneg_right hp (by positivity)
  have hre1 : 3 * d₀ ^ 2 / (16 * t ^ 2) ≤ (q₁ 0).re := by
    dsimp only [q₁]; rw [chartSurf_zero]; exact hre_gen x (by rw [hd0_sq]; exact h34.1)
  have hre2 : 3 * d₀ ^ 2 / (16 * t ^ 2) ≤ (q₂ 0).re := by
    dsimp only [q₂]; rw [chartSurf_zero]; exact hre_gen (reflectPt Ω x) (by rw [hd0_sq]; exact h34.2)
  have hsq1 := chart_sq_dist_C2_bound hΩ hy_b ch (G.hB_nn 2) hB2 x
  have hsq2 := chart_sq_dist_C2_bound hΩ hy_b ch (G.hB_nn 2) hB2 (reflectPt Ω x)
  have hΔp := chart_diff_sq_C2_bound hΩ G hx hsdx.le hy_b hxy.le ch hB2
  have hq1_cd : ContDiffAt ℝ ∞ q₁ 0 := contDiffAt_const.mul hsq1.1
  have hq2_cd : ContDiffAt ℝ ∞ q₂ 0 := contDiffAt_const.mul hsq2.1
  have hq1_mul := iteratedFDeriv_two_const_mul_bound ((4 * ((s : ℂ) * α'))⁻¹) hsq1.1
  have hq2_mul := iteratedFDeriv_two_const_mul_bound ((4 * ((s : ℂ) * α'))⁻¹) hsq2.1
  have hΔq_eq : (fun u => q₂ u - q₁ u) = fun u => (4 * ((s : ℂ) * α'))⁻¹ *
      ((‖chartSurf ch u - reflectPt Ω x‖ ^ 2 - ‖chartSurf ch u - x‖ ^ 2 : ℝ) : ℂ) := by
    ext u; dsimp only [q₁, q₂]; push_cast; ring
  have hΔq_mul := iteratedFDeriv_two_const_mul_bound ((4 * ((s : ℂ) * α'))⁻¹) hΔp.1
  have hQ1_bd : ∀ (p : V (n + 1)), ‖y_b - p‖ ≤ 2 * d₀ →
      ‖(4 * ((s : ℂ) * α'))⁻¹‖ * (2 * ‖y_b - p‖) ≤ ρ * t⁻¹ * (d₀ / t) ∧
      ‖(4 * ((s : ℂ) * α'))⁻¹‖ * (2 * (1 + G.B 2 * ‖y_b - p‖)) ≤ C_q * ρ * t⁻¹ ^ 2 := fun p hp => by
    rw [norm_inv, h4sα]
    constructor
    · calc (4 * t ^ 2 / ρ)⁻¹ * (2 * ‖y_b - p‖)
          ≤ (4 * t ^ 2 / ρ)⁻¹ * (2 * (2 * d₀)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = ρ * t⁻¹ * (d₀ / t) := by field_simp [ht_pos.ne', hρ_pos.ne']; ring
    · have hB_le : 2 * (1 + G.B 2 * ‖y_b - p‖) ≤ 2 * (1 + 2 * G.B 2) := by
        have h1 : G.B 2 * ‖y_b - p‖ ≤ G.B 2 * 2 :=
          mul_le_mul_of_nonneg_left (hp.trans (by linarith)) (G.hB_nn 2)
        linarith
      calc (4 * t ^ 2 / ρ)⁻¹ * (2 * (1 + G.B 2 * ‖y_b - p‖))
          ≤ (4 * t ^ 2 / ρ)⁻¹ * (2 * (1 + 2 * G.B 2)) := mul_le_mul_of_nonneg_left hB_le (by positivity)
        _ = C_q * ρ * t⁻¹ ^ 2 := by dsimp only [C_q]; field_simp [ht_pos.ne', hρ_pos.ne']; ring
  have hq1_1 : ‖fderiv ℝ q₁ 0‖ ≤ ρ * t⁻¹ * (d₀ / t) :=
    hq1_mul.1.trans ((mul_le_mul_of_nonneg_left hsq1.2.1 (norm_nonneg _)).trans (hQ1_bd x hybx_le).1)
  have hq1_2 : ‖iteratedFDeriv ℝ 2 q₁ 0‖ ≤ C_q * ρ * t⁻¹ ^ 2 :=
    hq1_mul.2.trans ((mul_le_mul_of_nonneg_left hsq1.2.2 (norm_nonneg _)).trans (hQ1_bd x hybx_le).2)
  have hq2_1 : ‖fderiv ℝ q₂ 0‖ ≤ ρ * t⁻¹ * (d₀ / t) :=
    hq2_mul.1.trans ((mul_le_mul_of_nonneg_left hsq2.2.1 (norm_nonneg _)).trans (hQ1_bd (reflectPt Ω x) href_le).1)
  have hq2_2 : ‖iteratedFDeriv ℝ 2 q₂ 0‖ ≤ C_q * ρ * t⁻¹ ^ 2 :=
    hq2_mul.2.trans ((mul_le_mul_of_nonneg_left hsq2.2.2 (norm_nonneg _)).trans (hQ1_bd (reflectPt Ω x) href_le).2)
  have hδ0 : ‖q₂ 0 - q₁ 0‖ ≤ G.C_g * ρ * t * (d₀ / t) ^ 3 := by
    have h1 := congrFun hΔq_eq 0
    rw [h1, norm_mul, norm_inv, h4sα]
    calc (4 * t ^ 2 / ρ)⁻¹ * _ ≤ (4 * t ^ 2 / ρ)⁻¹ * (4 * G.C_g * d₀ ^ 3) :=
          mul_le_mul_of_nonneg_left hΔp.2.1 (by positivity)
      _ = G.C_g * ρ * t * (d₀ / t) ^ 3 := by field_simp [ht_pos.ne', hρ_pos.ne']
  have hδ1 : ‖fderiv ℝ (fun u => q₂ u - q₁ u) 0‖ ≤ G.C_g * ρ * (d₀ / t) ^ 2 := by
    rw [hΔq_eq]
    refine hΔq_mul.1.trans ?_; rw [norm_inv, h4sα]
    calc (4 * t ^ 2 / ρ)⁻¹ * _ ≤ (4 * t ^ 2 / ρ)⁻¹ * (4 * G.C_g * d₀ ^ 2) :=
          mul_le_mul_of_nonneg_left hΔp.2.2.1 (by positivity)
      _ = G.C_g * ρ * (d₀ / t) ^ 2 := by field_simp [ht_pos.ne', hρ_pos.ne']
  have hδ2 : ‖iteratedFDeriv ℝ 2 (fun u => q₂ u - q₁ u) 0‖ ≤ G.B 2 * ρ * t⁻¹ * (d₀ / t) := by
    rw [hΔq_eq]
    refine hΔq_mul.2.trans ?_; rw [norm_inv, h4sα]
    calc (4 * t ^ 2 / ρ)⁻¹ * _ ≤ (4 * t ^ 2 / ρ)⁻¹ * (4 * G.B 2 * d₀) :=
          mul_le_mul_of_nonneg_left hΔp.2.2.2 (by positivity)
      _ = G.B 2 * ρ * t⁻¹ * (d₀ / t) := by field_simp [ht_pos.ne', hρ_pos.ne']
  have hCq_nn : 0 ≤ C_q := by dsimp only [C_q]; have := G.hB_nn 2; positivity
  have hE1_raw := iteratedFDeriv_two_cexp_neg_bound hq1_cd (by positivity) (by positivity) hq1_1 hq1_2 hre1
  have hΔE_raw := iteratedFDeriv_two_cexp_diff_bound hq1_cd hq2_cd
    (by have := G.hC_g; positivity) (by have := G.hC_g; positivity) (by have := G.hB_nn 2; positivity)
    (by positivity) (by positivity) hre1 hre2 hδ0 hδ1 hδ2 hq1_1 hq2_1 hq2_2
  have hexp3_eq : Real.exp (-(3 * d₀ ^ 2 / (16 * t ^ 2))) = exp3 := by dsimp only [exp3]; congr 1; ring
  rw [hexp3_eq] at hE1_raw hΔE_raw
  have hexp3_pos : 0 < exp3 := Real.exp_pos _
  have hCg_pos : 0 < G.C_g := by linarith [G.hC_g]
  have hB2_nn : 0 ≤ G.B 2 := G.hB_nn 2
  have hCq_le_K : C_q ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hB2_le_K : G.B 2 ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hCgC_le_K : G.C_g * (C_q + 2) ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hCg_le_K : G.C_g ≤ K :=
    (le_mul_of_one_le_right hCg_pos.le (by linarith : (1 : ℝ) ≤ C_q + 2)).trans hCgC_le_K
  have hρ_le2 : ρ ≤ ρ ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hρ_pos.le hρ_ge1
  have hρ_le3 : ρ ≤ ρ ^ 3 := by
    rw [show ρ ^ 3 = ρ * ρ ^ 2 by ring]; exact le_mul_of_one_le_right hρ_pos.le (one_le_pow₀ hρ_ge1)
  have hρ2_le3 : ρ ^ 2 ≤ ρ ^ 3 := by
    rw [show ρ ^ 3 = ρ ^ 2 * ρ by ring]; exact le_mul_of_one_le_right (sq_nonneg ρ) hρ_ge1
  have hΔp0_real : |‖y_b - reflectPt Ω x‖ ^ 2 - ‖y_b - x‖ ^ 2| ≤ 4 * G.C_g * d₀ ^ 3 := by
    have h1 := hΔp.2.1
    dsimp only at h1
    rw [chartSurf_zero, Complex.norm_real, Real.norm_eq_abs] at h1
    exact h1
  refine ⟨⟨hq1_cd.neg.cexp, hE1_raw.1, ?_, ?_⟩,
    ⟨hq1_cd.neg.cexp.sub hq2_cd.neg.cexp, ?_, ?_, ?_⟩,
    ?_, hd0_le1, hybx_le, href_le, hΔp0_real⟩
  · -- fderiv E₁
    refine hE1_raw.2.1.trans ?_
    have h1 := mul_le_mul_of_nonneg_right hK_ge1 (show 0 ≤ ρ * t⁻¹ * (d₀ / t) * exp3 by positivity)
    linarith
  · -- iteratedFDeriv 2 E₁
    refine hE1_raw.2.2.trans ?_
    have h1 : C_q * ρ * t⁻¹ ^ 2 + (ρ * t⁻¹ * (d₀ / t)) ^ 2 ≤ K * ρ ^ 2 * t⁻¹ ^ 2 * (1 + (d₀ / t) ^ 2) := by
      have ha : C_q * ρ * t⁻¹ ^ 2 ≤ K * ρ ^ 2 * t⁻¹ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul hCq_le_K hρ_le2 hρ_pos.le (by linarith)) (by positivity)
      have hb : (ρ * t⁻¹ * (d₀ / t)) ^ 2 ≤ K * ρ ^ 2 * t⁻¹ ^ 2 * (d₀ / t) ^ 2 := by
        rw [show (ρ * t⁻¹ * (d₀ / t)) ^ 2 = 1 * (ρ ^ 2 * t⁻¹ ^ 2 * (d₀ / t) ^ 2) by ring,
          show K * ρ ^ 2 * t⁻¹ ^ 2 * (d₀ / t) ^ 2 = K * (ρ ^ 2 * t⁻¹ ^ 2 * (d₀ / t) ^ 2) by ring]
        exact mul_le_mul_of_nonneg_right hK_ge1 (by positivity)
      linarith
    exact mul_le_mul_of_nonneg_right h1 hexp3_pos.le
  · -- ΔE 0
    refine hΔE_raw.1.trans ?_
    have h1 := mul_le_mul_of_nonneg_right hCg_le_K (show 0 ≤ ρ * t * (d₀ / t) ^ 3 * exp3 by positivity)
    linarith
  · -- fderiv ΔE
    refine hΔE_raw.2.1.trans ?_
    have h1 : G.C_g * ρ * (d₀ / t) ^ 2 + G.C_g * ρ * t * (d₀ / t) ^ 3 * (ρ * t⁻¹ * (d₀ / t)) ≤
        K * ρ ^ 2 * ((d₀ / t) ^ 2 + (d₀ / t) ^ 4) := by
      have hsimp : G.C_g * ρ * t * (d₀ / t) ^ 3 * (ρ * t⁻¹ * (d₀ / t)) = G.C_g * ρ ^ 2 * (d₀ / t) ^ 4 := by
        field_simp [ht_pos.ne']
      rw [hsimp]
      have ha : G.C_g * ρ * (d₀ / t) ^ 2 ≤ K * ρ ^ 2 * (d₀ / t) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul hCg_le_K hρ_le2 hρ_pos.le (by linarith)) (by positivity)
      have hb : G.C_g * ρ ^ 2 * (d₀ / t) ^ 4 ≤ K * ρ ^ 2 * (d₀ / t) ^ 4 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCg_le_K (sq_nonneg ρ)) (by positivity)
      linarith
    exact mul_le_mul_of_nonneg_right h1 hexp3_pos.le
  · -- iteratedFDeriv 2 ΔE
    refine hΔE_raw.2.2.trans ?_
    have hsimp : G.B 2 * ρ * t⁻¹ * (d₀ / t) + G.C_g * ρ * t * (d₀ / t) ^ 3 * (C_q * ρ * t⁻¹ ^ 2) +
        2 * (G.C_g * ρ * (d₀ / t) ^ 2) * (ρ * t⁻¹ * (d₀ / t)) +
        G.C_g * ρ * t * (d₀ / t) ^ 3 * (ρ * t⁻¹ * (d₀ / t)) ^ 2 =
        G.B 2 * ρ * t⁻¹ * (d₀ / t) ^ 1 + (G.C_g * (C_q + 2)) * ρ ^ 2 * t⁻¹ * (d₀ / t) ^ 3 +
        G.C_g * ρ ^ 3 * t⁻¹ * (d₀ / t) ^ 5 := by
      field_simp [ht_pos.ne']; ring
    rw [hsimp]
    have ha : G.B 2 * ρ * t⁻¹ * (d₀ / t) ^ 1 ≤ K * ρ ^ 3 * t⁻¹ * (d₀ / t) ^ 1 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul hB2_le_K hρ_le3 hρ_pos.le (by linarith)) (by positivity)) (by positivity)
    have hb : (G.C_g * (C_q + 2)) * ρ ^ 2 * t⁻¹ * (d₀ / t) ^ 3 ≤ K * ρ ^ 3 * t⁻¹ * (d₀ / t) ^ 3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul hCgC_le_K hρ2_le3 (sq_nonneg ρ) (by linarith)) (by positivity)) (by positivity)
    have hc : G.C_g * ρ ^ 3 * t⁻¹ * (d₀ / t) ^ 5 ≤ K * ρ ^ 3 * t⁻¹ * (d₀ / t) ^ 5 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCg_le_K (pow_nonneg hρ_pos.le 3)) (by positivity)) (by positivity)
    have hsum : G.B 2 * ρ * t⁻¹ * (d₀ / t) ^ 1 + (G.C_g * (C_q + 2)) * ρ ^ 2 * t⁻¹ * (d₀ / t) ^ 3 +
        G.C_g * ρ ^ 3 * t⁻¹ * (d₀ / t) ^ 5 ≤ K * ρ ^ 3 * t⁻¹ * ((d₀ / t) ^ 1 + (d₀ / t) ^ 3 + (d₀ / t) ^ 5) := by
      linarith
    exact mul_le_mul_of_nonneg_right hsum hexp3_pos.le
  · rw [Complex.norm_exp, Complex.neg_re]; dsimp only [exp3]; rw [neg_div]; exact Real.exp_le_exp.mpr (neg_le_neg hre2)

/-! ## Section 2: Subcase 2B Dirichlet collar cancellation trace bounds -/

/-- **Subcase 2B Dirichlet**: when `x ∈ Ω`, `sd Ω x < G.r₁ / 4`, `y_b ∈ frontier Ω`, `‖y_b - x‖ < G.r₁ / 4`,
and `y_b ∈ D`, tangent-plane cancellation yields sharp `O(t)`, `O(1)`, `O(t⁻¹)` `C^2` trace bounds and
`O(s⁻¹ t)` time-derivative trace bound. -/
theorem exists_trace_collar_dir_bound {Ω D : Set (V (n + 1))} (hΩ : Domain Ω) (G : HeatGeom Ω D) :
    ∃ C_cd : ℝ, 0 < C_cd ∧
      ∀ {α' : ℂ}, 0 < α'.re → gaussLen α' ≤ G.r₁ / 8 →
      ∀ {s : ℝ}, 0 < s → s ≤ 1 →
      ∀ {x y_b : V (n + 1)}, x ∈ Ω → sd Ω x < G.r₁ / 4 → y_b ∈ frontier Ω → ‖y_b - x‖ < G.r₁ / 4 →
      y_b ∈ D →
      ∀ (ch : BoundaryChart Ω y_b), ‖iteratedFDeriv ℝ 2 ch.φ 0‖ ≤ G.B 2 →
        let ρ : ℝ := ‖α'‖ / α'.re
        let t : ℝ := Real.sqrt s * gaussLen α'
        let d₀ : ℝ := Real.sqrt (‖y_b - retract Ω x‖ ^ 2 + (sd Ω x) ^ 2)
        let E_dec : ℝ := Real.exp (-(d₀ ^ 2) / (16 * t ^ 2))
        let G_norm : ℝ := (4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2)
        let g_y : V n → ℂ := fun u => partTraceVal Ω D (heatParamBase G α' s x) (chartSurf ch u)
        ‖g_y 0‖ ≤ C_cd * ρ * t * G_norm * E_dec ∧
        ‖fderiv ℝ g_y 0‖ ≤ C_cd * ρ ^ 2 * G_norm * E_dec ∧
        ‖iteratedFDeriv ℝ 2 g_y 0‖ ≤ C_cd * ρ ^ 3 * t⁻¹ * G_norm * E_dec ∧
        ‖partTraceVal Ω D (heatParamBaseDt G α' s x) y_b‖ ≤ C_cd * ρ ^ 2 * s⁻¹ * t * G_norm * E_dec := by
  obtain ⟨K, hK_ge1, hcol_exp⟩ := collar_exp_and_diff_C2_bounds hΩ G
  obtain ⟨A₁, hA₁, habs1⟩ := absorb_d0_pow 1
  obtain ⟨A₂, hA₂, habs2⟩ := absorb_d0_pow 2
  obtain ⟨A₃, hA₃, habs3⟩ := absorb_d0_pow 3
  obtain ⟨A₄, hA₄, habs4⟩ := absorb_d0_pow 4
  obtain ⟨A₅, hA₅, habs5⟩ := absorb_d0_pow 5
  let A : ℝ := max 1 (max (max A₁ A₂) (max (max A₃ A₄) A₅))
  have hA_ge1 : 1 ≤ A := le_max_left _ _
  have hA_pos : 0 < A := by linarith
  have hK_pos : 0 < K := by linarith
  let C_cd : ℝ := (3 + ((n + 1 : ℕ) : ℝ) / 2 + G.C_g) * K * A
  have hCcd_pos : 0 < C_cd := by dsimp only [C_cd]; have := G.hC_g; positivity
  refine ⟨C_cd, hCcd_pos, fun {α'} hα hL {s} hs hs1 {x y_b} hx hsdx hy_b hxy hyD ch hB2 => ?_⟩
  intro ρ t d₀ E_dec G_norm g_y
  have hα0 : α' ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hα; linarith
  have hαn : 0 < ‖α'‖ := norm_pos_iff.mpr hα0
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hsα0 : (s : ℂ) * α' ≠ 0 := mul_ne_zero hs0 hα0
  have hL_pos : 0 < gaussLen α' := gaussLen_pos hα
  have ht_pos : 0 < t := mul_pos (Real.sqrt_pos.mpr hs) hL_pos
  have ht_sq : t ^ 2 = s * gaussLen α' ^ 2 := by dsimp only [t]; rw [mul_pow, Real.sq_sqrt hs.le]
  have hρ_ge1 : 1 ≤ ρ := by dsimp only [ρ]; rw [one_le_div hα]; exact Complex.re_le_norm α'
  have hρ_pos : 0 < ρ := by linarith
  have hd0_nn : 0 ≤ d₀ := Real.sqrt_nonneg _
  have hEdec_pos : 0 < E_dec := Real.exp_pos _
  have hGnorm_pos : 0 < G_norm := by dsimp only [G_norm]; positivity
  obtain ⟨_, hΔE, hE2_0, _, hybx_le, _, hΔsq0⟩ := hcol_exp hα hL hs hs1 hx hsdx hy_b hxy ch hB2
  let G0 : ℂ := (4 * (Real.pi : ℂ) * ((s : ℂ) * α')) ^ (-((n + 1 : ℕ) : ℂ) / 2)
  have hG0_norm : ‖G0‖ = G_norm := norm_cGauss_prefactor (n + 1) hα hs
  let q₁ : V n → ℂ := fun u => (4 * ((s : ℂ) * α'))⁻¹ * ((‖chartSurf ch u - x‖ ^ 2 : ℝ) : ℂ)
  let q₂ : V n → ℂ := fun u => (4 * ((s : ℂ) * α'))⁻¹ * ((‖chartSurf ch u - reflectPt Ω x‖ ^ 2 : ℝ) : ℂ)
  let ΔE : V n → ℂ := fun u => Complex.exp (-q₁ u) - Complex.exp (-q₂ u)
  let exp3 : ℝ := Real.exp (-(3 * d₀ ^ 2) / (16 * t ^ 2))
  have hab1 : (d₀ / t) ^ 1 * exp3 ≤ A * E_dec :=
    (habs1 d₀ t hd0_nn ht_pos).trans (mul_le_mul_of_nonneg_right (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)) hEdec_pos.le)
  have hab2 : (d₀ / t) ^ 2 * exp3 ≤ A * E_dec :=
    (habs2 d₀ t hd0_nn ht_pos).trans (mul_le_mul_of_nonneg_right (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)) hEdec_pos.le)
  have hab3 : (d₀ / t) ^ 3 * exp3 ≤ A * E_dec :=
    (habs3 d₀ t hd0_nn ht_pos).trans (mul_le_mul_of_nonneg_right ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)) hEdec_pos.le)
  have hab4 : (d₀ / t) ^ 4 * exp3 ≤ A * E_dec :=
    (habs4 d₀ t hd0_nn ht_pos).trans (mul_le_mul_of_nonneg_right ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)) hEdec_pos.le)
  have hab5 : (d₀ / t) ^ 5 * exp3 ≤ A * E_dec :=
    (habs5 d₀ t hd0_nn ht_pos).trans (mul_le_mul_of_nonneg_right (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hEdec_pos.le)
  -- Local identity: near u = 0, chartSurf ch u ∈ D, locBump = 1, colBump = 1, partSign = -1!
  have hsd_pos : 0 < sd Ω x := (sd_positive hΩ.2.2.1 (Collar.exterior_nonempty hΩ)).mpr hx
  have hcol1 : colBump G (sd Ω x) = 1 :=
    (colBump G).one_of_mem_closedBall (by rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos hsd_pos]; exact hsdx.le)
  have hretD : retract Ω x ∈ D := (collar_same_partition hΩ G hx hsdx hy_b hxy).mpr hyD
  have hpsign : partSign D (retract Ω x) = -1 := by unfold partSign; simp only [hretD, ↓reduceIte]
  obtain ⟨hγ_cd, _, _, _⟩ := chartSurf_C2_props hΩ hy_b ch (G.hB_nn 2) hB2
  have hgy_ev : g_y =ᶠ[𝓝 (0 : V n)] fun u => G0 * ΔE u := by
    have hcont : ContinuousAt (chartSurf ch) 0 := hγ_cd.continuous.continuousAt
    have h1 : ∀ᶠ u : V n in 𝓝 (0 : V n), ‖u‖ < ch.r :=
      continuous_norm.continuousAt.eventually (gt_mem_nhds (by simpa using ch.hr_pos))
    have h2 : ∀ᶠ u : V n in 𝓝 (0 : V n), |ch.φ u| < ch.r :=
      ch.hφ_smooth.continuous.abs.continuousAt.eventually (gt_mem_nhds (by simpa [ch.hφ_zero] using ch.hr_pos))
    have h3 : ∀ᶠ u : V n in 𝓝 (0 : V n), ‖chartSurf ch u - y_b‖ < G.δ_sep :=
      (hcont.sub continuousAt_const).norm.eventually (gt_mem_nhds (by simpa [chartSurf_zero] using G.hδ_sep))
    have h4 : ∀ᶠ u : V n in 𝓝 (0 : V n), ‖chartSurf ch u - x‖ < G.r₁ / 4 :=
      (hcont.sub continuousAt_const).norm.eventually (gt_mem_nhds (by simpa [chartSurf_zero] using hxy))
    filter_upwards [h1, h2, h3, h4] with u hu1 hu2 hu3 hu4
    have hfr : chartSurf ch u ∈ frontier Ω :=
      (ch.hmem_fr u (by rw [mem_ball, dist_zero_right]; exact hu1) (ch.φ u) (abs_lt.mp hu2)).mpr rfl
    have huD : chartSurf ch u ∈ D := by
      by_contra hnotD
      have hge := G.hsep y_b hyD (chartSurf ch u) ⟨hfr, hnotD⟩
      rw [norm_sub_rev] at hge; linarith
    have hloc1 : locBump G (chartSurf ch u - x) = 1 :=
      (locBump G).one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right]; exact hu4.le)
    dsimp only [g_y, partTraceVal]; simp only [huD, ↓reduceIte]
    unfold heatParamBase
    rw [hloc1, hcol1, hpsign]
    dsimp only [G0, ΔE, q₁, q₂, cGauss]
    have he1 : -((‖chartSurf ch u - x‖ ^ 2 : ℝ) : ℂ) / (4 * ((s : ℂ) * α')) =
        -((4 * ((s : ℂ) * α'))⁻¹ * ((‖chartSurf ch u - x‖ ^ 2 : ℝ) : ℂ)) := by ring
    have he2 : -((‖chartSurf ch u - reflectPt Ω x‖ ^ 2 : ℝ) : ℂ) / (4 * ((s : ℂ) * α')) =
        -((4 * ((s : ℂ) * α'))⁻¹ * ((‖chartSurf ch u - reflectPt Ω x‖ ^ 2 : ℝ) : ℂ)) := by ring
    rw [he1, he2]; push_cast; ring
  have hmul := iteratedFDeriv_two_const_mul_bound G0 hΔE.1
  have hΔE0_le : ‖ΔE 0‖ ≤ K * A * ρ * t * E_dec := by
    refine hΔE.2.1.trans ?_
    calc K * ρ * t * (d₀ / t) ^ 3 * exp3
        = K * ρ * t * ((d₀ / t) ^ 3 * exp3) := by ring
      _ ≤ K * ρ * t * (A * E_dec) := mul_le_mul_of_nonneg_left hab3 (by positivity)
      _ = K * A * ρ * t * E_dec := by ring
  have hΔE1_le : ‖fderiv ℝ ΔE 0‖ ≤ 2 * K * A * ρ ^ 2 * E_dec := by
    refine hΔE.2.2.1.trans ?_
    rw [show K * ρ ^ 2 * ((d₀ / t) ^ 2 + (d₀ / t) ^ 4) * exp3 =
      K * ρ ^ 2 * ((d₀ / t) ^ 2 * exp3 + (d₀ / t) ^ 4 * exp3) by ring]
    calc _ ≤ K * ρ ^ 2 * (A * E_dec + A * E_dec) := mul_le_mul_of_nonneg_left (add_le_add hab2 hab4) (by positivity)
      _ = 2 * K * A * ρ ^ 2 * E_dec := by ring
  have hΔE2_le : ‖iteratedFDeriv ℝ 2 ΔE 0‖ ≤ 3 * K * A * ρ ^ 3 * t⁻¹ * E_dec := by
    refine hΔE.2.2.2.trans ?_
    rw [show K * ρ ^ 3 * t⁻¹ * ((d₀ / t) ^ 1 + (d₀ / t) ^ 3 + (d₀ / t) ^ 5) * exp3 =
      K * ρ ^ 3 * t⁻¹ * ((d₀ / t) ^ 1 * exp3 + (d₀ / t) ^ 3 * exp3 + (d₀ / t) ^ 5 * exp3) by ring]
    calc _ ≤ K * ρ ^ 3 * t⁻¹ * (A * E_dec + A * E_dec + A * E_dec) :=
          mul_le_mul_of_nonneg_left (add_le_add (add_le_add hab1 hab3) hab5) (by positivity)
      _ = 3 * K * A * ρ ^ 3 * t⁻¹ * E_dec := by ring
  have h3KA_le : 3 * K * A ≤ C_cd := by
    dsimp only [C_cd]
    have h1 : (3 : ℝ) ≤ 3 + ((n + 1 : ℕ) : ℝ) / 2 + G.C_g := by
      have := G.hC_g; linarith [show (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / 2 by positivity]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hK_pos.le) hA_pos.le
  have hKA_nn : 0 ≤ K * A := mul_nonneg hK_pos.le hA_pos.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hgy_ev.eq_of_nhds, norm_mul, hG0_norm]
    calc G_norm * ‖ΔE 0‖ ≤ G_norm * (K * A * ρ * t * E_dec) := mul_le_mul_of_nonneg_left hΔE0_le hGnorm_pos.le
      _ = (K * A) * (ρ * t * G_norm * E_dec) := by ring
      _ ≤ C_cd * (ρ * t * G_norm * E_dec) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = C_cd * ρ * t * G_norm * E_dec := by ring
  · rw [hgy_ev.fderiv_eq]
    refine hmul.1.trans ?_; rw [hG0_norm]
    calc G_norm * ‖fderiv ℝ ΔE 0‖ ≤ G_norm * (2 * K * A * ρ ^ 2 * E_dec) := mul_le_mul_of_nonneg_left hΔE1_le hGnorm_pos.le
      _ = (2 * K * A) * (ρ ^ 2 * G_norm * E_dec) := by ring
      _ ≤ C_cd * (ρ ^ 2 * G_norm * E_dec) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = C_cd * ρ ^ 2 * G_norm * E_dec := by ring
  · rw [(hgy_ev.iteratedFDeriv ℝ 2).eq_of_nhds]
    refine hmul.2.trans ?_; rw [hG0_norm]
    calc G_norm * ‖iteratedFDeriv ℝ 2 ΔE 0‖ ≤ G_norm * (3 * K * A * ρ ^ 3 * t⁻¹ * E_dec) :=
          mul_le_mul_of_nonneg_left hΔE2_le hGnorm_pos.le
      _ = (3 * K * A) * (ρ ^ 3 * t⁻¹ * G_norm * E_dec) := by ring
      _ ≤ C_cd * (ρ ^ 3 * t⁻¹ * G_norm * E_dec) := mul_le_mul_of_nonneg_right h3KA_le (by positivity)
      _ = C_cd * ρ ^ 3 * t⁻¹ * G_norm * E_dec := by ring
  · -- Time derivative at y_b: exact cancellation!
    have hloc1 : locBump G (y_b - x) = 1 :=
      (locBump G).one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right]; exact hxy.le)
    dsimp only [partTraceVal]; simp only [hyD, ↓reduceIte]
    unfold heatParamBaseDt
    rw [hloc1, hcol1, hpsign]
    have hsplit : ((1 : ℝ) : ℂ) * (α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (y_b - x)) +
        ((1 * 1 * (-1 : ℝ) : ℝ) : ℂ) * (α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (y_b - reflectPt Ω x)) =
        G0 * ((-((n + 1 : ℕ) : ℂ) / (2 * (s : ℂ))) * ΔE 0 +
          (4 * (s : ℂ) ^ 2 * α')⁻¹ * (((‖y_b - x‖ ^ 2 : ℝ) : ℂ) * ΔE 0 -
            ((‖y_b - reflectPt Ω x‖ ^ 2 - ‖y_b - x‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-q₂ 0))) := by
      rw [cGauss_lap (n + 1) hsα0 (y_b - x), cGauss_lap (n + 1) hsα0 (y_b - reflectPt Ω x)]
      dsimp only [G0, ΔE, q₁, q₂, cGauss]
      rw [chartSurf_zero]
      have he1 : -((‖y_b - x‖ ^ 2 : ℝ) : ℂ) / (4 * ((s : ℂ) * α')) =
          -((4 * ((s : ℂ) * α'))⁻¹ * ((‖y_b - x‖ ^ 2 : ℝ) : ℂ)) := by ring
      have he2 : -((‖y_b - reflectPt Ω x‖ ^ 2 : ℝ) : ℂ) / (4 * ((s : ℂ) * α')) =
          -((4 * ((s : ℂ) * α'))⁻¹ * ((‖y_b - reflectPt Ω x‖ ^ 2 : ℝ) : ℂ)) := by ring
      rw [he1, he2]; push_cast; field_simp [hs0, hα0]; ring
    rw [hsplit, norm_mul, hG0_norm]
    have h4s2α : ‖(4 * (s : ℂ) ^ 2 * α')⁻¹‖ = ρ / (4 * s * t ^ 2) := by
      rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.le,
        ht_sq, gaussLen_sq_eq hα]
      dsimp only [ρ]; field_simp [hs.ne', hα.ne', hαn.ne']
    have hρ_le2 : ρ ≤ ρ ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hρ_pos.le hρ_ge1
    have ht1 : ‖(-((n + 1 : ℕ) : ℂ) / (2 * (s : ℂ))) * ΔE 0‖ ≤ (((n + 1 : ℕ) : ℝ) / 2) * K * A * ρ ^ 2 * s⁻¹ * t * E_dec := by
      rw [norm_mul, norm_div, norm_neg, Complex.norm_natCast, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hs.le]
      calc ((n + 1 : ℕ) : ℝ) / (2 * s) * ‖ΔE 0‖
          ≤ ((n + 1 : ℕ) : ℝ) / (2 * s) * (K * A * ρ * t * E_dec) := mul_le_mul_of_nonneg_left hΔE0_le (by positivity)
        _ = (((n + 1 : ℕ) : ℝ) / 2) * K * A * ρ * s⁻¹ * t * E_dec := by field_simp [hs.ne']
        _ ≤ (((n + 1 : ℕ) : ℝ) / 2) * K * A * ρ ^ 2 * s⁻¹ * t * E_dec :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hρ_le2 (by positivity)) (by positivity)) ht_pos.le) hEdec_pos.le
    have ht2 : ‖(4 * (s : ℂ) ^ 2 * α')⁻¹ * (((‖y_b - x‖ ^ 2 : ℝ) : ℂ) * ΔE 0 -
        ((‖y_b - reflectPt Ω x‖ ^ 2 - ‖y_b - x‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-q₂ 0))‖ ≤
        (K + G.C_g) * A * ρ ^ 2 * s⁻¹ * t * E_dec := by
      rw [norm_mul, h4s2α]
      have hsub_le : ‖((‖y_b - x‖ ^ 2 : ℝ) : ℂ) * ΔE 0 -
          ((‖y_b - reflectPt Ω x‖ ^ 2 - ‖y_b - x‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-q₂ 0)‖ ≤
          4 * d₀ ^ 2 * (K * ρ * t * (d₀ / t) ^ 3 * exp3) + 4 * G.C_g * d₀ ^ 3 * exp3 := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
          have hsq : ‖y_b - x‖ ^ 2 ≤ 4 * d₀ ^ 2 := by
            have := pow_le_pow_left₀ (norm_nonneg _) hybx_le 2; linarith
          exact mul_le_mul hsq hΔE.2.1 (norm_nonneg _) (by positivity)
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul hΔsq0 hE2_0 (norm_nonneg _) (by have := G.hC_g; positivity)
      refine (mul_le_mul_of_nonneg_left hsub_le (by positivity)).trans ?_
      have hrew1 : ρ / (4 * s * t ^ 2) * (4 * d₀ ^ 2 * (K * ρ * t * (d₀ / t) ^ 3 * exp3)) =
          K * ρ ^ 2 * s⁻¹ * t * ((d₀ / t) ^ 5 * exp3) := by field_simp [hs.ne', ht_pos.ne']
      have hrew2 : ρ / (4 * s * t ^ 2) * (4 * G.C_g * d₀ ^ 3 * exp3) =
          G.C_g * ρ * s⁻¹ * t * ((d₀ / t) ^ 3 * exp3) := by field_simp [hs.ne', ht_pos.ne']
      rw [mul_add, hrew1, hrew2]
      have ha : K * ρ ^ 2 * s⁻¹ * t * ((d₀ / t) ^ 5 * exp3) ≤ K * A * ρ ^ 2 * s⁻¹ * t * E_dec := by
        have := mul_le_mul_of_nonneg_left hab5 (show 0 ≤ K * ρ ^ 2 * s⁻¹ * t by positivity); linarith
      have hb : G.C_g * ρ * s⁻¹ * t * ((d₀ / t) ^ 3 * exp3) ≤ G.C_g * A * ρ ^ 2 * s⁻¹ * t * E_dec := by
        calc _ ≤ G.C_g * ρ * s⁻¹ * t * (A * E_dec) := mul_le_mul_of_nonneg_left hab3 (by have := G.hC_g; positivity)
          _ = G.C_g * A * ρ * s⁻¹ * t * E_dec := by ring
          _ ≤ G.C_g * A * ρ ^ 2 * s⁻¹ * t * E_dec :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hρ_le2 (by have := G.hC_g; positivity)) (by positivity)) ht_pos.le) hEdec_pos.le
      linarith
    have hsum : ‖(-((n + 1 : ℕ) : ℂ) / (2 * (s : ℂ))) * ΔE 0 +
        (4 * (s : ℂ) ^ 2 * α')⁻¹ * (((‖y_b - x‖ ^ 2 : ℝ) : ℂ) * ΔE 0 -
          ((‖y_b - reflectPt Ω x‖ ^ 2 - ‖y_b - x‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-q₂ 0))‖ ≤
        C_cd * ρ ^ 2 * s⁻¹ * t * E_dec := by
      refine (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans ?_)
      have hcoef : (((n + 1 : ℕ) : ℝ) / 2) * K * A + (K + G.C_g) * A ≤ C_cd := by
        dsimp only [C_cd]
        have hCgK : G.C_g ≤ G.C_g * K := le_mul_of_one_le_right (by linarith [G.hC_g]) hK_ge1
        have h1 : (((n + 1 : ℕ) : ℝ) / 2) * K + K + G.C_g ≤ (3 + ((n + 1 : ℕ) : ℝ) / 2 + G.C_g) * K := by
          linarith [show 0 ≤ K by linarith]
        have h2 := mul_le_mul_of_nonneg_right h1 hA_pos.le
        linarith
      have h1 := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ ρ ^ 2 * s⁻¹ * t * E_dec by positivity)
      linarith
    calc G_norm * _ ≤ G_norm * (C_cd * ρ ^ 2 * s⁻¹ * t * E_dec) := mul_le_mul_of_nonneg_left hsum hGnorm_pos.le
      _ = C_cd * ρ ^ 2 * s⁻¹ * t * G_norm * E_dec := by ring

/-! ## Section 3: Subcase 2B Neumann collar cancellation trace bounds -/

/-- Helper 2B.3a: Time-derivative Neumann trace bound at `y_b ∉ D` in the collar regime. -/
private theorem collar_neu_dt_bound {Ω D : Set (V (n + 1))} (hΩ : Domain Ω) (G : HeatGeom Ω D) :
    ∃ C_ndt : ℝ, 0 < C_ndt ∧
      ∀ {α' : ℂ}, 0 < α'.re → gaussLen α' ≤ G.r₁ / 8 →
      ∀ {s : ℝ}, 0 < s → s ≤ 1 →
      ∀ {x y_b : V (n + 1)}, x ∈ Ω → sd Ω x < G.r₁ / 4 → y_b ∈ frontier Ω → ‖y_b - x‖ < G.r₁ / 4 →
      y_b ∉ D →
      ∀ (ch : BoundaryChart Ω y_b), ‖iteratedFDeriv ℝ 2 ch.φ 0‖ ≤ G.B 2 →
        let ρ : ℝ := ‖α'‖ / α'.re
        let t : ℝ := Real.sqrt s * gaussLen α'
        let d₀ : ℝ := Real.sqrt (‖y_b - retract Ω x‖ ^ 2 + (sd Ω x) ^ 2)
        let E_dec : ℝ := Real.exp (-(d₀ ^ 2) / (16 * t ^ 2))
        let G_norm : ℝ := (4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2)
        ‖partTraceVal Ω D (heatParamBaseDt G α' s x) y_b‖ ≤ C_ndt * ρ ^ 3 * s⁻¹ * G_norm * E_dec := by
  obtain ⟨K, hK_ge1, hcol_exp⟩ := collar_exp_and_diff_C2_bounds hΩ G
  obtain ⟨A₂, hA₂, habs2⟩ := absorb_d0_pow 2
  obtain ⟨A₄, hA₄, habs4⟩ := absorb_d0_pow 4
  obtain ⟨A₆, hA₆, habs6⟩ := absorb_d0_pow 6
  let A : ℝ := max 1 (max A₂ (max A₄ A₆))
  have hA_ge1 : 1 ≤ A := le_max_left _ _
  have hA_pos : 0 < A := by linarith
  have hK_pos : 0 < K := by linarith
  let C_ndt : ℝ := (1 + ((n + 1 : ℕ) : ℝ) / 2) * (G.C_g + K) * A + 2 * (G.C_g + K) * A
  have hCndt_pos : 0 < C_ndt := by dsimp only [C_ndt]; have := G.hC_g; positivity
  refine ⟨C_ndt, hCndt_pos, fun {α'} hα hL {s} hs hs1 {x y_b} hx hsdx hy_b hxy hyD ch hB2 => ?_⟩
  intro ρ t d₀ E_dec G_norm
  have hα0 : α' ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hα; linarith
  have hαn : 0 < ‖α'‖ := norm_pos_iff.mpr hα0
  have hL_pos : 0 < gaussLen α' := gaussLen_pos hα
  have ht_pos : 0 < t := mul_pos (Real.sqrt_pos.mpr hs) hL_pos
  have ht_sq : t ^ 2 = s * gaussLen α' ^ 2 := by dsimp only [t]; rw [mul_pow, Real.sq_sqrt hs.le]
  have hρ_ge1 : 1 ≤ ρ := by dsimp only [ρ]; rw [one_le_div hα]; exact Complex.re_le_norm α'
  have hρ_pos : 0 < ρ := by linarith
  have hd0_nn : 0 ≤ d₀ := Real.sqrt_nonneg _
  have hEdec_pos : 0 < E_dec := Real.exp_pos _
  have hGnorm_pos : 0 < G_norm := by dsimp only [G_norm]; positivity
  obtain ⟨hE1, hΔE, hE2_0, _, hybx_le, href_le, hΔsq0⟩ := hcol_exp hα hL hs hs1 hx hsdx hy_b hxy ch hB2
  have hAsum := chart_inner_sum_C2_bound hΩ G hx hsdx.le hy_b hxy.le ch hB2
  have hsd_pos : 0 < sd Ω x := (sd_positive hΩ.2.2.1 (Collar.exterior_nonempty hΩ)).mpr hx
  have hcol1 : colBump G (sd Ω x) = 1 :=
    (colBump G).one_of_mem_closedBall (by rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos hsd_pos]; exact hsdx.le)
  have hretND : retract Ω x ∉ D := fun h => hyD ((collar_same_partition hΩ G hx hsdx hy_b hxy).mp h)
  have hpsign : partSign D (retract Ω x) = 1 := by unfold partSign; simp only [hretND, ↓reduceIte]
  -- Local equality of heatParamBaseDt near y_b!
  have hdt_ev : heatParamBaseDt G α' s x =ᶠ[𝓝 y_b]
      fun z => α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (z - x) +
        α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (z - reflectPt Ω x) := by
    have ho : IsOpen {z : V (n + 1) | ‖z - x‖ < G.r₁ / 4} :=
      isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
    filter_upwards [ho.mem_nhds hxy] with z hz
    have hloc1 : locBump G (z - x) = 1 :=
      (locBump G).one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right]; exact hz.le)
    unfold heatParamBaseDt
    rw [hloc1, hcol1, hpsign]; push_cast; ring
  dsimp only [partTraceVal]; simp only [hyD, ↓reduceIte]
  rw [hdt_ev.fderiv_eq]
  have hlg_cd : ContDiff ℝ ∞ (fun z : V (n + 1) => α' * lap (cGauss (n + 1) ((s : ℂ) * α')) z) :=
    contDiff_const.mul (smooth_lap (cGauss_contDiff (n + 1) ((s : ℂ) * α')))
  have hd1 := ((hlg_cd.comp (contDiff_id.sub (contDiff_const (c := x)))).differentiable (by simp) y_b).hasFDerivAt
  have hd2 := ((hlg_cd.comp (contDiff_id.sub (contDiff_const (c := reflectPt Ω x)))).differentiable (by simp) y_b).hasFDerivAt
  have hd_sum : HasFDerivAt (fun z => α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (z - x) +
      α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (z - reflectPt Ω x))
      (fderiv ℝ (fun z => α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (z - x)) y_b +
       fderiv ℝ (fun z => α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (z - reflectPt Ω x)) y_b) y_b :=
    (hd1.fun_add hd2).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  rw [hd_sum.fderiv]
  change ‖fderiv ℝ (fun z => α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (z - x)) y_b (normal Ω y_b) +
      fderiv ℝ (fun z => α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (z - reflectPt Ω x)) y_b (normal Ω y_b)‖ ≤ _
  rw [cGauss_lap_fderiv_vec_eq hα hs x y_b (normal Ω y_b),
    cGauss_lap_fderiv_vec_eq hα hs (reflectPt Ω x) y_b (normal Ω y_b)]
  let G0 : ℂ := (4 * (Real.pi : ℂ) * ((s : ℂ) * α')) ^ (-((n + 1 : ℕ) : ℂ) / 2)
  have hG0_norm : ‖G0‖ = G_norm := norm_cGauss_prefactor (n + 1) hα hs
  let q₁ : V n → ℂ := fun u => (4 * ((s : ℂ) * α'))⁻¹ * ((‖chartSurf ch u - x‖ ^ 2 : ℝ) : ℂ)
  let q₂ : V n → ℂ := fun u => (4 * ((s : ℂ) * α'))⁻¹ * ((‖chartSurf ch u - reflectPt Ω x‖ ^ 2 : ℝ) : ℂ)
  let e₁ : ℂ := Complex.exp (-q₁ 0)
  let e₂ : ℂ := Complex.exp (-q₂ 0)
  let δe : ℂ := e₁ - e₂
  let ax : ℂ := ((⟪y_b - x, normal Ω y_b⟫ : ℝ) : ℂ)
  let ar : ℂ := ((⟪y_b - reflectPt Ω x, normal Ω y_b⟫ : ℝ) : ℂ)
  let asum : ℂ := ((2 * ⟪y_b - retract Ω x, normal Ω y_b⟫ : ℝ) : ℂ)
  have hax_add_ar : ax + ar = asum := by
    have hvec : (y_b - x) + (y_b - reflectPt Ω x) = (2 : ℝ) • (y_b - retract Ω x) := by
      unfold reflectPt retract; module
    dsimp only [ax, ar, asum]
    rw [← Complex.ofReal_add, ← inner_add_left, hvec, real_inner_smul_left]
  let c₁ : ℂ := (1 + ((n + 1 : ℕ) : ℂ) / 2) / (2 * (s : ℂ) ^ 2 * α')
  let c₂ : ℂ := 1 / (8 * (s : ℂ) ^ 3 * α' ^ 2)
  have hcomb : (((1 + ((n + 1 : ℕ) : ℂ) / 2) / (2 * (s : ℂ) ^ 2 * α')) * ((⟪y_b - x, normal Ω y_b⟫ : ℝ) : ℂ) -
        (1 / (8 * (s : ℂ) ^ 3 * α' ^ 2)) * ((⟪y_b - x, normal Ω y_b⟫ : ℝ) : ℂ) * ((‖y_b - x‖ ^ 2 : ℝ) : ℂ)) *
        cGauss (n + 1) ((s : ℂ) * α') (y_b - x) +
      (((1 + ((n + 1 : ℕ) : ℂ) / 2) / (2 * (s : ℂ) ^ 2 * α')) * ((⟪y_b - reflectPt Ω x, normal Ω y_b⟫ : ℝ) : ℂ) -
        (1 / (8 * (s : ℂ) ^ 3 * α' ^ 2)) * ((⟪y_b - reflectPt Ω x, normal Ω y_b⟫ : ℝ) : ℂ) * ((‖y_b - reflectPt Ω x‖ ^ 2 : ℝ) : ℂ)) *
        cGauss (n + 1) ((s : ℂ) * α') (y_b - reflectPt Ω x) =
      G0 * (c₁ * (asum * e₁ - ar * δe) -
        c₂ * (asum * ((‖y_b - x‖ ^ 2 : ℝ) : ℂ) * e₁ - ar * ((‖y_b - x‖ ^ 2 : ℝ) : ℂ) * δe +
          ar * ((‖y_b - reflectPt Ω x‖ ^ 2 - ‖y_b - x‖ ^ 2 : ℝ) : ℂ) * e₂)) := by
    have hcG1 : cGauss (n + 1) ((s : ℂ) * α') (y_b - x) = G0 * e₁ := by
      dsimp only [cGauss, G0, e₁, q₁]; rw [chartSurf_zero]; congr 2; ring
    have hcG2 : cGauss (n + 1) ((s : ℂ) * α') (y_b - reflectPt Ω x) = G0 * e₂ := by
      dsimp only [cGauss, G0, e₂, q₂]; rw [chartSurf_zero]; congr 2; ring
    rw [hcG1, hcG2]
    change (c₁ * ax - c₂ * ax * ((‖y_b - x‖ ^ 2 : ℝ) : ℂ)) * (G0 * e₁) +
      (c₁ * ar - c₂ * ar * ((‖y_b - reflectPt Ω x‖ ^ 2 : ℝ) : ℂ)) * (G0 * e₂) = _
    rw [← hax_add_ar]; dsimp only [δe]; push_cast; ring
  rw [hcomb, norm_mul, hG0_norm]
  let exp3 : ℝ := Real.exp (-(3 * d₀ ^ 2) / (16 * t ^ 2))
  have hab2 : (d₀ / t) ^ 2 * exp3 ≤ A * E_dec :=
    (habs2 d₀ t hd0_nn ht_pos).trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hEdec_pos.le)
  have hab4 : (d₀ / t) ^ 4 * exp3 ≤ A * E_dec :=
    (habs4 d₀ t hd0_nn ht_pos).trans (mul_le_mul_of_nonneg_right (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hEdec_pos.le)
  have hab6 : (d₀ / t) ^ 6 * exp3 ≤ A * E_dec :=
    (habs6 d₀ t hd0_nn ht_pos).trans (mul_le_mul_of_nonneg_right (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hEdec_pos.le)
  have hasum_le : ‖asum‖ ≤ 2 * G.C_g * d₀ ^ 2 := by
    have h := hAsum.2.1; dsimp only at h; rw [chartSurf_zero] at h; exact h
  have har_le : ‖ar‖ ≤ 2 * d₀ := by
    dsimp only [ar]; rw [Complex.norm_real, Real.norm_eq_abs]
    calc |⟪y_b - reflectPt Ω x, normal Ω y_b⟫| ≤ ‖y_b - reflectPt Ω x‖ * ‖normal Ω y_b‖ := abs_real_inner_le_norm _ _
      _ = ‖y_b - reflectPt Ω x‖ := by rw [normal_norm hΩ hy_b, mul_one]
      _ ≤ 2 * d₀ := href_le
  have hc1_norm : ‖c₁‖ = (1 + ((n + 1 : ℕ) : ℝ) / 2) * ρ / (2 * s * t ^ 2) := by
    dsimp only [c₁]
    rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.le,
      show ‖(1 : ℂ) + ((n + 1 : ℕ) : ℂ) / 2‖ = 1 + ((n + 1 : ℕ) : ℝ) / 2 by
        have : (1 : ℂ) + ((n + 1 : ℕ) : ℂ) / 2 = (((1 + ((n + 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ)) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)],
      ht_sq, gaussLen_sq_eq hα]
    dsimp only [ρ]; field_simp [hs.ne', hα.ne', hαn.ne']
  have hc2_norm : ‖c₂‖ = ρ ^ 2 / (8 * s * t ^ 4) := by
    dsimp only [c₂]
    rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat, norm_pow, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hs.le,
      show t ^ 4 = (t ^ 2) ^ 2 by ring, ht_sq, gaussLen_sq_eq hα]
    dsimp only [ρ]; field_simp [hs.ne', hα.ne', hαn.ne']
  have hρ_le3 : ρ ≤ ρ ^ 3 := by
    rw [show ρ ^ 3 = ρ * ρ ^ 2 by ring]; exact le_mul_of_one_le_right hρ_pos.le (one_le_pow₀ hρ_ge1)
  have hρ2_le3 : ρ ^ 2 ≤ ρ ^ 3 := by
    rw [show ρ ^ 3 = ρ ^ 2 * ρ by ring]; exact le_mul_of_one_le_right (sq_nonneg ρ) hρ_ge1
  have hterm1 : ‖c₁ * (asum * e₁ - ar * δe)‖ ≤ (1 + ((n + 1 : ℕ) : ℝ) / 2) * (G.C_g + K) * A * ρ ^ 3 * s⁻¹ * E_dec := by
    rw [norm_mul, hc1_norm]
    have hin : ‖asum * e₁ - ar * δe‖ ≤ 2 * G.C_g * d₀ ^ 2 * exp3 + (2 * d₀) * (K * ρ * t * (d₀ / t) ^ 3 * exp3) := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]; exact mul_le_mul hasum_le hE1.2.1 (norm_nonneg _) (by have := G.hC_g; positivity)
      · rw [norm_mul]; exact mul_le_mul har_le hΔE.2.1 (norm_nonneg _) (by positivity)
    refine (mul_le_mul_of_nonneg_left hin (by positivity)).trans ?_
    rw [mul_add,
      show (1 + ((n + 1 : ℕ) : ℝ) / 2) * ρ / (2 * s * t ^ 2) * (2 * G.C_g * d₀ ^ 2 * exp3) =
        (1 + ((n + 1 : ℕ) : ℝ) / 2) * G.C_g * ρ * s⁻¹ * ((d₀ / t) ^ 2 * exp3) by field_simp [hs.ne', ht_pos.ne'],
      show (1 + ((n + 1 : ℕ) : ℝ) / 2) * ρ / (2 * s * t ^ 2) * (2 * d₀ * (K * ρ * t * (d₀ / t) ^ 3 * exp3)) =
        (1 + ((n + 1 : ℕ) : ℝ) / 2) * K * ρ ^ 2 * s⁻¹ * ((d₀ / t) ^ 4 * exp3) by field_simp [hs.ne', ht_pos.ne']]
    have ha : (1 + ((n + 1 : ℕ) : ℝ) / 2) * G.C_g * ρ * s⁻¹ * ((d₀ / t) ^ 2 * exp3) ≤
        (1 + ((n + 1 : ℕ) : ℝ) / 2) * G.C_g * A * ρ ^ 3 * s⁻¹ * E_dec := by
      calc _ ≤ (1 + ((n + 1 : ℕ) : ℝ) / 2) * G.C_g * ρ * s⁻¹ * (A * E_dec) := mul_le_mul_of_nonneg_left hab2 (by have := G.hC_g; positivity)
        _ = ((1 + ((n + 1 : ℕ) : ℝ) / 2) * G.C_g * A) * ρ * (s⁻¹ * E_dec) := by ring
        _ ≤ ((1 + ((n + 1 : ℕ) : ℝ) / 2) * G.C_g * A) * ρ ^ 3 * (s⁻¹ * E_dec) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ_le3 (by have := G.hC_g; positivity)) (by positivity)
        _ = (1 + ((n + 1 : ℕ) : ℝ) / 2) * G.C_g * A * ρ ^ 3 * s⁻¹ * E_dec := by ring
    have hb : (1 + ((n + 1 : ℕ) : ℝ) / 2) * K * ρ ^ 2 * s⁻¹ * ((d₀ / t) ^ 4 * exp3) ≤
        (1 + ((n + 1 : ℕ) : ℝ) / 2) * K * A * ρ ^ 3 * s⁻¹ * E_dec := by
      calc _ ≤ (1 + ((n + 1 : ℕ) : ℝ) / 2) * K * ρ ^ 2 * s⁻¹ * (A * E_dec) := mul_le_mul_of_nonneg_left hab4 (by positivity)
        _ = ((1 + ((n + 1 : ℕ) : ℝ) / 2) * K * A) * ρ ^ 2 * (s⁻¹ * E_dec) := by ring
        _ ≤ ((1 + ((n + 1 : ℕ) : ℝ) / 2) * K * A) * ρ ^ 3 * (s⁻¹ * E_dec) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ2_le3 (by positivity)) (by positivity)
        _ = (1 + ((n + 1 : ℕ) : ℝ) / 2) * K * A * ρ ^ 3 * s⁻¹ * E_dec := by ring
    linarith
  have hterm2 : ‖c₂ * (asum * ((‖y_b - x‖ ^ 2 : ℝ) : ℂ) * e₁ - ar * ((‖y_b - x‖ ^ 2 : ℝ) : ℂ) * δe +
      ar * ((‖y_b - reflectPt Ω x‖ ^ 2 - ‖y_b - x‖ ^ 2 : ℝ) : ℂ) * e₂)‖ ≤
      2 * (G.C_g + K) * A * ρ ^ 3 * s⁻¹ * E_dec := by
    rw [norm_mul, hc2_norm]
    have hsq_x : ‖y_b - x‖ ^ 2 ≤ 4 * d₀ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hybx_le 2; linarith
    have hnx_norm : ‖((‖y_b - x‖ ^ 2 : ℝ) : ℂ)‖ = ‖y_b - x‖ ^ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    have hnd_norm : ‖((‖y_b - reflectPt Ω x‖ ^ 2 - ‖y_b - x‖ ^ 2 : ℝ) : ℂ)‖ = |‖y_b - reflectPt Ω x‖ ^ 2 - ‖y_b - x‖ ^ 2| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    have hin : ‖asum * ((‖y_b - x‖ ^ 2 : ℝ) : ℂ) * e₁ - ar * ((‖y_b - x‖ ^ 2 : ℝ) : ℂ) * δe +
        ar * ((‖y_b - reflectPt Ω x‖ ^ 2 - ‖y_b - x‖ ^ 2 : ℝ) : ℂ) * e₂‖ ≤
        8 * G.C_g * d₀ ^ 4 * exp3 + 8 * K * ρ * t * d₀ ^ 3 * (d₀ / t) ^ 3 * exp3 +
        8 * G.C_g * d₀ ^ 4 * exp3 := by
      refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [norm_mul, norm_mul, hnx_norm]
        calc ‖asum‖ * ‖y_b - x‖ ^ 2 * ‖e₁‖
            ≤ ((2 * G.C_g * d₀ ^ 2) * (4 * d₀ ^ 2)) * exp3 :=
              mul_le_mul (mul_le_mul hasum_le hsq_x (sq_nonneg _) (by have := G.hC_g; positivity)) hE1.2.1 (norm_nonneg _) (by have := G.hC_g; positivity)
          _ = 8 * G.C_g * d₀ ^ 4 * exp3 := by ring
      · rw [norm_mul, norm_mul, hnx_norm]
        calc ‖ar‖ * ‖y_b - x‖ ^ 2 * ‖δe‖
            ≤ ((2 * d₀) * (4 * d₀ ^ 2)) * (K * ρ * t * (d₀ / t) ^ 3 * exp3) :=
              mul_le_mul (mul_le_mul har_le hsq_x (sq_nonneg _) (by positivity)) hΔE.2.1 (norm_nonneg _) (by positivity)
          _ = 8 * K * ρ * t * d₀ ^ 3 * (d₀ / t) ^ 3 * exp3 := by ring
      · rw [norm_mul, norm_mul, hnd_norm]
        calc ‖ar‖ * |‖y_b - reflectPt Ω x‖ ^ 2 - ‖y_b - x‖ ^ 2| * ‖e₂‖
            ≤ ((2 * d₀) * (4 * G.C_g * d₀ ^ 3)) * exp3 :=
              mul_le_mul (mul_le_mul har_le hΔsq0 (abs_nonneg _) (by positivity)) hE2_0 (norm_nonneg _) (by have := G.hC_g; positivity)
          _ = 8 * G.C_g * d₀ ^ 4 * exp3 := by ring
    refine (mul_le_mul_of_nonneg_left hin (by positivity)).trans ?_
    rw [mul_add, mul_add,
      show ρ ^ 2 / (8 * s * t ^ 4) * (8 * G.C_g * d₀ ^ 4 * exp3) =
        G.C_g * ρ ^ 2 * s⁻¹ * ((d₀ / t) ^ 4 * exp3) by field_simp [hs.ne', ht_pos.ne'],
      show ρ ^ 2 / (8 * s * t ^ 4) * (8 * K * ρ * t * d₀ ^ 3 * (d₀ / t) ^ 3 * exp3) =
        K * ρ ^ 3 * s⁻¹ * ((d₀ / t) ^ 6 * exp3) by field_simp [hs.ne', ht_pos.ne']]
    have ha : G.C_g * ρ ^ 2 * s⁻¹ * ((d₀ / t) ^ 4 * exp3) ≤ G.C_g * A * ρ ^ 3 * s⁻¹ * E_dec := by
      calc _ ≤ G.C_g * ρ ^ 2 * s⁻¹ * (A * E_dec) := mul_le_mul_of_nonneg_left hab4 (by have := G.hC_g; positivity)
        _ = G.C_g * A * ρ ^ 2 * (s⁻¹ * E_dec) := by ring
        _ ≤ G.C_g * A * ρ ^ 3 * (s⁻¹ * E_dec) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ2_le3 (by have := G.hC_g; positivity)) (by positivity)
        _ = G.C_g * A * ρ ^ 3 * s⁻¹ * E_dec := by ring
    have hb : K * ρ ^ 3 * s⁻¹ * ((d₀ / t) ^ 6 * exp3) ≤ K * A * ρ ^ 3 * s⁻¹ * E_dec := by
      have := mul_le_mul_of_nonneg_left hab6 (show 0 ≤ K * ρ ^ 3 * s⁻¹ by positivity); linarith
    have hK_nn : 0 ≤ K * A * ρ ^ 3 * s⁻¹ * E_dec := by positivity
    linarith
  have htot : ‖c₁ * (asum * e₁ - ar * δe) -
      c₂ * (asum * ((‖y_b - x‖ ^ 2 : ℝ) : ℂ) * e₁ - ar * ((‖y_b - x‖ ^ 2 : ℝ) : ℂ) * δe +
        ar * ((‖y_b - reflectPt Ω x‖ ^ 2 - ‖y_b - x‖ ^ 2 : ℝ) : ℂ) * e₂)‖ ≤
      C_ndt * ρ ^ 3 * s⁻¹ * E_dec :=
    (norm_sub_le _ _).trans ((add_le_add hterm1 hterm2).trans (by dsimp only [C_ndt]; linarith))
  calc G_norm * _ ≤ G_norm * (C_ndt * ρ ^ 3 * s⁻¹ * E_dec) := mul_le_mul_of_nonneg_left htot hGnorm_pos.le
    _ = C_ndt * ρ ^ 3 * s⁻¹ * G_norm * E_dec := by ring

/-- Helper: local equality of the Neumann trace of `heatParamBase` near `u = 0` in a boundary chart. -/
private theorem collar_neu_trace_ev {Ω D : Set (V (n + 1))} (hΩ : Domain Ω) (G : HeatGeom Ω D)
    {α' : ℂ} (hα : 0 < α'.re) {s : ℝ} (hs : 0 < s)
    {x y_b : V (n + 1)} (hx : x ∈ Ω) (hsdx : sd Ω x < G.r₁ / 4) (hy_b : y_b ∈ frontier Ω)
    (hxy : ‖y_b - x‖ < G.r₁ / 4) (hyD : y_b ∉ D)
    (ch : BoundaryChart Ω y_b) (hB2 : ‖iteratedFDeriv ℝ 2 ch.φ 0‖ ≤ G.B 2) :
    let G0 : ℂ := (4 * (Real.pi : ℂ) * ((s : ℂ) * α')) ^ (-((n + 1 : ℕ) : ℂ) / 2)
    let q₁ : V n → ℂ := fun u => (4 * ((s : ℂ) * α'))⁻¹ * ((‖chartSurf ch u - x‖ ^ 2 : ℝ) : ℂ)
    let q₂ : V n → ℂ := fun u => (4 * ((s : ℂ) * α'))⁻¹ * ((‖chartSurf ch u - reflectPt Ω x‖ ^ 2 : ℝ) : ℂ)
    let E₁ : V n → ℂ := fun u => Complex.exp (-q₁ u)
    let ΔE : V n → ℂ := fun u => Complex.exp (-q₁ u) - Complex.exp (-q₂ u)
    let Asum : V n → ℂ := fun u => ((2 * ⟪chartSurf ch u - retract Ω x, normal Ω (chartSurf ch u)⟫ : ℝ) : ℂ)
    let Aref : V n → ℂ := fun u => ((⟪chartSurf ch u - reflectPt Ω x, normal Ω (chartSurf ch u)⟫ : ℝ) : ℂ)
    (fun u => partTraceVal Ω D (heatParamBase G α' s x) (chartSurf ch u)) =ᶠ[𝓝 (0 : V n)]
      fun u => (-G0 / (2 * ((s : ℂ) * α'))) * (Asum u * E₁ u - Aref u * ΔE u) := by
  intro G0 q₁ q₂ E₁ ΔE Asum Aref
  have hsd_pos : 0 < sd Ω x := (sd_positive hΩ.2.2.1 (Collar.exterior_nonempty hΩ)).mpr hx
  have hcol1 : colBump G (sd Ω x) = 1 :=
    (colBump G).one_of_mem_closedBall (by rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos hsd_pos]; exact hsdx.le)
  have hretND : retract Ω x ∉ D := fun h => hyD ((collar_same_partition hΩ G hx hsdx hy_b hxy).mp h)
  have hpsign : partSign D (retract Ω x) = 1 := by unfold partSign; simp only [hretND, ↓reduceIte]
  obtain ⟨hγ_cd, _, _, _⟩ := chartSurf_C2_props hΩ hy_b ch (G.hB_nn 2) hB2
  have hcont : ContinuousAt (chartSurf ch) 0 := hγ_cd.continuous.continuousAt
  have h1 : ∀ᶠ u : V n in 𝓝 (0 : V n), ‖u‖ < ch.r :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (by simpa using ch.hr_pos))
  have h2 : ∀ᶠ u : V n in 𝓝 (0 : V n), |ch.φ u| < ch.r :=
    ch.hφ_smooth.continuous.abs.continuousAt.eventually (gt_mem_nhds (by simpa [ch.hφ_zero] using ch.hr_pos))
  have h3 : ∀ᶠ u : V n in 𝓝 (0 : V n), ‖chartSurf ch u - y_b‖ < G.δ_sep :=
    (hcont.sub continuousAt_const).norm.eventually (gt_mem_nhds (by simpa [chartSurf_zero] using G.hδ_sep))
  have h4 : ∀ᶠ u : V n in 𝓝 (0 : V n), ‖chartSurf ch u - x‖ < G.r₁ / 4 :=
    (hcont.sub continuousAt_const).norm.eventually (gt_mem_nhds (by simpa [chartSurf_zero] using hxy))
  filter_upwards [h1, h2, h3, h4] with u hu1 hu2 hu3 hu4
  have hfr : chartSurf ch u ∈ frontier Ω :=
    (ch.hmem_fr u (by rw [mem_ball, dist_zero_right]; exact hu1) (ch.φ u) (abs_lt.mp hu2)).mpr rfl
  have huND : chartSurf ch u ∉ D := fun huD => by
    have hge := G.hsep (chartSurf ch u) huD y_b ⟨hy_b, hyD⟩; linarith
  dsimp only [partTraceVal]; simp only [huND, ↓reduceIte]
  have hbase_ev : heatParamBase G α' s x =ᶠ[𝓝 (chartSurf ch u)]
      fun z => cGauss (n + 1) ((s : ℂ) * α') (z - x) + cGauss (n + 1) ((s : ℂ) * α') (z - reflectPt Ω x) := by
    have ho : IsOpen {z : V (n + 1) | ‖z - x‖ < G.r₁ / 4} :=
      isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
    filter_upwards [ho.mem_nhds hu4] with z hz
    have hloc1 : locBump G (z - x) = 1 :=
      (locBump G).one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right]; exact hz.le)
    unfold heatParamBase; rw [hloc1, hcol1, hpsign]; push_cast; ring
  rw [hbase_ev.fderiv_eq]
  have hd1 := (((cGauss_contDiff (n + 1) ((s : ℂ) * α')).comp (contDiff_id.sub (contDiff_const (c := x)))).differentiable (by simp) (chartSurf ch u)).hasFDerivAt
  have hd2 := (((cGauss_contDiff (n + 1) ((s : ℂ) * α')).comp (contDiff_id.sub (contDiff_const (c := reflectPt Ω x)))).differentiable (by simp) (chartSurf ch u)).hasFDerivAt
  have hd_sum : HasFDerivAt (fun z => cGauss (n + 1) ((s : ℂ) * α') (z - x) + cGauss (n + 1) ((s : ℂ) * α') (z - reflectPt Ω x))
      (fderiv ℝ (fun z => cGauss (n + 1) ((s : ℂ) * α') (z - x)) (chartSurf ch u) +
       fderiv ℝ (fun z => cGauss (n + 1) ((s : ℂ) * α') (z - reflectPt Ω x)) (chartSurf ch u)) (chartSurf ch u) :=
    (hd1.fun_add hd2).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  rw [hd_sum.fderiv]
  change fderiv ℝ (fun z => cGauss (n + 1) ((s : ℂ) * α') (z - x)) (chartSurf ch u) (normal Ω (chartSurf ch u)) +
    fderiv ℝ (fun z => cGauss (n + 1) ((s : ℂ) * α') (z - reflectPt Ω x)) (chartSurf ch u) (normal Ω (chartSurf ch u)) = _
  rw [cGauss_fderiv_vec_eq hα hs x (chartSurf ch u) (normal Ω (chartSurf ch u)),
    cGauss_fderiv_vec_eq hα hs (reflectPt Ω x) (chartSurf ch u) (normal Ω (chartSurf ch u))]
  have hcG1 : cGauss (n + 1) ((s : ℂ) * α') (chartSurf ch u - x) = G0 * E₁ u := by
    dsimp only [cGauss, G0, E₁, q₁]; congr 2; ring
  have hcG2 : cGauss (n + 1) ((s : ℂ) * α') (chartSurf ch u - reflectPt Ω x) = G0 * Complex.exp (-q₂ u) := by
    dsimp only [cGauss, G0, q₂]; congr 2; ring
  have hsum_ip : ((⟪chartSurf ch u - x, normal Ω (chartSurf ch u)⟫ : ℝ) : ℂ) + Aref u = Asum u := by
    have hvec : (chartSurf ch u - x) + (chartSurf ch u - reflectPt Ω x) = (2 : ℝ) • (chartSurf ch u - retract Ω x) := by
      unfold reflectPt retract; module
    dsimp only [Aref, Asum]; rw [← Complex.ofReal_add, ← inner_add_left, hvec, real_inner_smul_left]
  rw [hcG1, hcG2]
  dsimp only [ΔE, E₁]
  rw [← hsum_ip]; ring

/-- **Subcase 2B Neumann**: when `x ∈ Ω`, `sd Ω x < G.r₁ / 4`, `y_b ∈ frontier Ω`, `‖y_b - x‖ < G.r₁ / 4`,
and `y_b ∉ D`, tangent-plane cancellation yields sharp `O(1)`, `O(t⁻¹)`, `O(t⁻²)` `C^2` trace bounds and
`O(s⁻¹)` time-derivative trace bound. -/
theorem exists_trace_collar_neu_bound {Ω D : Set (V (n + 1))} (hΩ : Domain Ω) (G : HeatGeom Ω D) :
    ∃ C_cn : ℝ, 0 < C_cn ∧
      ∀ {α' : ℂ}, 0 < α'.re → gaussLen α' ≤ G.r₁ / 8 →
      ∀ {s : ℝ}, 0 < s → s ≤ 1 →
      ∀ {x y_b : V (n + 1)}, x ∈ Ω → sd Ω x < G.r₁ / 4 → y_b ∈ frontier Ω → ‖y_b - x‖ < G.r₁ / 4 →
      y_b ∉ D →
      ∀ (ch : BoundaryChart Ω y_b), ‖iteratedFDeriv ℝ 2 ch.φ 0‖ ≤ G.B 2 →
        let ρ : ℝ := ‖α'‖ / α'.re
        let t : ℝ := Real.sqrt s * gaussLen α'
        let d₀ : ℝ := Real.sqrt (‖y_b - retract Ω x‖ ^ 2 + (sd Ω x) ^ 2)
        let E_dec : ℝ := Real.exp (-(d₀ ^ 2) / (16 * t ^ 2))
        let G_norm : ℝ := (4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2)
        let g_y : V n → ℂ := fun u => partTraceVal Ω D (heatParamBase G α' s x) (chartSurf ch u)
        ‖g_y 0‖ ≤ C_cn * ρ ^ 2 * G_norm * E_dec ∧
        ‖fderiv ℝ g_y 0‖ ≤ C_cn * ρ ^ 3 * t⁻¹ * G_norm * E_dec ∧
        ‖iteratedFDeriv ℝ 2 g_y 0‖ ≤ C_cn * ρ ^ 4 * t⁻¹ ^ 2 * G_norm * E_dec ∧
        ‖partTraceVal Ω D (heatParamBaseDt G α' s x) y_b‖ ≤ C_cn * ρ ^ 3 * s⁻¹ * G_norm * E_dec := by
  obtain ⟨K, hK_ge1, hcol_exp⟩ := collar_exp_and_diff_C2_bounds hΩ G
  obtain ⟨C_ndt, hCndt_pos, hndt⟩ := collar_neu_dt_bound hΩ G
  obtain ⟨A₁, hA₁, habs1⟩ := absorb_d0_pow 1
  obtain ⟨A₂, hA₂, habs2⟩ := absorb_d0_pow 2
  obtain ⟨A₃, hA₃, habs3⟩ := absorb_d0_pow 3
  obtain ⟨A₄, hA₄, habs4⟩ := absorb_d0_pow 4
  obtain ⟨A₅, hA₅, habs5⟩ := absorb_d0_pow 5
  obtain ⟨A₆, hA₆, habs6⟩ := absorb_d0_pow 6
  let A : ℝ := max 1 (max (max A₁ A₂) (max (max A₃ A₄) (max A₅ A₆)))
  have hA_ge1 : 1 ≤ A := le_max_left _ _
  have hA_pos : 0 < A := by linarith
  have hK_pos : 0 < K := by linarith
  let M_A2 : ℝ := 2 * (G.B 2 + 2 * G.C_norm + G.r₁ * G.C_norm * (1 + G.B 2))
  let M_R1 : ℝ := 1 + 2 * G.C_norm
  let M_R2 : ℝ := G.B 2 + 2 * G.C_norm + 2 * G.C_norm * (1 + G.B 2)
  have hMA2_nn : 0 ≤ M_A2 := by dsimp only [M_A2]; have := G.hB_nn 2; have := G.hC_norm; have := G.hr₁; positivity
  have hMR1_nn : 0 ≤ M_R1 := by dsimp only [M_R1]; have := G.hC_norm; positivity
  have hMR2_nn : 0 ≤ M_R2 := by dsimp only [M_R2]; have := G.hB_nn 2; have := G.hC_norm; positivity
  let C_g : ℝ := (2 * G.C_g + 4 * G.C_norm + M_A2 + 4 * M_R1 + M_R2 + 6) * K * A
  let C_cn : ℝ := max C_ndt C_g
  have hCcn_pos : 0 < C_cn := lt_of_lt_of_le hCndt_pos (le_max_left _ _)
  have hCg_pos : 0 < G.C_g := by linarith [G.hC_g]
  have hCn_pos : 0 < G.C_norm := by linarith [G.hC_norm]
  have hCg_le_Ccn : C_g ≤ C_cn := le_max_right _ _
  have hCgK : G.C_g ≤ G.C_g * K := le_mul_of_one_le_right hCg_pos.le hK_ge1
  have hCnK : G.C_norm ≤ G.C_norm * K := le_mul_of_one_le_right hCn_pos.le hK_ge1
  have hMA2K : M_A2 ≤ M_A2 * K := le_mul_of_one_le_right hMA2_nn hK_ge1
  have hMR1K : 0 ≤ M_R1 * K := mul_nonneg hMR1_nn hK_pos.le
  have hMR2K : 0 ≤ M_R2 * K := mul_nonneg hMR2_nn hK_pos.le
  have h0_coef : (2 * G.C_g + 2 * K) * A / 2 ≤ C_cn := by
    have h1 : (2 * G.C_g + 2 * K) / 2 ≤ (2 * G.C_g + 4 * G.C_norm + M_A2 + 4 * M_R1 + M_R2 + 6) * K := by
      linarith [hCgK, hCnK, hMA2K, hMR1K, hMR2K]
    have h2 : (2 * G.C_g + 2 * K) * A / 2 ≤ C_g := by
      dsimp only [C_g]; have := mul_le_mul_of_nonneg_right h1 hA_pos.le; linarith
    exact h2.trans hCg_le_Ccn
  have h1_coef : (2 * G.C_norm + 2 * G.C_g * K + M_R1 * K + 4 * K) * A / 2 ≤ C_cn := by
    have h1 : (2 * G.C_norm + 2 * G.C_g * K + M_R1 * K + 4 * K) / 2 ≤
        (2 * G.C_g + 4 * G.C_norm + M_A2 + 4 * M_R1 + M_R2 + 6) * K := by
      linarith [hCgK, hCnK, hMA2K, hMR1K, hMR2K]
    have h2 : (2 * G.C_norm + 2 * G.C_g * K + M_R1 * K + 4 * K) * A / 2 ≤ C_g := by
      dsimp only [C_g]; have := mul_le_mul_of_nonneg_right h1 hA_pos.le; linarith
    exact h2.trans hCg_le_Ccn
  have h2_coef : (M_A2 + 4 * G.C_norm * K + 4 * G.C_g * K + M_R2 * K + 4 * M_R1 * K + 6 * K) * A / 2 ≤ C_cn := by
    have h1 : (M_A2 + 4 * G.C_norm * K + 4 * G.C_g * K + M_R2 * K + 4 * M_R1 * K + 6 * K) / 2 ≤
        (2 * G.C_g + 4 * G.C_norm + M_A2 + 4 * M_R1 + M_R2 + 6) * K := by
      linarith [hCgK, hCnK, hMA2K, hMR1K, hMR2K]
    have h2 : (M_A2 + 4 * G.C_norm * K + 4 * G.C_g * K + M_R2 * K + 4 * M_R1 * K + 6 * K) * A / 2 ≤ C_g := by
      dsimp only [C_g]; have := mul_le_mul_of_nonneg_right h1 hA_pos.le; linarith
    exact h2.trans hCg_le_Ccn
  refine ⟨C_cn, hCcn_pos, fun {α'} hα hL {s} hs hs1 {x y_b} hx hsdx hy_b hxy hyD ch hB2 => ?_⟩
  intro ρ t d₀ E_dec G_norm g_y
  have hα0 : α' ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hα; linarith
  have hαn : 0 < ‖α'‖ := norm_pos_iff.mpr hα0
  have hL_pos : 0 < gaussLen α' := gaussLen_pos hα
  have ht_pos : 0 < t := mul_pos (Real.sqrt_pos.mpr hs) hL_pos
  have ht_le1 : t ≤ 1 := by
    have hsq : Real.sqrt s ≤ 1 := Real.sqrt_le_one.mpr hs1
    have hL1 : gaussLen α' ≤ 1 := hL.trans (by linarith [G.hr₁_one, G.hr₁])
    dsimp only [t]; exact (mul_le_mul hsq hL1 hL_pos.le zero_le_one).trans_eq (mul_one 1)
  have ht_sq : t ^ 2 = s * gaussLen α' ^ 2 := by dsimp only [t]; rw [mul_pow, Real.sq_sqrt hs.le]
  have hρ_ge1 : 1 ≤ ρ := by dsimp only [ρ]; rw [one_le_div hα]; exact Complex.re_le_norm α'
  have hρ_pos : 0 < ρ := by linarith
  have hd0_nn : 0 ≤ d₀ := Real.sqrt_nonneg _
  have hEdec_pos : 0 < E_dec := Real.exp_pos _
  have hGnorm_pos : 0 < G_norm := by dsimp only [G_norm]; positivity
  obtain ⟨hE1, hΔE, _, hd0_le1, _, href_le, _⟩ := hcol_exp hα hL hs hs1 hx hsdx hy_b hxy ch hB2
  have hAsum := chart_inner_sum_C2_bound hΩ G hx hsdx.le hy_b hxy.le ch hB2
  have hAref := chart_inner_pt_C2_bound hΩ G hy_b ch hB2 (reflectPt Ω x) (by positivity) href_le
  let G0 : ℂ := (4 * (Real.pi : ℂ) * ((s : ℂ) * α')) ^ (-((n + 1 : ℕ) : ℂ) / 2)
  have hG0_norm : ‖G0‖ = G_norm := norm_cGauss_prefactor (n + 1) hα hs
  let q₁ : V n → ℂ := fun u => (4 * ((s : ℂ) * α'))⁻¹ * ((‖chartSurf ch u - x‖ ^ 2 : ℝ) : ℂ)
  let q₂ : V n → ℂ := fun u => (4 * ((s : ℂ) * α'))⁻¹ * ((‖chartSurf ch u - reflectPt Ω x‖ ^ 2 : ℝ) : ℂ)
  let E₁ : V n → ℂ := fun u => Complex.exp (-q₁ u)
  let ΔE : V n → ℂ := fun u => Complex.exp (-q₁ u) - Complex.exp (-q₂ u)
  let Asum : V n → ℂ := fun u => ((2 * ⟪chartSurf ch u - retract Ω x, normal Ω (chartSurf ch u)⟫ : ℝ) : ℂ)
  let Aref : V n → ℂ := fun u => ((⟪chartSurf ch u - reflectPt Ω x, normal Ω (chartSurf ch u)⟫ : ℝ) : ℂ)
  let exp3 : ℝ := Real.exp (-(3 * d₀ ^ 2) / (16 * t ^ 2))
  have hexp3_le : exp3 ≤ E_dec := by
    refine Real.exp_le_exp.mpr ?_
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right (by linarith [sq_nonneg d₀]) (by positivity)
  have hab1 : (d₀ / t) ^ 1 * exp3 ≤ A * E_dec :=
    (habs1 d₀ t hd0_nn ht_pos).trans (mul_le_mul_of_nonneg_right (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)) hEdec_pos.le)
  have hab2 : (d₀ / t) ^ 2 * exp3 ≤ A * E_dec :=
    (habs2 d₀ t hd0_nn ht_pos).trans (mul_le_mul_of_nonneg_right (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)) hEdec_pos.le)
  have hab3 : (d₀ / t) ^ 3 * exp3 ≤ A * E_dec :=
    (habs3 d₀ t hd0_nn ht_pos).trans (mul_le_mul_of_nonneg_right ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)) hEdec_pos.le)
  have hab4 : (d₀ / t) ^ 4 * exp3 ≤ A * E_dec :=
    (habs4 d₀ t hd0_nn ht_pos).trans (mul_le_mul_of_nonneg_right ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)) hEdec_pos.le)
  have hab5 : (d₀ / t) ^ 5 * exp3 ≤ A * E_dec :=
    (habs5 d₀ t hd0_nn ht_pos).trans (mul_le_mul_of_nonneg_right ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)) hEdec_pos.le)
  have hab6 : (d₀ / t) ^ 6 * exp3 ≤ A * E_dec :=
    (habs6 d₀ t hd0_nn ht_pos).trans (mul_le_mul_of_nonneg_right ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)) hEdec_pos.le)
  have hgy_ev : g_y =ᶠ[𝓝 (0 : V n)] fun u => (-G0 / (2 * ((s : ℂ) * α'))) * (Asum u * E₁ u - Aref u * ΔE u) :=
    collar_neu_trace_ev hΩ G hα hs hx hsdx hy_b hxy hyD ch hB2
  -- C^2 bounds on P₁ = Asum * E₁ and P₂ = Aref * ΔE!
  have hP1 := iteratedFDeriv_two_mul_bound hAsum.1 hE1.1
    (by have := G.hC_g; positivity) (by have := G.hC_norm; positivity) hMA2_nn
    (Real.exp_pos _).le (by positivity) (by positivity)
    hAsum.2.1 hAsum.2.2.1 hAsum.2.2.2 hE1.2.1 hE1.2.2.1 hE1.2.2.2
  have hAref1 : ‖fderiv ℝ Aref 0‖ ≤ M_R1 := hAref.2.2.1.trans (by
    dsimp only [M_R1]
    have h1 : 2 * d₀ * G.C_norm ≤ 2 * G.C_norm := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd0_le1 zero_le_two) (by linarith [G.hC_norm] : 0 ≤ G.C_norm)
      linarith
    linarith)
  have hAref2 : ‖iteratedFDeriv ℝ 2 Aref 0‖ ≤ M_R2 := hAref.2.2.2.trans (by
    dsimp only [M_R2]
    have h1 : 2 * d₀ * G.C_norm * (1 + G.B 2) ≤ 2 * G.C_norm * (1 + G.B 2) := by
      have hpos : 0 ≤ G.C_norm * (1 + G.B 2) := by have := G.hC_norm; have := G.hB_nn 2; positivity
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd0_le1 zero_le_two) hpos
      linarith
    linarith)
  have hP2 := iteratedFDeriv_two_mul_bound hAref.1 hΔE.1
    (by positivity) hMR1_nn hMR2_nn (by positivity) (by positivity) (by positivity)
    hAref.2.1 hAref1 hAref2 hΔE.2.1 hΔE.2.2.1 hΔE.2.2.2
  have hsub := iteratedFDeriv_two_sub_bound (hAsum.1.mul hE1.1) (hAref.1.mul hΔE.1)
  have hmul := iteratedFDeriv_two_const_mul_bound (-G0 / (2 * ((s : ℂ) * α')))
    ((hAsum.1.mul hE1.1).sub (hAref.1.mul hΔE.1))
  have hpref : ‖-G0 / (2 * ((s : ℂ) * α'))‖ = G_norm * ρ / (2 * t ^ 2) := by
    rw [norm_div, norm_neg, hG0_norm, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hs.le, ht_sq, gaussLen_sq_eq hα]
    dsimp only [ρ]; field_simp [hs.ne', hα.ne', hαn.ne']
  have hρ_le2 : ρ ≤ ρ ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hρ_pos.le hρ_ge1
  have hρ_le3 : ρ ≤ ρ ^ 3 := by
    rw [show ρ ^ 3 = ρ * ρ ^ 2 by ring]; exact le_mul_of_one_le_right hρ_pos.le (one_le_pow₀ hρ_ge1)
  have hρ2_le3 : ρ ^ 2 ≤ ρ ^ 3 := by
    rw [show ρ ^ 3 = ρ ^ 2 * ρ by ring]; exact le_mul_of_one_le_right (sq_nonneg ρ) hρ_ge1
  -- Absorb d₀/t powers in orders 0, 1, 2!
  have hB0 : ‖Asum 0 * E₁ 0 - Aref 0 * ΔE 0‖ ≤ (2 * G.C_g + 2 * K) * A * ρ * t ^ 2 * E_dec := by
    refine (norm_sub_le _ _).trans ((add_le_add hP1.1 hP2.1).trans ?_)
    rw [show 2 * G.C_g * d₀ ^ 2 * exp3 = 2 * G.C_g * t ^ 2 * ((d₀ / t) ^ 2 * exp3) by field_simp [ht_pos.ne'],
      show 2 * d₀ * (K * ρ * t * (d₀ / t) ^ 3 * exp3) = 2 * K * ρ * t ^ 2 * ((d₀ / t) ^ 4 * exp3) by field_simp [ht_pos.ne']]
    have ha : 2 * G.C_g * t ^ 2 * ((d₀ / t) ^ 2 * exp3) ≤ 2 * G.C_g * A * ρ * t ^ 2 * E_dec := by
      calc _ ≤ 2 * G.C_g * t ^ 2 * (A * E_dec) := mul_le_mul_of_nonneg_left hab2 (by positivity)
        _ = (2 * G.C_g * A * t ^ 2 * E_dec) * 1 := by ring
        _ ≤ (2 * G.C_g * A * t ^ 2 * E_dec) * ρ := mul_le_mul_of_nonneg_left hρ_ge1 (by positivity)
        _ = 2 * G.C_g * A * ρ * t ^ 2 * E_dec := by ring
    have hb : 2 * K * ρ * t ^ 2 * ((d₀ / t) ^ 4 * exp3) ≤ 2 * K * A * ρ * t ^ 2 * E_dec := by
      have h := mul_le_mul_of_nonneg_left hab4 (show 0 ≤ 2 * K * ρ * t ^ 2 by positivity); linarith only [h]
    linarith only [ha, hb]
  have hB1 : ‖fderiv ℝ (fun u => Asum u * E₁ u - Aref u * ΔE u) 0‖ ≤
      (2 * G.C_norm + 2 * G.C_g * K + M_R1 * K + 4 * K) * A * ρ ^ 2 * t * E_dec := by
    refine hsub.1.trans ((add_le_add hP1.2.1 hP2.2.1).trans ?_)
    have h1a : 2 * G.C_norm * d₀ * exp3 ≤ 2 * G.C_norm * A * ρ ^ 2 * t * E_dec := by
      rw [show 2 * G.C_norm * d₀ * exp3 = 2 * G.C_norm * t * ((d₀ / t) ^ 1 * exp3) by field_simp [ht_pos.ne']]
      calc _ ≤ 2 * G.C_norm * t * (A * E_dec) := mul_le_mul_of_nonneg_left hab1 (by positivity)
        _ = (2 * G.C_norm * A * t * E_dec) * 1 := by ring
        _ ≤ (2 * G.C_norm * A * t * E_dec) * ρ ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hρ_ge1) (by positivity)
        _ = 2 * G.C_norm * A * ρ ^ 2 * t * E_dec := by ring
    have h1b : 2 * G.C_g * d₀ ^ 2 * (K * ρ * t⁻¹ * (d₀ / t) * exp3) ≤ 2 * G.C_g * K * A * ρ ^ 2 * t * E_dec := by
      rw [show 2 * G.C_g * d₀ ^ 2 * (K * ρ * t⁻¹ * (d₀ / t) * exp3) =
        2 * G.C_g * K * ρ * t * ((d₀ / t) ^ 3 * exp3) by field_simp [ht_pos.ne']]
      calc _ ≤ 2 * G.C_g * K * ρ * t * (A * E_dec) := mul_le_mul_of_nonneg_left hab3 (by positivity)
        _ = (2 * G.C_g * K * A) * ρ * (t * E_dec) := by ring
        _ ≤ (2 * G.C_g * K * A) * ρ ^ 2 * (t * E_dec) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ_le2 (by positivity)) (by positivity)
        _ = 2 * G.C_g * K * A * ρ ^ 2 * t * E_dec := by ring
    have h2a : M_R1 * (K * ρ * t * (d₀ / t) ^ 3 * exp3) ≤ M_R1 * K * A * ρ ^ 2 * t * E_dec := by
      rw [show M_R1 * (K * ρ * t * (d₀ / t) ^ 3 * exp3) = M_R1 * K * ρ * t * ((d₀ / t) ^ 3 * exp3) by ring]
      calc _ ≤ M_R1 * K * ρ * t * (A * E_dec) := mul_le_mul_of_nonneg_left hab3 (by positivity)
        _ = (M_R1 * K * A) * ρ * (t * E_dec) := by ring
        _ ≤ (M_R1 * K * A) * ρ ^ 2 * (t * E_dec) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ_le2 (by positivity)) (by positivity)
        _ = M_R1 * K * A * ρ ^ 2 * t * E_dec := by ring
    have h2b : 2 * d₀ * (K * ρ ^ 2 * ((d₀ / t) ^ 2 + (d₀ / t) ^ 4) * exp3) ≤ 4 * K * A * ρ ^ 2 * t * E_dec := by
      rw [show 2 * d₀ * (K * ρ ^ 2 * ((d₀ / t) ^ 2 + (d₀ / t) ^ 4) * exp3) =
        2 * K * ρ ^ 2 * t * ((d₀ / t) ^ 3 * exp3 + (d₀ / t) ^ 5 * exp3) by field_simp [ht_pos.ne']]
      calc _ ≤ 2 * K * ρ ^ 2 * t * (A * E_dec + A * E_dec) := mul_le_mul_of_nonneg_left (add_le_add hab3 hab5) (by positivity)
        _ = 4 * K * A * ρ ^ 2 * t * E_dec := by ring
    linarith only [h1a, h1b, h2a, h2b]
  have hB2_bd : ‖iteratedFDeriv ℝ 2 (fun u => Asum u * E₁ u - Aref u * ΔE u) 0‖ ≤
      (M_A2 + 4 * G.C_norm * K + 4 * G.C_g * K + M_R2 * K + 4 * M_R1 * K + 6 * K) * A * ρ ^ 3 * E_dec := by
    refine hsub.2.trans ((add_le_add hP1.2.2 hP2.2.2).trans ?_)
    have h1a : M_A2 * exp3 ≤ M_A2 * A * ρ ^ 3 * E_dec := by
      have h1 : 1 ≤ A * ρ ^ 3 := one_le_mul_of_one_le_of_one_le hA_ge1 (one_le_pow₀ hρ_ge1)
      calc M_A2 * exp3 ≤ M_A2 * E_dec := mul_le_mul_of_nonneg_left hexp3_le hMA2_nn
        _ = (M_A2 * E_dec) * 1 := (mul_one _).symm
        _ ≤ (M_A2 * E_dec) * (A * ρ ^ 3) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = M_A2 * A * ρ ^ 3 * E_dec := by ring
    have h1b : 2 * (2 * G.C_norm * d₀) * (K * ρ * t⁻¹ * (d₀ / t) * exp3) ≤ 4 * G.C_norm * K * A * ρ ^ 3 * E_dec := by
      rw [show 2 * (2 * G.C_norm * d₀) * (K * ρ * t⁻¹ * (d₀ / t) * exp3) =
        4 * G.C_norm * K * ρ * ((d₀ / t) ^ 2 * exp3) by field_simp [ht_pos.ne']; ring]
      calc _ ≤ 4 * G.C_norm * K * ρ * (A * E_dec) := mul_le_mul_of_nonneg_left hab2 (by positivity)
        _ = (4 * G.C_norm * K * A) * ρ * E_dec := by ring
        _ ≤ (4 * G.C_norm * K * A) * ρ ^ 3 * E_dec := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ_le3 (by positivity)) hEdec_pos.le
        _ = 4 * G.C_norm * K * A * ρ ^ 3 * E_dec := by ring
    have h1c : 2 * G.C_g * d₀ ^ 2 * (K * ρ ^ 2 * t⁻¹ ^ 2 * (1 + (d₀ / t) ^ 2) * exp3) ≤ 4 * G.C_g * K * A * ρ ^ 3 * E_dec := by
      rw [show 2 * G.C_g * d₀ ^ 2 * (K * ρ ^ 2 * t⁻¹ ^ 2 * (1 + (d₀ / t) ^ 2) * exp3) =
        2 * G.C_g * K * ρ ^ 2 * ((d₀ / t) ^ 2 * exp3 + (d₀ / t) ^ 4 * exp3) by field_simp [ht_pos.ne']]
      calc _ ≤ 2 * G.C_g * K * ρ ^ 2 * (A * E_dec + A * E_dec) := mul_le_mul_of_nonneg_left (add_le_add hab2 hab4) (by positivity)
        _ = (4 * G.C_g * K * A) * ρ ^ 2 * E_dec := by ring
        _ ≤ (4 * G.C_g * K * A) * ρ ^ 3 * E_dec := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ2_le3 (by positivity)) hEdec_pos.le
        _ = 4 * G.C_g * K * A * ρ ^ 3 * E_dec := by ring
    have h2a : M_R2 * (K * ρ * t * (d₀ / t) ^ 3 * exp3) ≤ M_R2 * K * A * ρ ^ 3 * E_dec := by
      rw [show M_R2 * (K * ρ * t * (d₀ / t) ^ 3 * exp3) = M_R2 * K * ρ * t * ((d₀ / t) ^ 3 * exp3) by ring]
      have hK_nn : 0 ≤ K := zero_le_one.trans hK_ge1
      have hMR2Kρ_nn : 0 ≤ M_R2 * K * ρ := mul_nonneg (mul_nonneg hMR2_nn hK_nn) hρ_pos.le
      calc _ ≤ M_R2 * K * ρ * t * (A * E_dec) := mul_le_mul_of_nonneg_left hab3 (mul_nonneg hMR2Kρ_nn ht_pos.le)
        _ ≤ M_R2 * K * ρ * 1 * (A * E_dec) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_le1 hMR2Kρ_nn) (mul_nonneg (zero_le_one.trans hA_ge1) hEdec_pos.le)
        _ = (M_R2 * K * A) * ρ * E_dec := by ring
        _ ≤ (M_R2 * K * A) * ρ ^ 3 * E_dec := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ_le3 (mul_nonneg (mul_nonneg hMR2_nn hK_nn) (zero_le_one.trans hA_ge1))) hEdec_pos.le
        _ = M_R2 * K * A * ρ ^ 3 * E_dec := by ring
    have h2b : 2 * M_R1 * (K * ρ ^ 2 * ((d₀ / t) ^ 2 + (d₀ / t) ^ 4) * exp3) ≤ 4 * M_R1 * K * A * ρ ^ 3 * E_dec := by
      rw [show 2 * M_R1 * (K * ρ ^ 2 * ((d₀ / t) ^ 2 + (d₀ / t) ^ 4) * exp3) =
        2 * M_R1 * K * ρ ^ 2 * ((d₀ / t) ^ 2 * exp3 + (d₀ / t) ^ 4 * exp3) by ring]
      have hK_nn : 0 ≤ K := zero_le_one.trans hK_ge1
      have hA_nn : 0 ≤ A := zero_le_one.trans hA_ge1
      calc _ ≤ 2 * M_R1 * K * ρ ^ 2 * (A * E_dec + A * E_dec) :=
            mul_le_mul_of_nonneg_left (add_le_add hab2 hab4) (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hMR1_nn) hK_nn) (sq_nonneg ρ))
        _ = (4 * M_R1 * K * A) * ρ ^ 2 * E_dec := by ring
        _ ≤ (4 * M_R1 * K * A) * ρ ^ 3 * E_dec :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ2_le3 (mul_nonneg (mul_nonneg (mul_nonneg zero_le_four hMR1_nn) hK_nn) hA_nn)) hEdec_pos.le
        _ = 4 * M_R1 * K * A * ρ ^ 3 * E_dec := by ring
    have h2c : 2 * d₀ * (K * ρ ^ 3 * t⁻¹ * ((d₀ / t) ^ 1 + (d₀ / t) ^ 3 + (d₀ / t) ^ 5) * exp3) ≤ 6 * K * A * ρ ^ 3 * E_dec := by
      rw [show 2 * d₀ * (K * ρ ^ 3 * t⁻¹ * ((d₀ / t) ^ 1 + (d₀ / t) ^ 3 + (d₀ / t) ^ 5) * exp3) =
        2 * K * ρ ^ 3 * ((d₀ / t) ^ 2 * exp3 + (d₀ / t) ^ 4 * exp3 + (d₀ / t) ^ 6 * exp3) by field_simp [ht_pos.ne']]
      calc _ ≤ 2 * K * ρ ^ 3 * (A * E_dec + A * E_dec + A * E_dec) :=
            mul_le_mul_of_nonneg_left (add_le_add (add_le_add hab2 hab4) hab6) (mul_nonneg (mul_nonneg zero_le_two (zero_le_one.trans hK_ge1)) (pow_nonneg hρ_pos.le 3))
        _ = 6 * K * A * ρ ^ 3 * E_dec := by ring
    linarith only [h1a, h1b, h1c, h2a, h2b, h2c]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hgy_ev.eq_of_nhds, norm_mul, hpref]
    calc G_norm * ρ / (2 * t ^ 2) * ‖Asum 0 * E₁ 0 - Aref 0 * ΔE 0‖
        ≤ G_norm * ρ / (2 * t ^ 2) * ((2 * G.C_g + 2 * K) * A * ρ * t ^ 2 * E_dec) :=
          mul_le_mul_of_nonneg_left hB0 (by positivity)
      _ = ((2 * G.C_g + 2 * K) * A / 2) * (ρ ^ 2 * G_norm * E_dec) := by field_simp [ht_pos.ne']
      _ ≤ C_cn * (ρ ^ 2 * G_norm * E_dec) := mul_le_mul_of_nonneg_right h0_coef (by positivity)
      _ = C_cn * ρ ^ 2 * G_norm * E_dec := by ring
  · rw [hgy_ev.fderiv_eq]
    refine hmul.1.trans ?_; rw [hpref]
    calc G_norm * ρ / (2 * t ^ 2) * _
        ≤ G_norm * ρ / (2 * t ^ 2) * ((2 * G.C_norm + 2 * G.C_g * K + M_R1 * K + 4 * K) * A * ρ ^ 2 * t * E_dec) :=
          mul_le_mul_of_nonneg_left hB1 (by positivity)
      _ = ((2 * G.C_norm + 2 * G.C_g * K + M_R1 * K + 4 * K) * A / 2) * (ρ ^ 3 * t⁻¹ * G_norm * E_dec) := by
          field_simp [ht_pos.ne']
      _ ≤ C_cn * (ρ ^ 3 * t⁻¹ * G_norm * E_dec) := mul_le_mul_of_nonneg_right h1_coef (by positivity)
      _ = C_cn * ρ ^ 3 * t⁻¹ * G_norm * E_dec := by ring
  · rw [(hgy_ev.iteratedFDeriv ℝ 2).eq_of_nhds]
    refine hmul.2.trans ?_; rw [hpref]
    calc G_norm * ρ / (2 * t ^ 2) * _
        ≤ G_norm * ρ / (2 * t ^ 2) *
            ((M_A2 + 4 * G.C_norm * K + 4 * G.C_g * K + M_R2 * K + 4 * M_R1 * K + 6 * K) * A * ρ ^ 3 * E_dec) :=
          mul_le_mul_of_nonneg_left hB2_bd (by positivity)
      _ = ((M_A2 + 4 * G.C_norm * K + 4 * G.C_g * K + M_R2 * K + 4 * M_R1 * K + 6 * K) * A / 2) *
            (ρ ^ 4 * t⁻¹ ^ 2 * G_norm * E_dec) := by field_simp [ht_pos.ne']
      _ ≤ C_cn * (ρ ^ 4 * t⁻¹ ^ 2 * G_norm * E_dec) := mul_le_mul_of_nonneg_right h2_coef (by positivity)
      _ = C_cn * ρ ^ 4 * t⁻¹ ^ 2 * G_norm * E_dec := by ring
  · exact (hndt hα hL hs hs1 hx hsdx hy_b hxy hyD ch hB2).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)) hGnorm_pos.le) hEdec_pos.le)

/-! ## Section 4: Unified weighted pointwise bounds for `heatParamLift` and `heatParamResLift` -/

/-- Helper: outside the active collar `Real.sqrt s * gaussLen α' < sd Ω y`, both `heatParamLift`
and `heatParamResLift` vanish identically! -/
theorem heatParamLift_and_res_eq_zero_of_lt {Ω D : Set (V (n + 1))} (hΩ : Domain Ω) (hD : Partition Ω D)
    (G : HeatGeom Ω D) {α' : ℂ} (hα : 0 < α'.re) (hL : gaussLen α' ≤ G.r₁ / 8)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) {x y : V (n + 1)} (hy : y ∈ Ω)
    (hgt : Real.sqrt s * gaussLen α' < sd Ω y) :
    heatParamLift G α' s x y = 0 ∧ heatParamResLift G α' s x y = 0 := by
  have hw_pos : 0 < scaleW α' s := scaleW_pos hα hs
  have hw_half : scaleW α' s / 2 = Real.sqrt s * gaussLen α' := by unfold scaleW; ring
  have hsdy_pos : 0 < sd Ω y := (sd_positive hΩ.2.2.1 (Collar.exterior_nonempty hΩ)).mpr hy
  have habs_gt : scaleW α' s / 2 < |sd Ω y| := by rw [abs_of_pos hsdy_pos, hw_half]; exact hgt
  have hlift_ev : heatParamLift G α' s x =ᶠ[𝓝 y] fun _ => 0 := by
    have ho : IsOpen {z : V (n + 1) | scaleW α' s / 2 < |sd Ω z|} :=
      isOpen_lt continuous_const (Collar.sd_cont Ω).abs
    filter_upwards [ho.mem_nhds habs_gt] with z hz
    exact liftPartition_eq_zero_of_le Ω D hw_pos (heatParamBase G α' s x) hz.le
  have hlift0 : heatParamLift G α' s x y = 0 := hlift_ev.eq_of_nhds
  have hlap0 : lap (heatParamLift G α' s x) y = 0 := by
    have hcd : ContDiff ℝ ∞ (heatParamLift G α' s x) :=
      liftPartition_contDiff hΩ hD hw_pos (scaleW_le_rc G hα hL hs1)
        (fun z hz => ⟨(G.hcol z hz).1, (G.hcol z hz).2.2⟩) (heatParamBase_contDiff_y G α' s x)
    rw [lap_eq_sum_partialAt hcd y]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hp0 : partialAt i (heatParamLift G α' s x) =ᶠ[𝓝 y] fun _ => 0 := by
      have ho : IsOpen {z : V (n + 1) | scaleW α' s / 2 < |sd Ω z|} :=
        isOpen_lt continuous_const (Collar.sd_cont Ω).abs
      filter_upwards [ho.mem_nhds habs_gt] with z hz
      have hloc : heatParamLift G α' s x =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [ho.mem_nhds hz] with w hw
        exact liftPartition_eq_zero_of_le Ω D hw_pos (heatParamBase G α' s x) hw.le
      unfold partialAt; rw [hloc.fderiv_eq]; simp
    change fderiv ℝ (partialAt i (heatParamLift G α' s x)) y (axis i) = 0
    rw [hp0.fderiv_eq]; simp
  have hdt0 : heatParamLiftDt G α' s x y = 0 := by
    unfold heatParamLiftDt
    dsimp only
    by_cases hlt : |sd Ω y| < scaleW α' s
    · simp only [hlt, ↓reduceIte]
      have harg_gt : (1 / 2 : ℝ) < |sd Ω y / scaleW α' s| := by
        rw [abs_div, abs_of_pos hw_pos, lt_div_iff₀ hw_pos]; linarith
      have hb_ev : (unitCollarBump : ℝ → ℝ) =ᶠ[𝓝 (sd Ω y / scaleW α' s)] fun _ => 0 := by
        have ho : IsOpen {r : ℝ | (1 / 2 : ℝ) < |r|} := isOpen_lt continuous_const continuous_abs
        filter_upwards [ho.mem_nhds harg_gt] with r hr
        exact unitCollarBump.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hr.le)
      have hb0 : unitCollarBump (sd Ω y / scaleW α' s) = 0 := hb_ev.eq_of_nhds
      have hdb0 : deriv unitCollarBump (sd Ω y / scaleW α' s) = 0 := by rw [hb_ev.deriv_eq]; simp
      split_ifs <;> simp [hb0, hdb0]
    · simp only [hlt, ↓reduceIte]
  exact ⟨hlift0, by unfold heatParamResLift; rw [hlap0, hdt0]; ring⟩

/-- **Unified Weighted Pointwise Lift & Residual Bound**: for EVERY `x, y ∈ Ω`, `0 < α'.re`,
`gaussLen α' ≤ G.r₁ / 8`, and `0 < s ≤ 1`, inside the active collar `sd Ω y ≤ Real.sqrt s * gaussLen α'`
BOTH `‖heatParamLift G α' s x y‖ / collarWeight Ω L x` AND
`‖heatParamResLift G α' s x y‖ / collarWeight Ω L x` satisfy sharp uniform bounds combining the
`O(ρ^{d/2 + 3} L^4)` far-tail and the exact Gaussian `O(ρ^2 (√s L))` / `O((√s)⁻¹ ρ^3 L)` collar terms! -/
theorem exists_heatParamLift_and_res_pointwise_bound {Ω D : Set (V (n + 1))} (hΩ : Domain Ω)
    (G : HeatGeom Ω D) :
    ∃ C_lift_pt : ℝ, 0 < C_lift_pt ∧
      ∀ {α' : ℂ}, 0 < α'.re → gaussLen α' ≤ G.r₁ / 8 →
      ∀ {s : ℝ}, 0 < s → s ≤ 1 →
      ∀ x ∈ Ω, ∀ y ∈ Ω, sd Ω y ≤ Real.sqrt s * gaussLen α' →
        let ρ : ℝ := ‖α'‖ / α'.re
        let L : ℝ := gaussLen α'
        let W : ℝ := collarWeight Ω L x
        let G_fac : ℝ := (4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
          Real.exp (-(‖y - x‖ ^ 2) / (96 * s * L ^ 2))
        ‖heatParamLift G α' s x y‖ / W ≤
          C_lift_pt * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * L ^ 4 +
          C_lift_pt * ρ ^ 2 * (Real.sqrt s * L) * G_fac ∧
        ‖heatParamResLift G α' s x y‖ / W ≤
          C_lift_pt * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * L ^ 4 +
          C_lift_pt * (Real.sqrt s)⁻¹ * ρ ^ 3 * L * G_fac := by
  obtain ⟨C_far, hCfar_pos, hfar_bd⟩ := exists_trace_far_bound hΩ G
  obtain ⟨C_cd, hCcd_pos, hcd_bd⟩ := exists_trace_collar_dir_bound hΩ G
  obtain ⟨C_cn, hCcn_pos, hcn_bd⟩ := exists_trace_collar_neu_bound hΩ G
  have huc_cd : ContDiff ℝ ∞ (unitCollarBump : ℝ → ℝ) := unitCollarBump.contDiff
  have huc_d_cont : Continuous (deriv (unitCollarBump : ℝ → ℝ)) := by
    have heq : deriv (unitCollarBump : ℝ → ℝ) = fun r => fderiv ℝ (unitCollarBump : ℝ → ℝ) r 1 := funext fun _ => rfl
    rw [heq]
    exact ((huc_cd.fderiv_right (m := (0 : ℕ∞ω)) (by simp)).clm_apply contDiff_const).continuous
  obtain ⟨B_d0, hBd0⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := (1 : ℝ))).exists_bound_of_continuousOn huc_d_cont.continuousOn
  let B_d : ℝ := max 1 B_d0
  have hBd_ge1 : 1 ≤ B_d := le_max_left _ _
  have hBd_pos : 0 < B_d := by linarith
  have hClift_pos : 0 < G.C_lift := by linarith [G.hC_lift]
  let C_lift_pt : ℝ := max (8 * (G.C_lift + B_d) * C_far) (16 * (G.C_lift + B_d) * max C_cd C_cn)
  have hCl_pos : 0 < C_lift_pt := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C_lift_pt, hCl_pos, fun {α'} hα hL {s} hs hs1 x hx y hy hsdy => ?_⟩
  intro ρ L W G_fac
  have hα0 : α' ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hα; linarith
  have hαn : 0 < ‖α'‖ := norm_pos_iff.mpr hα0
  have hL_pos : 0 < L := gaussLen_pos hα
  have hL_le1 : L ≤ 1 := hL.trans (by linarith [G.hr₁_one, G.hr₁])
  let t : ℝ := Real.sqrt s * L
  have ht_pos : 0 < t := mul_pos (Real.sqrt_pos.mpr hs) hL_pos
  have ht_le1 : t ≤ 1 := (mul_le_mul (Real.sqrt_le_one.mpr hs1) hL_le1 hL_pos.le zero_le_one).trans_eq (mul_one 1)
  have ht_sq : t ^ 2 = s * L ^ 2 := by dsimp only [t]; rw [mul_pow, Real.sq_sqrt hs.le]
  have hρ_ge1 : 1 ≤ ρ := by dsimp only [ρ]; rw [one_le_div hα]; exact Complex.re_le_norm α'
  have hρ_pos : 0 < ρ := by linarith
  have hW_pos : 0 < W := collarWeight_pos _ _ _
  have hGfac_nn : 0 ≤ G_fac := by dsimp only [G_fac]; positivity
  have hsdy_pos : 0 < sd Ω y := (sd_positive hΩ.2.2.1 (Collar.exterior_nonempty hΩ)).mpr hy
  have hw_eq : scaleW α' s = 2 * t := by unfold scaleW; dsimp only [t, L]; ring
  have hw_pos : 0 < scaleW α' s := scaleW_pos hα hs
  have hw_le_min : scaleW α' s ≤ min G.r_c 1 := le_min (scaleW_le_rc G hα hL hs1) (by
    rw [hw_eq]
    have ht_r18 : t ≤ G.r₁ / 8 := (mul_le_of_le_one_left hL_pos.le (Real.sqrt_le_one.mpr hs1)).trans hL
    linarith [G.hr₁_one, G.hr₁])
  have hsdy_half : |sd Ω y| ≤ scaleW α' s / 2 := by rw [abs_of_pos hsdy_pos, hw_eq]; linarith
  have hsdy_rc : |sd Ω y| ≤ G.r_c := hsdy_half.trans (by linarith [scaleW_le_rc G hα hL hs1])
  let y_b : V (n + 1) := retract Ω y
  have hy_b : y_b ∈ frontier Ω := (G.hcol y hsdy_rc).2.2
  obtain ⟨ch, _, hch_B⟩ := G.hatlas y_b hy_b
  have hB2 : ‖iteratedFDeriv ℝ 2 ch.φ 0‖ ≤ G.B 2 := hch_B 2 0
  -- Shared bound on ‖heatParamLiftDt‖ in terms of M₀ and M_dt!
  have hdt_master : ∀ (M₀ M_dt : ℝ), 0 ≤ M₀ → 0 ≤ M_dt →
      ‖partTraceVal Ω D (heatParamBase G α' s x) y_b‖ ≤ M₀ →
      ‖partTraceVal Ω D (heatParamBaseDt G α' s x) y_b‖ ≤ M_dt →
      (if y_b ∈ D then
        ‖heatParamLiftDt G α' s x y‖ ≤ B_d * (s⁻¹ * M₀ + M_dt)
      else
        ‖heatParamLiftDt G α' s x y‖ ≤ B_d * (s⁻¹ * t * M₀ + t * M_dt)) := fun M₀ M_dt hM0 hMdt hv0 hvdt => by
    have hlt : |sd Ω y| < scaleW α' s := lt_of_le_of_lt hsdy_half (half_lt_self hw_pos)
    have harg_mem : sd Ω y / scaleW α' s ∈ Icc (-1 : ℝ) 1 := by
      have h1 : |sd Ω y / scaleW α' s| ≤ 1 / 2 := by rw [abs_div, abs_of_pos hw_pos, div_le_iff₀ hw_pos]; linarith
      exact ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩
    have hdb_le : |deriv unitCollarBump (sd Ω y / scaleW α' s)| ≤ B_d := by
      have := hBd0 _ harg_mem; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_right _ _)
    have hb_le : |unitCollarBump (sd Ω y / scaleW α' s)| ≤ 1 := by
      rw [abs_of_nonneg unitCollarBump.nonneg]; exact unitCollarBump.le_one
    have hdtB_le : |-(sd Ω y * (L / Real.sqrt s) / scaleW α' s ^ 2) * deriv unitCollarBump (sd Ω y / scaleW α' s)| ≤
        B_d * s⁻¹ := by
      rw [abs_mul, abs_neg, abs_div, abs_mul, abs_of_pos hsdy_pos, abs_of_pos (div_pos hL_pos (Real.sqrt_pos.mpr hs)),
        abs_of_pos (sq_pos_of_pos hw_pos)]
      have hfrac : sd Ω y * (L / Real.sqrt s) / scaleW α' s ^ 2 ≤ s⁻¹ := by
        rw [hw_eq, show (2 * t) ^ 2 = 4 * t ^ 2 by ring, ht_sq]
        have h1 : sd Ω y * (L / Real.sqrt s) ≤ t * (L / Real.sqrt s) :=
          mul_le_mul_of_nonneg_right hsdy (by positivity)
        have h2 : t * (L / Real.sqrt s) / (4 * (s * L ^ 2)) = (4 * s)⁻¹ := by
          dsimp only [t]; field_simp [hs.ne', hL_pos.ne', (Real.sqrt_pos.mpr hs).ne']
        calc sd Ω y * (L / Real.sqrt s) / (4 * (s * L ^ 2))
            ≤ t * (L / Real.sqrt s) / (4 * (s * L ^ 2)) := div_le_div_of_nonneg_right h1 (by positivity)
          _ = (4 * s)⁻¹ := h2
          _ ≤ s⁻¹ := by rw [inv_le_inv₀ (by positivity) hs]; linarith
      calc _ ≤ s⁻¹ * B_d := mul_le_mul hfrac hdb_le (abs_nonneg _) (by positivity)
        _ = B_d * s⁻¹ := mul_comm _ _
    unfold heatParamLiftDt
    dsimp only
    simp only [hlt, ↓reduceIte]
    by_cases hyD : y_b ∈ D
    · have hyD' : retract Ω y ∈ D := hyD
      simp only [hyD, hyD', ↓reduceIte]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have t1 : _ * ‖partTraceVal Ω D (heatParamBase G α' s x) y_b‖ ≤ B_d * s⁻¹ * M₀ :=
        mul_le_mul hdtB_le hv0 (norm_nonneg _) (by positivity)
      have t2 : _ * ‖partTraceVal Ω D (heatParamBaseDt G α' s x) y_b‖ ≤ B_d * M_dt :=
        mul_le_mul (hb_le.trans hBd_ge1) hvdt (norm_nonneg _) hBd_pos.le
      linarith
    · have hyD' : retract Ω y ∉ D := hyD
      simp only [hyD, hyD', ↓reduceIte]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have h_eq1 : |-sd Ω y * (-(sd Ω y * (gaussLen α' / Real.sqrt s) / scaleW α' s ^ 2) *
          deriv unitCollarBump (sd Ω y / scaleW α' s))| =
          sd Ω y * |-(sd Ω y * (L / Real.sqrt s) / scaleW α' s ^ 2) * deriv unitCollarBump (sd Ω y / scaleW α' s)| := by
        rw [abs_mul, abs_neg, abs_of_pos hsdy_pos]
      have h_eq2 : |-sd Ω y * unitCollarBump (sd Ω y / scaleW α' s)| =
          sd Ω y * |unitCollarBump (sd Ω y / scaleW α' s)| := by
        rw [abs_mul, abs_neg, abs_of_pos hsdy_pos]
      rw [h_eq1, h_eq2]
      have t1 : sd Ω y * |-(sd Ω y * (L / Real.sqrt s) / scaleW α' s ^ 2) * deriv unitCollarBump (sd Ω y / scaleW α' s)| *
            ‖partTraceVal Ω D (heatParamBase G α' s x) (retract Ω y)‖ ≤ B_d * (s⁻¹ * t * M₀) := by
        calc _ ≤ (t * (B_d * s⁻¹)) * M₀ := mul_le_mul (mul_le_mul hsdy hdtB_le (abs_nonneg _) ht_pos.le) hv0 (norm_nonneg _) (by positivity)
          _ = B_d * (s⁻¹ * t * M₀) := by ring
      have t2 : sd Ω y * |unitCollarBump (sd Ω y / scaleW α' s)| *
            ‖partTraceVal Ω D (heatParamBaseDt G α' s x) (retract Ω y)‖ ≤ B_d * (t * M_dt) := by
        calc _ ≤ (t * B_d) * M_dt := mul_le_mul (mul_le_mul hsdy (hb_le.trans hBd_ge1) (abs_nonneg _) ht_pos.le) hvdt (norm_nonneg _) (by positivity)
          _ = B_d * (t * M_dt) := by ring
      linarith only [t1, t2]
  have hαn_eq : ‖α'‖ = t ^ 2 / (s * ρ) := by
    rw [ht_sq, gaussLen_sq_eq hα]; dsimp only [ρ]; field_simp [hs.ne', hα.ne', hαn.ne']
  -- Now split into 3 exhaustive geometric cases on (x, y_b)!
  by_cases hgt : G.r₁ / 2 < ‖y_b - x‖
  · -- Case 0: y_b strictly outside locBump support → identically 0!
    have hbase0 : heatParamBase G α' s x =ᶠ[𝓝 y_b] fun _ => 0 := by
      have ho : IsOpen {z : V (n + 1) | G.r₁ / 2 < ‖z - x‖} :=
        isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
      filter_upwards [ho.mem_nhds hgt] with z hz
      have hloc0 : locBump G (z - x) = 0 := (locBump G).zero_of_le_dist (by rw [dist_zero_right]; exact hz.le)
      unfold heatParamBase; simp [hloc0]
    have hdt0 : heatParamBaseDt G α' s x =ᶠ[𝓝 y_b] fun _ => 0 := by
      have ho : IsOpen {z : V (n + 1) | G.r₁ / 2 < ‖z - x‖} :=
        isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
      filter_upwards [ho.mem_nhds hgt] with z hz
      have hloc0 : locBump G (z - x) = 0 := (locBump G).zero_of_le_dist (by rw [dist_zero_right]; exact hz.le)
      unfold heatParamBaseDt; simp [hloc0]
    obtain ⟨hγ_cd, _, _, _⟩ := chartSurf_C2_props hΩ hy_b ch (G.hB_nn 2) hB2
    have hgy0 : (fun u => partTraceVal Ω D (heatParamBase G α' s x) (chartSurf ch u)) =ᶠ[𝓝 (0 : V n)] fun _ => 0 := by
      have ho : IsOpen {z : V (n + 1) | G.r₁ / 2 < ‖z - x‖} :=
        isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
      filter_upwards [hγ_cd.continuous.continuousAt.eventually (by rw [chartSurf_zero]; exact ho.mem_nhds hgt)] with u hu
      have hloc_u : heatParamBase G α' s x =ᶠ[𝓝 (chartSurf ch u)] fun _ => 0 := by
        filter_upwards [ho.mem_nhds hu] with z hz
        have hloc0 : locBump G (z - x) = 0 := (locBump G).zero_of_le_dist (by rw [dist_zero_right]; exact hz.le)
        unfold heatParamBase; simp [hloc0]
      unfold partTraceVal; split_ifs
      · exact hloc_u.eq_of_nhds
      · rw [hloc_u.fderiv_eq]; simp
    have hptdt0 : partTraceVal Ω D (heatParamBaseDt G α' s x) y_b = 0 := by
      unfold partTraceVal; split_ifs
      · exact hdt0.eq_of_nhds
      · rw [hdt0.fderiv_eq]; simp
    have hC2 := G.hlift_C2 (scaleW α' s) hw_pos hw_le_min (heatParamBase G α' s x)
      (heatParamBase_contDiff_y G α' s x) y hsdy_half ch 0 0 0 le_rfl le_rfl le_rfl
      (by change ‖partTraceVal Ω D (heatParamBase G α' s x) (chartSurf ch 0)‖ ≤ 0; rw [hgy0.eq_of_nhds, norm_zero])
      (by change ‖fderiv ℝ (fun u => partTraceVal Ω D (heatParamBase G α' s x) (chartSurf ch u)) 0‖ ≤ 0; rw [hgy0.fderiv_eq]; simp)
      (by change ‖iteratedFDeriv ℝ 2 (fun u => partTraceVal Ω D (heatParamBase G α' s x) (chartSurf ch u)) 0‖ ≤ 0; rw [(hgy0.iteratedFDeriv ℝ 2).eq_of_nhds]; simp)
    have hdm := hdt_master 0 0 le_rfl le_rfl (by have h0 := hgy0.eq_of_nhds; rw [chartSurf_zero] at h0; rw [h0, norm_zero])
      (by rw [hptdt0, norm_zero])
    have hlift0 : ‖heatParamLift G α' s x y‖ = 0 := by
      unfold heatParamLift; split_ifs at hC2 with hD
      · exact le_antisymm (by simpa using hC2.1) (norm_nonneg _)
      · exact le_antisymm (by simpa using hC2.1) (norm_nonneg _)
    have hres0 : ‖heatParamResLift G α' s x y‖ = 0 := by
      unfold heatParamResLift
      have hlap0 : ‖lap (heatParamLift G α' s x) y‖ = 0 := by
        unfold heatParamLift; split_ifs at hC2 with hD
        · exact le_antisymm (by simpa using hC2.2) (norm_nonneg _)
        · exact le_antisymm (by simpa using hC2.2) (norm_nonneg _)
      have hdt0' : ‖heatParamLiftDt G α' s x y‖ = 0 := by
        split_ifs at hdm with hD
        · exact le_antisymm (by simpa using hdm) (norm_nonneg _)
        · exact le_antisymm (by simpa using hdm) (norm_nonneg _)
      have h1 : ‖α' * lap (heatParamLift G α' s x) y - heatParamLiftDt G α' s x y‖ ≤ 0 := by
        refine (norm_sub_le _ _).trans ?_; rw [norm_mul, hlap0, hdt0']; simp
      exact le_antisymm h1 (norm_nonneg _)
    rw [hlift0, hres0, zero_div]
    exact ⟨by positivity, by positivity⟩
  · push Not at hgt
    by_cases hfar : G.r₁ / 4 ≤ sd Ω x ∨ G.r₁ / 4 ≤ ‖y_b - x‖
    · -- Subcase 2A: Far / Annulus!
      obtain ⟨hg0, hg1, hg2, hdt_far⟩ := hfar_bd hα hL hs hs1 hx hy_b hgt hfar ch hB2
      let M_f : ℝ := C_far * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * t ^ 6 * W
      have hMf_nn : 0 ≤ M_f := by dsimp only [M_f]; positivity
      have hC2 := G.hlift_C2 (scaleW α' s) hw_pos hw_le_min (heatParamBase G α' s x)
        (heatParamBase_contDiff_y G α' s x) y hsdy_half ch M_f M_f M_f hMf_nn hMf_nn hMf_nn hg0 hg1 hg2
      have hdm := hdt_master M_f (C_far * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * s⁻¹ * t ^ 6 * W) hMf_nn (by positivity)
        (by dsimp only [M_f]; simpa [chartSurf_zero] using hg0) hdt_far
      have ht6_le_L4 : t ^ 6 ≤ L ^ 4 := by
        rw [show t ^ 6 = (t ^ 2) ^ 3 by ring, ht_sq, mul_pow]
        have hs3 : s ^ 3 ≤ 1 := pow_le_one₀ hs.le hs1
        have hL6 : L ^ 6 ≤ L ^ 4 := pow_le_pow_of_le_one hL_pos.le hL_le1 (by omega)
        calc s ^ 3 * (L ^ 2) ^ 3 ≤ 1 * L ^ 4 := mul_le_mul hs3 (by rw [show (L ^ 2) ^ 3 = L ^ 6 by ring]; exact hL6) (by positivity) zero_le_one
          _ = L ^ 4 := one_mul _
      have hs_inv_t6_le_L4 : s⁻¹ * t ^ 6 ≤ L ^ 4 := by
        rw [show t ^ 6 = (t ^ 2) ^ 3 by ring, ht_sq, mul_pow,
          show s⁻¹ * (s ^ 3 * (L ^ 2) ^ 3) = s ^ 2 * L ^ 6 by field_simp [hs.ne']]
        calc s ^ 2 * L ^ 6 ≤ 1 * L ^ 4 :=
              mul_le_mul (pow_le_one₀ hs.le hs1) (pow_le_pow_of_le_one hL_pos.le hL_le1 (by omega)) (by positivity) zero_le_one
          _ = L ^ 4 := one_mul _
      have hCfar_big : 8 * (G.C_lift + B_d) * C_far ≤ C_lift_pt := le_max_left _ _
      constructor
      · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
        rw [div_le_iff₀ hW_pos]
        have hlift_le : ‖heatParamLift G α' s x y‖ ≤ 2 * G.C_lift * M_f := by
          unfold heatParamLift
          split_ifs at hC2 with hD
          · linarith only [hC2.1, mul_nonneg hClift_pos.le hMf_nn]
          · have hw2 : scaleW α' s ≤ 2 := by rw [hw_eq]; linarith only [ht_le1]
            exact hC2.1.trans (by
              have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw2 hClift_pos.le) hMf_nn
              linarith only [h1])
        have h2C_le : 2 * G.C_lift * C_far ≤ C_lift_pt := by
          have h1 : 0 ≤ B_d * C_far := mul_nonneg hBd_pos.le hCfar_pos.le
          have h2 : 0 ≤ G.C_lift * C_far := mul_nonneg hClift_pos.le hCfar_pos.le
          linarith only [hCfar_big, h1, h2]
        calc ‖heatParamLift G α' s x y‖ ≤ 2 * G.C_lift * M_f := hlift_le
          _ = (2 * G.C_lift * C_far) * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * t ^ 6 * W := by dsimp only [M_f]; ring
          _ ≤ C_lift_pt * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * L ^ 4 * W :=
              mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right h2C_le (by positivity))
                ht6_le_L4 (by positivity) (by positivity)) hW_pos.le
      · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
        rw [div_le_iff₀ hW_pos]
        unfold heatParamResLift
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul]
        have hlap_term : ‖α'‖ * ‖lap (heatParamLift G α' s x) y‖ ≤ 4 * G.C_lift * (s⁻¹ * M_f) := by
          unfold heatParamLift
          split_ifs at hC2 with hD
          · refine (mul_le_mul_of_nonneg_left hC2.2 hαn.le).trans ?_
            rw [hαn_eq, hw_eq]
            have h1 : t ^ 2 / (s * ρ) * (G.C_lift * ((2 * t)⁻¹ ^ 2 * M_f + (2 * t)⁻¹ * M_f + M_f)) =
                G.C_lift * (1 / 4 + t / 2 + t ^ 2) * ρ⁻¹ * (s⁻¹ * M_f) := by field_simp [hs.ne', ht_pos.ne', hρ_pos.ne']; ring
            rw [h1]
            have hpoly : (1 / 4 + t / 2 + t ^ 2) * ρ⁻¹ ≤ 4 := by
              have ht2 : t ^ 2 ≤ 1 := pow_le_one₀ ht_pos.le ht_le1
              have ha : 1 / 4 + t / 2 + t ^ 2 ≤ 4 := by linarith only [ht_le1, ht2]
              have hb : ρ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hρ_ge1
              exact (mul_le_mul ha hb (by positivity) (by norm_num)).trans_eq (mul_one 4)
            calc G.C_lift * (1 / 4 + t / 2 + t ^ 2) * ρ⁻¹ * (s⁻¹ * M_f)
                = G.C_lift * ((1 / 4 + t / 2 + t ^ 2) * ρ⁻¹) * (s⁻¹ * M_f) := by ring
              _ ≤ G.C_lift * 4 * (s⁻¹ * M_f) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly hClift_pos.le) (by positivity)
              _ = 4 * G.C_lift * (s⁻¹ * M_f) := by ring
          · refine (mul_le_mul_of_nonneg_left hC2.2 hαn.le).trans ?_
            rw [hαn_eq, hw_eq]
            have h1 : t ^ 2 / (s * ρ) * (G.C_lift * ((2 * t)⁻¹ * M_f + M_f + (2 * t) * M_f)) =
                G.C_lift * (t / 2 + t ^ 2 + 2 * t ^ 3) * ρ⁻¹ * (s⁻¹ * M_f) := by field_simp [hs.ne', ht_pos.ne', hρ_pos.ne']
            rw [h1]
            have hpoly : (t / 2 + t ^ 2 + 2 * t ^ 3) * ρ⁻¹ ≤ 4 := by
              have ht2 : t ^ 2 ≤ 1 := pow_le_one₀ ht_pos.le ht_le1
              have ht3 : t ^ 3 ≤ 1 := pow_le_one₀ ht_pos.le ht_le1
              have ha : t / 2 + t ^ 2 + 2 * t ^ 3 ≤ 4 := by linarith only [ht_le1, ht2, ht3]
              have hb : ρ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hρ_ge1
              exact (mul_le_mul ha hb (by positivity) (by norm_num)).trans_eq (mul_one 4)
            calc G.C_lift * (t / 2 + t ^ 2 + 2 * t ^ 3) * ρ⁻¹ * (s⁻¹ * M_f)
                = G.C_lift * ((t / 2 + t ^ 2 + 2 * t ^ 3) * ρ⁻¹) * (s⁻¹ * M_f) := by ring
              _ ≤ G.C_lift * 4 * (s⁻¹ * M_f) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly hClift_pos.le) (by positivity)
              _ = 4 * G.C_lift * (s⁻¹ * M_f) := by ring
        have hdt_term : ‖heatParamLiftDt G α' s x y‖ ≤ 2 * B_d * (s⁻¹ * M_f) := by
          have hrew : C_far * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * s⁻¹ * t ^ 6 * W = s⁻¹ * M_f := by dsimp only [M_f]; ring
          rw [hrew] at hdm
          split_ifs at hdm with hD
          · linarith only [hdm]
          · have h1 : t * (s⁻¹ * M_f) ≤ s⁻¹ * M_f := mul_le_of_le_one_left (by positivity) ht_le1
            have h2 : s⁻¹ * t * M_f = t * (s⁻¹ * M_f) := by ring
            have h3 : B_d * (s⁻¹ * t * M_f + t * (s⁻¹ * M_f)) ≤ B_d * (2 * (s⁻¹ * M_f)) :=
              mul_le_mul_of_nonneg_left (by linarith only [h1, h2]) hBd_pos.le
            linarith only [hdm, h3]
        have h42_le : (4 * G.C_lift + 2 * B_d) * C_far ≤ C_lift_pt := by
          have h1 : 0 ≤ G.C_lift * C_far := mul_nonneg hClift_pos.le hCfar_pos.le
          have h2 : 0 ≤ B_d * C_far := mul_nonneg hBd_pos.le hCfar_pos.le
          linarith only [hCfar_big, h1, h2]
        calc ‖α'‖ * ‖lap (heatParamLift G α' s x) y‖ + ‖heatParamLiftDt G α' s x y‖
            ≤ (4 * G.C_lift + 2 * B_d) * (s⁻¹ * M_f) := by linarith only [hlap_term, hdt_term]
          _ = ((4 * G.C_lift + 2 * B_d) * C_far) * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * (s⁻¹ * t ^ 6) * W := by dsimp only [M_f]; ring
          _ ≤ C_lift_pt * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * L ^ 4 * W :=
              mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right h42_le (by positivity))
                hs_inv_t6_le_L4 (by positivity) (by positivity)) hW_pos.le
    · -- Subcase 2B: Collar cancellation (`sd Ω x < G.r₁ / 4 ∧ ‖y_b - x‖ < G.r₁ / 4`)!
      push Not at hfar
      obtain ⟨hsdx_lt, hxy_lt⟩ := hfar
      let d₀ : ℝ := Real.sqrt (‖y_b - retract Ω x‖ ^ 2 + (sd Ω x) ^ 2)
      let E_dec : ℝ := Real.exp (-(d₀ ^ 2) / (16 * t ^ 2))
      let G_norm : ℝ := (4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2)
      have hGnorm_pos : 0 < G_norm := by dsimp only [G_norm]; positivity
      have hEdec_pos : 0 < E_dec := Real.exp_pos _
      have hexp_conv : E_dec ≤ 2 * W * Real.exp (-(‖y - x‖ ^ 2) / (96 * s * L ^ 2)) := by
        have h1 := exp_d0_to_collar_dist hΩ G hL_pos hs hs1 hx hsdx_lt.le hy hsdy hL
        have hrew : 96 * (Real.sqrt s * L) ^ 2 = 96 * s * L ^ 2 := by rw [mul_pow, Real.sq_sqrt hs.le]; ring
        rw [hrew] at h1; exact h1
      have hGnorm_Edec : G_norm * E_dec ≤ 2 * W * G_fac := by
        calc G_norm * E_dec ≤ G_norm * (2 * W * Real.exp (-(‖y - x‖ ^ 2) / (96 * s * L ^ 2))) :=
              mul_le_mul_of_nonneg_left hexp_conv hGnorm_pos.le
          _ = 2 * W * G_fac := by dsimp only [G_fac, G_norm]; ring
      have hts_eq : s⁻¹ * t = (Real.sqrt s)⁻¹ * L := by
        dsimp only [t]
        field_simp [(Real.sqrt_pos.mpr hs).ne', hs.ne']
        exact Real.sq_sqrt hs.le
      have hρ_le2 : ρ ≤ ρ ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hρ_pos.le hρ_ge1
      have hρ2_le3 : ρ ^ 2 ≤ ρ ^ 3 := by
        rw [show ρ ^ 3 = ρ ^ 2 * ρ by ring]; exact le_mul_of_one_le_right (sq_nonneg ρ) hρ_ge1
      have hC_big : 16 * (G.C_lift + B_d) * max C_cd C_cn ≤ C_lift_pt := le_max_right _ _
      by_cases hyD : y_b ∈ D
      · -- Subcase 2B Dirichlet
        obtain ⟨hg0, hg1, hg2, hdt_cd⟩ := hcd_bd hα hL hs hs1 hx hsdx_lt hy_b hxy_lt hyD ch hB2
        have hC2 := G.hlift_C2 (scaleW α' s) hw_pos hw_le_min (heatParamBase G α' s x)
          (heatParamBase_contDiff_y G α' s x) y hsdy_half ch
          (C_cd * ρ * t * G_norm * E_dec) (C_cd * ρ ^ 2 * G_norm * E_dec) (C_cd * ρ ^ 3 * t⁻¹ * G_norm * E_dec)
          (by positivity) (by positivity) (by positivity) hg0 hg1 hg2
        have hyD' : retract Ω y ∈ D := hyD
        simp only [hyD', ↓reduceIte] at hC2
        have hdm := hdt_master (C_cd * ρ * t * G_norm * E_dec) (C_cd * ρ ^ 2 * s⁻¹ * t * G_norm * E_dec)
          (by positivity) (by positivity) (by have h0 := hg0; dsimp only at h0; rw [chartSurf_zero] at h0; exact h0) hdt_cd
        simp only [hyD, ↓reduceIte] at hdm
        have hCcd_le : C_cd ≤ max C_cd C_cn := le_max_left _ _
        have h2Ccd_le : 2 * G.C_lift * C_cd ≤ C_lift_pt := by
          have h1 : 16 * (G.C_lift + B_d) * C_cd ≤ C_lift_pt :=
            (mul_le_mul_of_nonneg_left hCcd_le (by positivity)).trans hC_big
          have h2 : 0 ≤ G.C_lift * C_cd := mul_nonneg hClift_pos.le hCcd_pos.le
          have h3 : 0 ≤ B_d * C_cd := mul_nonneg hBd_pos.le hCcd_pos.le
          linarith only [h1, h2, h3]
        have h4Ccd_le : 4 * (G.C_lift + B_d) * C_cd ≤ C_lift_pt := by
          have h1 : 16 * (G.C_lift + B_d) * C_cd ≤ C_lift_pt :=
            (mul_le_mul_of_nonneg_left hCcd_le (by positivity)).trans hC_big
          have h2 : 0 ≤ (G.C_lift + B_d) * C_cd := mul_nonneg (by linarith only [hClift_pos, hBd_pos]) hCcd_pos.le
          linarith only [h1, h2]
        constructor
        · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
          rw [div_le_iff₀ hW_pos]
          calc ‖heatParamLift G α' s x y‖
              ≤ G.C_lift * (C_cd * ρ * t * G_norm * E_dec) := hC2.1
            _ = G.C_lift * C_cd * ρ * t * (G_norm * E_dec) := by ring
            _ ≤ G.C_lift * C_cd * ρ ^ 2 * t * (2 * W * G_fac) :=
                mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ_le2 (by positivity)) ht_pos.le)
                  hGnorm_Edec (by positivity) (by positivity)
            _ = (2 * G.C_lift * C_cd) * (ρ ^ 2 * t * G_fac * W) := by ring
            _ ≤ C_lift_pt * (ρ ^ 2 * t * G_fac * W) := mul_le_mul_of_nonneg_right h2Ccd_le (by positivity)
            _ = C_lift_pt * ρ ^ 2 * (Real.sqrt s * L) * G_fac * W := by ring
        · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
          rw [div_le_iff₀ hW_pos]
          unfold heatParamResLift
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul]
          have hlap_le : ‖α'‖ * ‖lap (heatParamLift G α' s x) y‖ ≤ 2 * G.C_lift * C_cd * ρ ^ 2 * s⁻¹ * t * (G_norm * E_dec) := by
            refine (mul_le_mul_of_nonneg_left hC2.2 hαn.le).trans ?_
            rw [hαn_eq, hw_eq]
            have h1 : t ^ 2 / (s * ρ) * (G.C_lift * ((2 * t)⁻¹ ^ 2 * (C_cd * ρ * t * G_norm * E_dec) +
                (2 * t)⁻¹ * (C_cd * ρ ^ 2 * G_norm * E_dec) + C_cd * ρ ^ 3 * t⁻¹ * G_norm * E_dec)) =
                G.C_lift * C_cd * (1 / 4 + ρ / 2 + ρ ^ 2) * s⁻¹ * t * (G_norm * E_dec) := by
              field_simp [hs.ne', ht_pos.ne', hρ_pos.ne']; ring
            rw [h1]
            have h1_le_ρ2 : 1 ≤ ρ ^ 2 := one_le_pow₀ hρ_ge1
            have hpoly : 1 / 4 + ρ / 2 + ρ ^ 2 ≤ 2 * ρ ^ 2 := by linarith only [h1_le_ρ2, hρ_le2]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpoly (by positivity)) (by positivity)) ht_pos.le) (by positivity) |>.trans_eq (by ring)
          have hdt_le : ‖heatParamLiftDt G α' s x y‖ ≤ 2 * B_d * C_cd * ρ ^ 2 * s⁻¹ * t * (G_norm * E_dec) := by
            refine hdm.trans ?_
            have h1 : s⁻¹ * (C_cd * ρ * t * G_norm * E_dec) ≤ C_cd * ρ ^ 2 * s⁻¹ * t * (G_norm * E_dec) := by
              calc _ = C_cd * ρ * (s⁻¹ * t * (G_norm * E_dec)) := by ring
                _ ≤ C_cd * ρ ^ 2 * (s⁻¹ * t * (G_norm * E_dec)) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ_le2 hCcd_pos.le) (by positivity)
                _ = C_cd * ρ ^ 2 * s⁻¹ * t * (G_norm * E_dec) := by ring
            have h2 : C_cd * ρ ^ 2 * s⁻¹ * t * G_norm * E_dec = C_cd * ρ ^ 2 * s⁻¹ * t * (G_norm * E_dec) := by ring
            have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2.le) hBd_pos.le
            linarith only [h3]
          calc ‖α'‖ * ‖lap (heatParamLift G α' s x) y‖ + ‖heatParamLiftDt G α' s x y‖
              ≤ (2 * G.C_lift + 2 * B_d) * C_cd * ρ ^ 2 * (s⁻¹ * t) * (G_norm * E_dec) := by linarith only [hlap_le, hdt_le]
            _ ≤ (2 * G.C_lift + 2 * B_d) * C_cd * ρ ^ 3 * (s⁻¹ * t) * (2 * W * G_fac) :=
                mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ2_le3 (by positivity)) (by positivity))
                  hGnorm_Edec (by positivity) (by positivity)
            _ = (4 * (G.C_lift + B_d) * C_cd) * ((Real.sqrt s)⁻¹ * ρ ^ 3 * L * G_fac * W) := by rw [hts_eq]; ring
            _ ≤ C_lift_pt * ((Real.sqrt s)⁻¹ * ρ ^ 3 * L * G_fac * W) := mul_le_mul_of_nonneg_right h4Ccd_le (by positivity)
            _ = C_lift_pt * (Real.sqrt s)⁻¹ * ρ ^ 3 * L * G_fac * W := by ring
      · -- Subcase 2B Neumann
        obtain ⟨hg0, hg1, hg2, hdt_cn⟩ := hcn_bd hα hL hs hs1 hx hsdx_lt hy_b hxy_lt hyD ch hB2
        have hC2 := G.hlift_C2 (scaleW α' s) hw_pos hw_le_min (heatParamBase G α' s x)
          (heatParamBase_contDiff_y G α' s x) y hsdy_half ch
          (C_cn * ρ ^ 2 * G_norm * E_dec) (C_cn * ρ ^ 3 * t⁻¹ * G_norm * E_dec) (C_cn * ρ ^ 4 * t⁻¹ ^ 2 * G_norm * E_dec)
          (by positivity) (by positivity) (by positivity) hg0 hg1 hg2
        have hyD' : retract Ω y ∉ D := hyD
        simp only [hyD', ↓reduceIte] at hC2
        have hdm := hdt_master (C_cn * ρ ^ 2 * G_norm * E_dec) (C_cn * ρ ^ 3 * s⁻¹ * G_norm * E_dec)
          (by positivity) (by positivity) (by have h0 := hg0; dsimp only at h0; rw [chartSurf_zero] at h0; exact h0) hdt_cn
        simp only [hyD, ↓reduceIte] at hdm
        have hCcn_le : C_cn ≤ max C_cd C_cn := le_max_right _ _
        have h4Ccn_le : 4 * G.C_lift * C_cn ≤ C_lift_pt := by
          have h1 : 16 * (G.C_lift + B_d) * C_cn ≤ C_lift_pt :=
            (mul_le_mul_of_nonneg_left hCcn_le (by positivity)).trans hC_big
          have h2 : 0 ≤ G.C_lift * C_cn := mul_nonneg hClift_pos.le hCcn_pos.le
          have h3 : 0 ≤ B_d * C_cn := mul_nonneg hBd_pos.le hCcn_pos.le
          linarith only [h1, h2, h3]
        have h84Ccn_le : (8 * G.C_lift + 4 * B_d) * C_cn ≤ C_lift_pt := by
          have h1 : 16 * (G.C_lift + B_d) * C_cn ≤ C_lift_pt :=
            (mul_le_mul_of_nonneg_left hCcn_le (by positivity)).trans hC_big
          have h2 : 0 ≤ G.C_lift * C_cn := mul_nonneg hClift_pos.le hCcn_pos.le
          have h3 : 0 ≤ B_d * C_cn := mul_nonneg hBd_pos.le hCcn_pos.le
          linarith only [h1, h2, h3]
        constructor
        · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
          rw [div_le_iff₀ hW_pos]
          calc ‖heatParamLift G α' s x y‖
              ≤ G.C_lift * scaleW α' s * (C_cn * ρ ^ 2 * G_norm * E_dec) := hC2.1
            _ = 2 * G.C_lift * C_cn * ρ ^ 2 * t * (G_norm * E_dec) := by rw [hw_eq]; ring
            _ ≤ 2 * G.C_lift * C_cn * ρ ^ 2 * t * (2 * W * G_fac) := mul_le_mul_of_nonneg_left hGnorm_Edec (by positivity)
            _ = (4 * G.C_lift * C_cn) * (ρ ^ 2 * t * G_fac * W) := by ring
            _ ≤ C_lift_pt * (ρ ^ 2 * t * G_fac * W) := mul_le_mul_of_nonneg_right h4Ccn_le (by positivity)
            _ = C_lift_pt * ρ ^ 2 * (Real.sqrt s * L) * G_fac * W := by ring
        · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
          rw [div_le_iff₀ hW_pos]
          unfold heatParamResLift
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul]
          have hlap_le : ‖α'‖ * ‖lap (heatParamLift G α' s x) y‖ ≤ 4 * G.C_lift * C_cn * ρ ^ 3 * s⁻¹ * t * (G_norm * E_dec) := by
            refine (mul_le_mul_of_nonneg_left hC2.2 hαn.le).trans ?_
            rw [hαn_eq, hw_eq]
            have h1 : t ^ 2 / (s * ρ) * (G.C_lift * ((2 * t)⁻¹ * (C_cn * ρ ^ 2 * G_norm * E_dec) +
                C_cn * ρ ^ 3 * t⁻¹ * G_norm * E_dec + (2 * t) * (C_cn * ρ ^ 4 * t⁻¹ ^ 2 * G_norm * E_dec))) =
                G.C_lift * C_cn * (ρ / 2 + ρ ^ 2 + 2 * ρ ^ 3) * s⁻¹ * t * (G_norm * E_dec) := by
              field_simp [hs.ne', ht_pos.ne', hρ_pos.ne']
            rw [h1]
            have hρ_le3 : ρ ≤ ρ ^ 3 := hρ_le2.trans hρ2_le3
            have hpoly : ρ / 2 + ρ ^ 2 + 2 * ρ ^ 3 ≤ 4 * ρ ^ 3 := by linarith only [hρ_le3, hρ2_le3, hρ_pos]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpoly (by positivity)) (by positivity)) ht_pos.le) (by positivity) |>.trans_eq (by ring)
          have hdt_le : ‖heatParamLiftDt G α' s x y‖ ≤ 2 * B_d * C_cn * ρ ^ 3 * s⁻¹ * t * (G_norm * E_dec) := by
            refine hdm.trans ?_
            have h1 : s⁻¹ * t * (C_cn * ρ ^ 2 * G_norm * E_dec) ≤ C_cn * ρ ^ 3 * s⁻¹ * t * (G_norm * E_dec) := by
              calc _ = C_cn * ρ ^ 2 * (s⁻¹ * t * (G_norm * E_dec)) := by ring
                _ ≤ C_cn * ρ ^ 3 * (s⁻¹ * t * (G_norm * E_dec)) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ2_le3 hCcn_pos.le) (by positivity)
                _ = C_cn * ρ ^ 3 * s⁻¹ * t * (G_norm * E_dec) := by ring
            have h2 : t * (C_cn * ρ ^ 3 * s⁻¹ * G_norm * E_dec) = C_cn * ρ ^ 3 * s⁻¹ * t * (G_norm * E_dec) := by ring
            have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2.le) hBd_pos.le
            linarith only [h3]
          calc ‖α'‖ * ‖lap (heatParamLift G α' s x) y‖ + ‖heatParamLiftDt G α' s x y‖
              ≤ (4 * G.C_lift + 2 * B_d) * C_cn * ρ ^ 3 * (s⁻¹ * t) * (G_norm * E_dec) := by linarith only [hlap_le, hdt_le]
            _ ≤ (4 * G.C_lift + 2 * B_d) * C_cn * ρ ^ 3 * (s⁻¹ * t) * (2 * W * G_fac) :=
                mul_le_mul_of_nonneg_left hGnorm_Edec (by positivity)
            _ = (8 * G.C_lift + 4 * B_d) * C_cn * ((Real.sqrt s)⁻¹ * ρ ^ 3 * L * G_fac * W) := by rw [hts_eq]; ring
            _ ≤ C_lift_pt * ((Real.sqrt s)⁻¹ * ρ ^ 3 * L * G_fac * W) := mul_le_mul_of_nonneg_right h84Ccn_le (by positivity)
            _ = C_lift_pt * (Real.sqrt s)⁻¹ * ρ ^ 3 * L * G_fac * W := by ring

end Weyl.Dyn
