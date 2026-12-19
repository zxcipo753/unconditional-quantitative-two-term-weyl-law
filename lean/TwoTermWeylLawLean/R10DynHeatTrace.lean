module

public import TwoTermWeylLawLean.R10DynHeatRes

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal BigOperators ComplexConjugate Classical

namespace Weyl.Dyn

open Dirichlet Boundary MeasureId GaussDiv

variable {d n : ℕ}

/-! ## Section 1: Generic `C^2` calculus helpers (exp-difference, inner product, chain rule) -/

/-- Exact `C^2` bounds for `ΔE(u) = Complex.exp (-q₁ u) - Complex.exp (-q₂ u)` at `u = 0`,
using `cexp_sub_cexp_eq_integral` ONLY at order `0` and pure algebra at orders `1, 2`! -/
theorem iteratedFDeriv_two_cexp_diff_bound {q₁ q₂ : V n → ℂ}
    (hq₁ : ContDiffAt ℝ ∞ q₁ 0) (hq₂ : ContDiffAt ℝ ∞ q₂ 0)
    {R Δ₀ Δ₁ Δ₂ Q₁ Q₂ : ℝ} (hΔ₀ : 0 ≤ Δ₀) (hΔ₁ : 0 ≤ Δ₁) (hΔ₂ : 0 ≤ Δ₂)
    (hQ₁ : 0 ≤ Q₁) (hQ₂ : 0 ≤ Q₂)
    (hre₁ : R ≤ (q₁ 0).re) (hre₂ : R ≤ (q₂ 0).re)
    (hδ0 : ‖q₂ 0 - q₁ 0‖ ≤ Δ₀)
    (hδ1 : ‖fderiv ℝ (fun u => q₂ u - q₁ u) 0‖ ≤ Δ₁)
    (hδ2 : ‖iteratedFDeriv ℝ 2 (fun u => q₂ u - q₁ u) 0‖ ≤ Δ₂)
    (hq1_1 : ‖fderiv ℝ q₁ 0‖ ≤ Q₁) (hq2_1 : ‖fderiv ℝ q₂ 0‖ ≤ Q₁)
    (hq2_2 : ‖iteratedFDeriv ℝ 2 q₂ 0‖ ≤ Q₂) :
    let ΔE : V n → ℂ := fun u => Complex.exp (-q₁ u) - Complex.exp (-q₂ u)
    ‖ΔE 0‖ ≤ Δ₀ * Real.exp (-R) ∧
    ‖fderiv ℝ ΔE 0‖ ≤ (Δ₁ + Δ₀ * Q₁) * Real.exp (-R) ∧
    ‖iteratedFDeriv ℝ 2 ΔE 0‖ ≤ (Δ₂ + Δ₀ * Q₂ + 2 * Δ₁ * Q₁ + Δ₀ * Q₁ ^ 2) * Real.exp (-R) := by
  intro ΔE
  let Δq : V n → ℂ := fun u => q₂ u - q₁ u
  have hΔq_cd : ContDiffAt ℝ ∞ Δq 0 := hq₂.sub hq₁
  have hE1_0 : ‖Complex.exp (-q₁ 0)‖ ≤ Real.exp (-R) := by
    rw [Complex.norm_exp, Complex.neg_re]; exact Real.exp_le_exp.mpr (by linarith)
  -- Order 0 via cexp_sub_cexp_eq_integral!
  have h0 : ‖ΔE 0‖ ≤ Δ₀ * Real.exp (-R) := by
    dsimp only [ΔE]
    rw [cexp_sub_cexp_eq_integral (q₁ 0) (q₂ 0), norm_mul]
    have hint_le : ‖∫ θ in (0 : ℝ)..1, Complex.exp (-((1 - (θ : ℂ)) * q₁ 0 + (θ : ℂ) * q₂ 0))‖ ≤ Real.exp (-R) := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := Real.exp (-R)) (f := fun θ : ℝ => Complex.exp (-((1 - (θ : ℂ)) * q₁ 0 + (θ : ℂ) * q₂ 0)))
        fun θ hθ => by
          rw [uIoc_of_le zero_le_one] at hθ
          rw [Complex.norm_exp, Complex.neg_re]
          refine Real.exp_le_exp.mpr ?_
          have hre_θ : ((1 - (θ : ℂ)) * q₁ 0 + (θ : ℂ) * q₂ 0).re =
              (1 - θ) * (q₁ 0).re + θ * (q₂ 0).re := by simp
          rw [hre_θ]
          nlinarith [hθ.1, hθ.2]
      simpa using h1
    exact mul_le_mul hδ0 hint_le (norm_nonneg _) hΔ₀
  -- Local formula for fderiv ℝ ΔE u near 0: E₁ u • fderiv ℝ Δq u - ΔE u • fderiv ℝ q₂ u
  have hfd_eq : (fun u : V n => fderiv ℝ ΔE u) =ᶠ[𝓝 (0 : V n)]
      fun u => Complex.exp (-q₁ u) • fderiv ℝ Δq u - ΔE u • fderiv ℝ q₂ u := by
    have ho1 := (hq₁.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).eventually (by simp)
    have ho2 := (hq₂.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).eventually (by simp)
    filter_upwards [ho1, ho2] with u hu1 hu2
    have hd1 : HasFDerivAt (fun z => Complex.exp (-q₁ z)) ((-Complex.exp (-q₁ u)) • fderiv ℝ q₁ u) u := by
      have h := ((hu1.differentiableAt (by norm_num)).hasFDerivAt.neg).cexp
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_fderiv ?_
      ext v; simp [smul_eq_mul]
    have hd2 : HasFDerivAt (fun z => Complex.exp (-q₂ z)) ((-Complex.exp (-q₂ u)) • fderiv ℝ q₂ u) u := by
      have h := ((hu2.differentiableAt (by norm_num)).hasFDerivAt.neg).cexp
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_fderiv ?_
      ext v; simp [smul_eq_mul]
    have hdΔ : HasFDerivAt Δq (fderiv ℝ q₂ u - fderiv ℝ q₁ u) u :=
      (hu2.differentiableAt (by norm_num)).hasFDerivAt.fun_sub (hu1.differentiableAt (by norm_num)).hasFDerivAt
    rw [(hd1.fun_sub hd2).fderiv, hdΔ.fderiv]
    ext v
    change (-Complex.exp (-q₁ u) * fderiv ℝ q₁ u v) - (-Complex.exp (-q₂ u) * fderiv ℝ q₂ u v) =
      Complex.exp (-q₁ u) * (fderiv ℝ q₂ u v - fderiv ℝ q₁ u v) -
        (Complex.exp (-q₁ u) - Complex.exp (-q₂ u)) * fderiv ℝ q₂ u v
    ring
  -- Order 1 directly from hfd_eq!
  have h1 : ‖fderiv ℝ ΔE 0‖ ≤ (Δ₁ + Δ₀ * Q₁) * Real.exp (-R) := by
    rw [hfd_eq.eq_of_nhds]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    have ht1 : ‖Complex.exp (-q₁ 0)‖ * ‖fderiv ℝ Δq 0‖ ≤ Δ₁ * Real.exp (-R) := by
      calc ‖Complex.exp (-q₁ 0)‖ * ‖fderiv ℝ Δq 0‖
          ≤ Real.exp (-R) * Δ₁ := mul_le_mul hE1_0 hδ1 (norm_nonneg _) (Real.exp_pos _).le
        _ = Δ₁ * Real.exp (-R) := mul_comm _ _
    have ht2 : ‖ΔE 0‖ * ‖fderiv ℝ q₂ 0‖ ≤ Δ₀ * Q₁ * Real.exp (-R) := by
      calc ‖ΔE 0‖ * ‖fderiv ℝ q₂ 0‖
          ≤ (Δ₀ * Real.exp (-R)) * Q₁ := mul_le_mul h0 hq2_1 (norm_nonneg _) (by positivity)
        _ = Δ₀ * Q₁ * Real.exp (-R) := by ring
    linarith
  refine ⟨h0, h1, ?_⟩
  -- Order 2 by differentiating u ↦ E₁ u • fderiv Δq u - ΔE u • fderiv q₂ u at 0!
  have h2_rew : ‖iteratedFDeriv ℝ 2 ΔE 0‖ = ‖fderiv ℝ (fderiv ℝ ΔE) 0‖ := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
  rw [h2_rew, hfd_eq.fderiv_eq]
  have hd_E1 : HasFDerivAt (fun u => Complex.exp (-q₁ u)) ((-Complex.exp (-q₁ 0)) • fderiv ℝ q₁ 0) 0 := by
    have h := ((hq₁.differentiableAt (by simp)).hasFDerivAt.neg).cexp
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_fderiv ?_
    ext v; simp [smul_eq_mul]
  have hd_dΔq : HasFDerivAt (fderiv ℝ Δq) (fderiv ℝ (fderiv ℝ Δq) 0) 0 :=
    ((hΔq_cd.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  have hd_ΔE : HasFDerivAt ΔE (fderiv ℝ ΔE 0) 0 :=
    (((hq₁.neg.cexp).sub (hq₂.neg.cexp)).differentiableAt (by simp)).hasFDerivAt
  have hd_dq2 : HasFDerivAt (fderiv ℝ q₂) (fderiv ℝ (fderiv ℝ q₂) 0) 0 :=
    ((hq₂.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  have htot := (hd_E1.smul hd_dΔq).fun_sub (hd_ΔE.smul hd_dq2)
  change ‖fderiv ℝ (fun i => ((fun u => Complex.exp (-q₁ u)) • fderiv ℝ Δq) i - (ΔE • fderiv ℝ q₂) i) 0‖ ≤ _
  rw [htot.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  change ‖(Complex.exp (-q₁ 0) • fderiv ℝ (fderiv ℝ Δq) 0 v +
      (-Complex.exp (-q₁ 0) * fderiv ℝ q₁ 0 v) • fderiv ℝ Δq 0) -
    (ΔE 0 • fderiv ℝ (fderiv ℝ q₂) 0 v + fderiv ℝ ΔE 0 v • fderiv ℝ q₂ 0)‖ ≤ _
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
  have hδ2' : ‖fderiv ℝ (fderiv ℝ Δq) 0‖ ≤ Δ₂ := by
    rwa [show ‖fderiv ℝ (fderiv ℝ Δq) 0‖ = ‖iteratedFDeriv ℝ 2 Δq 0‖ by
      rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]]
  have hq2_2' : ‖fderiv ℝ (fderiv ℝ q₂) 0‖ ≤ Q₂ := by
    rwa [show ‖fderiv ℝ (fderiv ℝ q₂) 0‖ = ‖iteratedFDeriv ℝ 2 q₂ 0‖ by
      rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]]
  have t1 : ‖Complex.exp (-q₁ 0) • fderiv ℝ (fderiv ℝ Δq) 0 v‖ ≤ Δ₂ * Real.exp (-R) * ‖v‖ := by
    rw [norm_smul]
    have hv := ((fderiv ℝ (fderiv ℝ Δq) 0).le_opNorm v).trans (mul_le_mul_of_nonneg_right hδ2' (norm_nonneg v))
    calc ‖Complex.exp (-q₁ 0)‖ * ‖fderiv ℝ (fderiv ℝ Δq) 0 v‖
        ≤ Real.exp (-R) * (Δ₂ * ‖v‖) := mul_le_mul hE1_0 hv (norm_nonneg _) (Real.exp_pos _).le
      _ = Δ₂ * Real.exp (-R) * ‖v‖ := by ring
  have t2 : ‖(-Complex.exp (-q₁ 0) * fderiv ℝ q₁ 0 v) • fderiv ℝ Δq 0‖ ≤ Δ₁ * Q₁ * Real.exp (-R) * ‖v‖ := by
    rw [norm_smul, norm_mul, norm_neg]
    have hv := ((fderiv ℝ q₁ 0).le_opNorm v).trans (mul_le_mul_of_nonneg_right hq1_1 (norm_nonneg v))
    calc ‖Complex.exp (-q₁ 0)‖ * ‖fderiv ℝ q₁ 0 v‖ * ‖fderiv ℝ Δq 0‖
        ≤ (Real.exp (-R) * (Q₁ * ‖v‖)) * Δ₁ :=
          mul_le_mul (mul_le_mul hE1_0 hv (norm_nonneg _) (Real.exp_pos _).le) hδ1 (norm_nonneg _) (by positivity)
      _ = Δ₁ * Q₁ * Real.exp (-R) * ‖v‖ := by ring
  have t3 : ‖ΔE 0 • fderiv ℝ (fderiv ℝ q₂) 0 v‖ ≤ Δ₀ * Q₂ * Real.exp (-R) * ‖v‖ := by
    rw [norm_smul]
    have hv := ((fderiv ℝ (fderiv ℝ q₂) 0).le_opNorm v).trans (mul_le_mul_of_nonneg_right hq2_2' (norm_nonneg v))
    calc ‖ΔE 0‖ * ‖fderiv ℝ (fderiv ℝ q₂) 0 v‖
        ≤ (Δ₀ * Real.exp (-R)) * (Q₂ * ‖v‖) := mul_le_mul h0 hv (norm_nonneg _) (by positivity)
      _ = Δ₀ * Q₂ * Real.exp (-R) * ‖v‖ := by ring
  have t4 : ‖fderiv ℝ ΔE 0 v • fderiv ℝ q₂ 0‖ ≤ (Δ₁ * Q₁ + Δ₀ * Q₁ ^ 2) * Real.exp (-R) * ‖v‖ := by
    rw [norm_smul]
    have hv := ((fderiv ℝ ΔE 0).le_opNorm v).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg v))
    calc ‖fderiv ℝ ΔE 0 v‖ * ‖fderiv ℝ q₂ 0‖
        ≤ ((Δ₁ + Δ₀ * Q₁) * Real.exp (-R) * ‖v‖) * Q₁ := mul_le_mul hv hq2_1 (norm_nonneg _) (by positivity)
      _ = (Δ₁ * Q₁ + Δ₀ * Q₁ ^ 2) * Real.exp (-R) * ‖v‖ := by ring
  linarith

/-- Generic `C^2` bounds for `u ↦ ⟪f u, g u⟫` (`V n → ℝ`) at `u = 0`. -/
theorem iteratedFDeriv_two_inner_bound {f g : V n → V d}
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0)
    {F₀ F₁ F₂ G₀ G₁ G₂ : ℝ} (hF₀ : 0 ≤ F₀) (hF₁ : 0 ≤ F₁) (_hF₂ : 0 ≤ F₂)
    (hG₀ : 0 ≤ G₀) (hG₁ : 0 ≤ G₁) (_hG₂ : 0 ≤ G₂)
    (hf0 : ‖f 0‖ ≤ F₀) (hf1 : ‖fderiv ℝ f 0‖ ≤ F₁) (hf2 : ‖iteratedFDeriv ℝ 2 f 0‖ ≤ F₂)
    (hg0 : ‖g 0‖ ≤ G₀) (hg1 : ‖fderiv ℝ g 0‖ ≤ G₁) (hg2 : ‖iteratedFDeriv ℝ 2 g 0‖ ≤ G₂) :
    |⟪f 0, g 0⟫| ≤ F₀ * G₀ ∧
    ‖fderiv ℝ (fun u => ⟪f u, g u⟫) 0‖ ≤ F₁ * G₀ + F₀ * G₁ ∧
    ‖iteratedFDeriv ℝ 2 (fun u => ⟪f u, g u⟫) 0‖ ≤ F₂ * G₀ + 2 * F₁ * G₁ + F₀ * G₂ := by
  have h0 : |⟪f 0, g 0⟫| ≤ F₀ * G₀ :=
    (abs_real_inner_le_norm (f 0) (g 0)).trans (mul_le_mul hf0 hg0 (norm_nonneg _) hF₀)
  have hfd_eq : (fun u : V n => fderiv ℝ (fun z => ⟪f z, g z⟫) u) =ᶠ[𝓝 (0 : V n)]
      fun u => (innerSL ℝ (f u)).comp (fderiv ℝ g u) + (innerSL ℝ (g u)).comp (fderiv ℝ f u) := by
    have h1 := (hf.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).eventually (by simp)
    have h2 := (hg.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).eventually (by simp)
    filter_upwards [h1, h2] with u hfu hgu
    have hd := (hfu.differentiableAt (by norm_num)).hasFDerivAt.inner ℝ (hgu.differentiableAt (by norm_num)).hasFDerivAt
    rw [hd.fderiv]
    ext v; simp [real_inner_comm]
  have h1 : ‖fderiv ℝ (fun u => ⟪f u, g u⟫) 0‖ ≤ F₁ * G₀ + F₀ * G₁ := by
    rw [hfd_eq.eq_of_nhds]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    change ‖⟪f 0, fderiv ℝ g 0 v⟫ + ⟪g 0, fderiv ℝ f 0 v⟫‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    have t1 : ‖⟪f 0, fderiv ℝ g 0 v⟫‖ ≤ F₀ * G₁ * ‖v‖ := by
      rw [Real.norm_eq_abs]
      have hv := ((fderiv ℝ g 0).le_opNorm v).trans (mul_le_mul_of_nonneg_right hg1 (norm_nonneg v))
      calc |⟪f 0, fderiv ℝ g 0 v⟫| ≤ ‖f 0‖ * ‖fderiv ℝ g 0 v‖ := abs_real_inner_le_norm _ _
        _ ≤ F₀ * (G₁ * ‖v‖) := mul_le_mul hf0 hv (norm_nonneg _) hF₀
        _ = F₀ * G₁ * ‖v‖ := by ring
    have t2 : ‖⟪g 0, fderiv ℝ f 0 v⟫‖ ≤ F₁ * G₀ * ‖v‖ := by
      rw [Real.norm_eq_abs]
      have hv := ((fderiv ℝ f 0).le_opNorm v).trans (mul_le_mul_of_nonneg_right hf1 (norm_nonneg v))
      calc |⟪g 0, fderiv ℝ f 0 v⟫| ≤ ‖g 0‖ * ‖fderiv ℝ f 0 v‖ := abs_real_inner_le_norm _ _
        _ ≤ G₀ * (F₁ * ‖v‖) := mul_le_mul hg0 hv (norm_nonneg _) hG₀
        _ = F₁ * G₀ * ‖v‖ := by ring
    linarith
  refine ⟨h0, h1, ?_⟩
  have h2_rew : ‖iteratedFDeriv ℝ 2 (fun u => ⟪f u, g u⟫) 0‖ = ‖fderiv ℝ (fderiv ℝ (fun u => ⟪f u, g u⟫)) 0‖ := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
  rw [h2_rew, hfd_eq.fderiv_eq]
  -- Bilinear map B(x, L) = (innerSL ℝ x).comp L : V d →L[ℝ] (V n →L[ℝ] V d) →L[ℝ] (V n →L[ℝ] ℝ)
  let B : V d →L[ℝ] (V n →L[ℝ] V d) →L[ℝ] (V n →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (V n) (V d) ℝ).comp (innerSL ℝ)
  have hB_eq : (fun u : V n => (innerSL ℝ (f u)).comp (fderiv ℝ g u) + (innerSL ℝ (g u)).comp (fderiv ℝ f u)) =
      fun u => B (f u) (fderiv ℝ g u) + B (g u) (fderiv ℝ f u) := rfl
  rw [hB_eq]
  have hd_f := (hf.differentiableAt (by simp)).hasFDerivAt
  have hd_g := (hg.differentiableAt (by simp)).hasFDerivAt
  have hd_df := ((hf.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  have hd_dg := ((hg.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  have htot := (B.hasFDerivAt_of_bilinear hd_f hd_dg).fun_add (B.hasFDerivAt_of_bilinear hd_g hd_df)
  rw [htot.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  change ‖(⟪f 0, fderiv ℝ (fderiv ℝ g) 0 v w⟫ + ⟪fderiv ℝ f 0 v, fderiv ℝ g 0 w⟫) +
      (⟪g 0, fderiv ℝ (fderiv ℝ f) 0 v w⟫ + ⟪fderiv ℝ g 0 v, fderiv ℝ f 0 w⟫)‖ ≤ _
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
  have hf2' : ‖fderiv ℝ (fderiv ℝ f) 0‖ ≤ F₂ := by
    rwa [show ‖fderiv ℝ (fderiv ℝ f) 0‖ = ‖iteratedFDeriv ℝ 2 f 0‖ by
      rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]]
  have hg2' : ‖fderiv ℝ (fderiv ℝ g) 0‖ ≤ G₂ := by
    rwa [show ‖fderiv ℝ (fderiv ℝ g) 0‖ = ‖iteratedFDeriv ℝ 2 g 0‖ by
      rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]]
  have t1 : ‖⟪f 0, fderiv ℝ (fderiv ℝ g) 0 v w⟫‖ ≤ F₀ * G₂ * ‖v‖ * ‖w‖ := by
    rw [Real.norm_eq_abs]
    have hvw : ‖fderiv ℝ (fderiv ℝ g) 0 v w‖ ≤ G₂ * ‖v‖ * ‖w‖ :=
      ((fderiv ℝ (fderiv ℝ g) 0 v).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right (((fderiv ℝ (fderiv ℝ g) 0).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right hg2' (norm_nonneg v))) (norm_nonneg w))
    calc |⟪f 0, fderiv ℝ (fderiv ℝ g) 0 v w⟫|
        ≤ ‖f 0‖ * ‖fderiv ℝ (fderiv ℝ g) 0 v w‖ := abs_real_inner_le_norm _ _
      _ ≤ F₀ * (G₂ * ‖v‖ * ‖w‖) := mul_le_mul hf0 hvw (norm_nonneg _) hF₀
      _ = F₀ * G₂ * ‖v‖ * ‖w‖ := by ring
  have t2 : ‖⟪fderiv ℝ f 0 v, fderiv ℝ g 0 w⟫‖ ≤ F₁ * G₁ * ‖v‖ * ‖w‖ := by
    rw [Real.norm_eq_abs]
    have hv := ((fderiv ℝ f 0).le_opNorm v).trans (mul_le_mul_of_nonneg_right hf1 (norm_nonneg v))
    have hw := ((fderiv ℝ g 0).le_opNorm w).trans (mul_le_mul_of_nonneg_right hg1 (norm_nonneg w))
    calc |⟪fderiv ℝ f 0 v, fderiv ℝ g 0 w⟫|
        ≤ ‖fderiv ℝ f 0 v‖ * ‖fderiv ℝ g 0 w‖ := abs_real_inner_le_norm _ _
      _ ≤ (F₁ * ‖v‖) * (G₁ * ‖w‖) := mul_le_mul hv hw (norm_nonneg _) (by positivity)
      _ = F₁ * G₁ * ‖v‖ * ‖w‖ := by ring
  have t3 : ‖⟪g 0, fderiv ℝ (fderiv ℝ f) 0 v w⟫‖ ≤ F₂ * G₀ * ‖v‖ * ‖w‖ := by
    rw [Real.norm_eq_abs]
    have hvw : ‖fderiv ℝ (fderiv ℝ f) 0 v w‖ ≤ F₂ * ‖v‖ * ‖w‖ :=
      ((fderiv ℝ (fderiv ℝ f) 0 v).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right (((fderiv ℝ (fderiv ℝ f) 0).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right hf2' (norm_nonneg v))) (norm_nonneg w))
    calc |⟪g 0, fderiv ℝ (fderiv ℝ f) 0 v w⟫|
        ≤ ‖g 0‖ * ‖fderiv ℝ (fderiv ℝ f) 0 v w‖ := abs_real_inner_le_norm _ _
      _ ≤ G₀ * (F₂ * ‖v‖ * ‖w‖) := mul_le_mul hg0 hvw (norm_nonneg _) hG₀
      _ = F₂ * G₀ * ‖v‖ * ‖w‖ := by ring
  have t4 : ‖⟪fderiv ℝ g 0 v, fderiv ℝ f 0 w⟫‖ ≤ F₁ * G₁ * ‖v‖ * ‖w‖ := by
    rw [Real.norm_eq_abs]
    have hv := ((fderiv ℝ g 0).le_opNorm v).trans (mul_le_mul_of_nonneg_right hg1 (norm_nonneg v))
    have hw := ((fderiv ℝ f 0).le_opNorm w).trans (mul_le_mul_of_nonneg_right hf1 (norm_nonneg w))
    calc |⟪fderiv ℝ g 0 v, fderiv ℝ f 0 w⟫|
        ≤ ‖fderiv ℝ g 0 v‖ * ‖fderiv ℝ f 0 w‖ := abs_real_inner_le_norm _ _
      _ ≤ (G₁ * ‖v‖) * (F₁ * ‖w‖) := mul_le_mul hv hw (norm_nonneg _) (by positivity)
      _ = F₁ * G₁ * ‖v‖ * ‖w‖ := by ring
  linarith

/-- Generic `C^2` chain rule bound for `u ↦ F (γ u)` at `u = 0`. -/
theorem iteratedFDeriv_two_comp_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : V d → E} {γ : V n → V d}
    (hF : ContDiffAt ℝ ∞ F (γ 0)) (hγ : ContDiffAt ℝ ∞ γ 0)
    {M₁ M₂ G₁ G₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hG₁ : 0 ≤ G₁) (_hG₂ : 0 ≤ G₂)
    (hF1 : ‖fderiv ℝ F (γ 0)‖ ≤ M₁) (hF2 : ‖iteratedFDeriv ℝ 2 F (γ 0)‖ ≤ M₂)
    (hγ1 : ‖fderiv ℝ γ 0‖ ≤ G₁) (hγ2 : ‖iteratedFDeriv ℝ 2 γ 0‖ ≤ G₂) :
    ‖fderiv ℝ (F ∘ γ) 0‖ ≤ M₁ * G₁ ∧
    ‖iteratedFDeriv ℝ 2 (F ∘ γ) 0‖ ≤ M₂ * G₁ ^ 2 + M₁ * G₂ := by
  have hfd_eq : (fun u : V n => fderiv ℝ (F ∘ γ) u) =ᶠ[𝓝 (0 : V n)]
      fun u => (fderiv ℝ F (γ u)).comp (fderiv ℝ γ u) := by
    have h1 := hγ.continuousAt.eventually ((hF.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).eventually (by simp))
    have h2 := (hγ.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).eventually (by simp)
    filter_upwards [h1, h2] with u hFu hγu
    exact ((hFu.differentiableAt (by norm_num)).hasFDerivAt.comp u (hγu.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have h1 : ‖fderiv ℝ (F ∘ γ) 0‖ ≤ M₁ * G₁ := by
    rw [hfd_eq.eq_of_nhds]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hF1 hγ1 (norm_nonneg _) hM₁)
  refine ⟨h1, ?_⟩
  have h2_rew : ‖iteratedFDeriv ℝ 2 (F ∘ γ) 0‖ = ‖fderiv ℝ (fderiv ℝ (F ∘ γ)) 0‖ := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
  rw [h2_rew, hfd_eq.fderiv_eq]
  let B := ContinuousLinearMap.compL ℝ (V n) (V d) E
  have hd_dF : HasFDerivAt (fun u => fderiv ℝ F (γ u))
      ((fderiv ℝ (fderiv ℝ F) (γ 0)).comp (fderiv ℝ γ 0)) 0 :=
    (((hF.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiableAt one_ne_zero).hasFDerivAt).comp 0
      (hγ.differentiableAt (by simp)).hasFDerivAt
  have hd_dγ : HasFDerivAt (fderiv ℝ γ) (fderiv ℝ (fderiv ℝ γ) 0) 0 :=
    ((hγ.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  have htot := B.hasFDerivAt_of_bilinear hd_dF hd_dγ
  change ‖fderiv ℝ (fun y => (B (fderiv ℝ F (γ y))) (fderiv ℝ γ y)) 0‖ ≤ _
  rw [htot.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  change ‖fderiv ℝ F (γ 0) (fderiv ℝ (fderiv ℝ γ) 0 v w) +
      fderiv ℝ (fderiv ℝ F) (γ 0) (fderiv ℝ γ 0 v) (fderiv ℝ γ 0 w)‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  have hF2' : ‖fderiv ℝ (fderiv ℝ F) (γ 0)‖ ≤ M₂ := by
    rwa [show ‖fderiv ℝ (fderiv ℝ F) (γ 0)‖ = ‖iteratedFDeriv ℝ 2 F (γ 0)‖ by
      rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]]
  have hγ2' : ‖fderiv ℝ (fderiv ℝ γ) 0‖ ≤ G₂ := by
    rwa [show ‖fderiv ℝ (fderiv ℝ γ) 0‖ = ‖iteratedFDeriv ℝ 2 γ 0‖ by
      rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]]
  have t1 : ‖fderiv ℝ F (γ 0) (fderiv ℝ (fderiv ℝ γ) 0 v w)‖ ≤ M₁ * G₂ * ‖v‖ * ‖w‖ := by
    have hvw : ‖fderiv ℝ (fderiv ℝ γ) 0 v w‖ ≤ G₂ * ‖v‖ * ‖w‖ :=
      ((fderiv ℝ (fderiv ℝ γ) 0 v).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right (((fderiv ℝ (fderiv ℝ γ) 0).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right hγ2' (norm_nonneg v))) (norm_nonneg w))
    calc ‖fderiv ℝ F (γ 0) (fderiv ℝ (fderiv ℝ γ) 0 v w)‖
        ≤ ‖fderiv ℝ F (γ 0)‖ * ‖fderiv ℝ (fderiv ℝ γ) 0 v w‖ := (fderiv ℝ F (γ 0)).le_opNorm _
      _ ≤ M₁ * (G₂ * ‖v‖ * ‖w‖) := mul_le_mul hF1 hvw (norm_nonneg _) hM₁
      _ = M₁ * G₂ * ‖v‖ * ‖w‖ := by ring
  have t2 : ‖fderiv ℝ (fderiv ℝ F) (γ 0) (fderiv ℝ γ 0 v) (fderiv ℝ γ 0 w)‖ ≤ M₂ * G₁ ^ 2 * ‖v‖ * ‖w‖ := by
    have hv := ((fderiv ℝ γ 0).le_opNorm v).trans (mul_le_mul_of_nonneg_right hγ1 (norm_nonneg v))
    have hw := ((fderiv ℝ γ 0).le_opNorm w).trans (mul_le_mul_of_nonneg_right hγ1 (norm_nonneg w))
    calc ‖fderiv ℝ (fderiv ℝ F) (γ 0) (fderiv ℝ γ 0 v) (fderiv ℝ γ 0 w)‖
        ≤ ‖fderiv ℝ (fderiv ℝ F) (γ 0) (fderiv ℝ γ 0 v)‖ * ‖fderiv ℝ γ 0 w‖ :=
          (fderiv ℝ (fderiv ℝ F) (γ 0) (fderiv ℝ γ 0 v)).le_opNorm _
      _ ≤ (‖fderiv ℝ (fderiv ℝ F) (γ 0)‖ * ‖fderiv ℝ γ 0 v‖) * ‖fderiv ℝ γ 0 w‖ :=
          mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ F) (γ 0)).le_opNorm _) (norm_nonneg _)
      _ ≤ (M₂ * (G₁ * ‖v‖)) * (G₁ * ‖w‖) :=
          mul_le_mul (mul_le_mul hF2' hv (norm_nonneg _) hM₂) hw (norm_nonneg _) (by positivity)
      _ = M₂ * G₁ ^ 2 * ‖v‖ * ‖w‖ := by ring
  linarith

/-- Fast linear post-composition `C^2` bound: for any `L : E₁ →L[ℝ] E₂` and smooth `h : V n → E₁`,
`‖fderiv (L ∘ h) 0‖ ≤ ‖L‖ * ‖fderiv h 0‖` and `‖iteratedFDeriv 2 (L ∘ h) 0‖ ≤ ‖L‖ * ‖iteratedFDeriv 2 h 0‖`. -/
theorem iteratedFDeriv_two_clm_comp_bound {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (L : E₁ →L[ℝ] E₂) {h : V n → E₁}
    (hh : ContDiffAt ℝ ∞ h 0) :
    ‖fderiv ℝ (L ∘ h) 0‖ ≤ ‖L‖ * ‖fderiv ℝ h 0‖ ∧
    ‖iteratedFDeriv ℝ 2 (L ∘ h) 0‖ ≤ ‖L‖ * ‖iteratedFDeriv ℝ 2 h 0‖ := by
  have hfd_eq : (fun u : V n => fderiv ℝ (L ∘ h) u) =ᶠ[𝓝 (0 : V n)]
      fun u => L.comp (fderiv ℝ h u) := by
    filter_upwards [(hh.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).eventually (by simp)] with u hu
    exact (L.hasFDerivAt.comp u (hu.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have h1 : ‖fderiv ℝ (L ∘ h) 0‖ ≤ ‖L‖ * ‖fderiv ℝ h 0‖ := by
    rw [hfd_eq.eq_of_nhds]; exact ContinuousLinearMap.opNorm_comp_le L _
  refine ⟨h1, ?_⟩
  have h2_rew : ‖iteratedFDeriv ℝ 2 (L ∘ h) 0‖ = ‖fderiv ℝ (fderiv ℝ (L ∘ h)) 0‖ := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
  rw [h2_rew, hfd_eq.fderiv_eq]
  let postL : (V n →L[ℝ] E₁) →L[ℝ] (V n →L[ℝ] E₂) := ContinuousLinearMap.compL ℝ (V n) E₁ E₂ L
  have hd_dh : HasFDerivAt (fderiv ℝ h) (fderiv ℝ (fderiv ℝ h) 0) 0 :=
    ((hh.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  have htot := postL.hasFDerivAt.comp 0 hd_dh
  change ‖fderiv ℝ (postL ∘ fderiv ℝ h) 0‖ ≤ _
  rw [htot.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  change ‖L (fderiv ℝ (fderiv ℝ h) 0 v w)‖ ≤ _
  have h2' : ‖fderiv ℝ (fderiv ℝ h) 0‖ = ‖iteratedFDeriv ℝ 2 h 0‖ := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
  calc ‖L (fderiv ℝ (fderiv ℝ h) 0 v w)‖
      ≤ ‖L‖ * ‖fderiv ℝ (fderiv ℝ h) 0 v w‖ := L.le_opNorm _
    _ ≤ ‖L‖ * (‖fderiv ℝ (fderiv ℝ h) 0 v‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_left ((fderiv ℝ (fderiv ℝ h) 0 v).le_opNorm w) (norm_nonneg L)
    _ ≤ ‖L‖ * ((‖fderiv ℝ (fderiv ℝ h) 0‖ * ‖v‖) * ‖w‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ h) 0).le_opNorm v) (norm_nonneg w)) (norm_nonneg L)
    _ = ‖L‖ * ‖iteratedFDeriv ℝ 2 h 0‖ * ‖v‖ * ‖w‖ := by rw [h2']; ring

/-! ## Section 2: Boundary chart parametrization `chartSurf` and geometric `C^2` bounds -/

/-- Boundary surface parametrization `γ(u) = y_b + ch.Q.symm (insertV (Fin.last n) u (ch.φ u))`. -/
def chartSurf {Ω : Set (V (n + 1))} {y_b : V (n + 1)} (ch : BoundaryChart Ω y_b) (u : V n) : V (n + 1) :=
  y_b + ch.Q.symm (insertV (Fin.last n) u (ch.φ u))

theorem chartSurf_zero {Ω : Set (V (n + 1))} {y_b : V (n + 1)} (ch : BoundaryChart Ω y_b) :
    chartSurf ch 0 = y_b := by
  unfold chartSurf
  have h0 : insertV (Fin.last n) (0 : V n) (ch.φ 0) = 0 := by
    rw [ch.hφ_zero]
    ext k
    rcases Fin.eq_self_or_eq_succAbove (Fin.last n) k with rfl | ⟨j, rfl⟩
    · simp [insertV_apply_self]
    · rw [insertV_apply_succAbove]; simp
  rw [h0, map_zero, add_zero]

/-- Exact linear-plus-normal decomposition of `chartSurf`:
`chartSurf ch u = y_b + L₀ u + ch.φ u • (-normal Ω y_b)` where `L₀ v = ch.Q.symm (insertV v 0)`
is a linear isometry orthogonal to `normal Ω y_b`! -/
theorem chartSurf_C2_props {Ω : Set (V (n + 1))} (hΩ : Domain Ω) {y_b : V (n + 1)} (hy_b : y_b ∈ frontier Ω)
    (ch : BoundaryChart Ω y_b) {B2 : ℝ} (hB2_nn : 0 ≤ B2) (hB2 : ‖iteratedFDeriv ℝ 2 ch.φ 0‖ ≤ B2) :
    ContDiff ℝ ∞ (chartSurf ch) ∧
    ‖fderiv ℝ (chartSurf ch) 0‖ ≤ 1 ∧
    (∀ v : V n, ⟪normal Ω y_b, fderiv ℝ (chartSurf ch) 0 v⟫ = 0) ∧
    ‖iteratedFDeriv ℝ 2 (chartSurf ch) 0‖ ≤ B2 := by
  -- Define the linear isometry L₀ : V n →L[ℝ] V (n + 1)
  let L₀_lin : V n →ₗ[ℝ] V (n + 1) :=
    { toFun := fun v => ch.Q.symm (insertV (Fin.last n) v 0)
      map_add' := fun u v => by
        rw [← map_add]; congr 1; ext k
        rcases Fin.eq_self_or_eq_succAbove (Fin.last n) k with rfl | ⟨j, rfl⟩
        · simp [insertV_apply_self]
        · rw [PiLp.add_apply, insertV_apply_succAbove, insertV_apply_succAbove, insertV_apply_succAbove]; rfl
      map_smul' := fun r v => by
        rw [← map_smul]; congr 1; ext k
        rcases Fin.eq_self_or_eq_succAbove (Fin.last n) k with rfl | ⟨j, rfl⟩
        · simp [insertV_apply_self]
        · rw [PiLp.smul_apply, insertV_apply_succAbove, insertV_apply_succAbove]; rfl }
  let L₀ : V n →L[ℝ] V (n + 1) := L₀_lin.mkContinuous 1 fun v => by
    change ‖ch.Q.symm (insertV (Fin.last n) v 0)‖ ≤ 1 * ‖v‖
    rw [one_mul, ch.Q.symm.norm_map]
    have hsq : ‖insertV (Fin.last n) v 0‖ ^ 2 = ‖v‖ ^ 2 := by rw [norm_sq_insertV]; ring
    exact le_of_sq_le_sq hsq.le (norm_nonneg v)
  have hQ_ax : ch.Q.symm (axis (Fin.last n)) = -normal Ω y_b := by
    rw [← ch.hQ_normal]; simp
  have hdecomp : chartSurf ch = fun u => y_b + L₀ u + ch.φ u • (-normal Ω y_b) := by
    ext u; unfold chartSurf
    have hins : insertV (Fin.last n) u (ch.φ u) = insertV (Fin.last n) u 0 + ch.φ u • axis (Fin.last n) := by
      ext k
      rcases Fin.eq_self_or_eq_succAbove (Fin.last n) k with rfl | ⟨j, rfl⟩
      · simp [insertV_apply_self, axis, EuclideanSpace.single]
      · rw [PiLp.add_apply, PiLp.smul_apply, insertV_apply_succAbove, insertV_apply_succAbove]
        simp [axis, EuclideanSpace.single]
    rw [hins, map_add, map_smul, hQ_ax, ← add_assoc]; rfl
  have hcd : ContDiff ℝ ∞ (chartSurf ch) := by
    rw [hdecomp]
    exact (contDiff_const.add L₀.contDiff).add (ch.hφ_smooth.smul contDiff_const)
  have hfd_all : ∀ u : V n, fderiv ℝ (chartSurf ch) u = L₀ + (fderiv ℝ ch.φ u).smulRight (-normal Ω y_b) := fun u => by
    rw [hdecomp]
    have h1 : HasFDerivAt (fun z : V n => y_b + L₀ z) L₀ u := L₀.hasFDerivAt.const_add y_b
    have h2 : HasFDerivAt (fun z : V n => ch.φ z • (-normal Ω y_b))
        ((fderiv ℝ ch.φ u).smulRight (-normal Ω y_b)) u :=
      (ch.hφ_smooth.differentiable (by simp) u).hasFDerivAt.smul_const (-normal Ω y_b)
    exact (h1.fun_add h2).fderiv
  have hfd0 : fderiv ℝ (chartSurf ch) 0 = L₀ := by
    rw [hfd_all 0, ch.hφ_deriv, ContinuousLinearMap.zero_smulRight, add_zero]
  have hnorm1 : ‖fderiv ℝ (chartSurf ch) 0‖ ≤ 1 := by
    rw [hfd0]; exact L₀_lin.mkContinuous_norm_le zero_le_one _
  have horth : ∀ v : V n, ⟪normal Ω y_b, fderiv ℝ (chartSurf ch) 0 v⟫ = 0 := fun v => by
    rw [hfd0]
    have h1 := ch.Q.inner_map_map (-normal Ω y_b) (L₀ v)
    rw [ch.hQ_normal, inner_neg_left] at h1
    have h2 : ch.Q (L₀ v) = insertV (Fin.last n) v 0 := ch.Q.apply_symm_apply _
    rw [h2] at h1
    have h3 : ⟪axis (Fin.last n), insertV (Fin.last n) v 0⟫ = 0 := by
      rw [axis, EuclideanSpace.inner_single_left]; simp [insertV_apply_self]
    linarith
  have hnorm2 : ‖iteratedFDeriv ℝ 2 (chartSurf ch) 0‖ ≤ B2 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one,
      funext hfd_all]
    let S_lin : (V n →L[ℝ] ℝ) →ₗ[ℝ] (V n →L[ℝ] V (n + 1)) :=
      { toFun := fun f => f.smulRight (-normal Ω y_b)
        map_add' := fun f g => by ext v; simp [add_smul]; ring
        map_smul' := fun r f => by ext v; simp [mul_smul] }
    let S : (V n →L[ℝ] ℝ) →L[ℝ] (V n →L[ℝ] V (n + 1)) :=
      S_lin.mkContinuous 1 fun f => by
        rw [one_mul]
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun v => ?_
        change ‖f v • (-normal Ω y_b)‖ ≤ ‖f‖ * ‖v‖
        rw [norm_smul, norm_neg, normal_norm hΩ hy_b, mul_one]
        exact f.le_opNorm v
    have hd_φ' : HasFDerivAt (fderiv ℝ ch.φ) (fderiv ℝ (fderiv ℝ ch.φ) 0) 0 :=
      ((ch.hφ_smooth.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiable one_ne_zero 0).hasFDerivAt
    have htot : HasFDerivAt (fun u => L₀ + S (fderiv ℝ ch.φ u)) (S.comp (fderiv ℝ (fderiv ℝ ch.φ) 0)) 0 :=
      (S.hasFDerivAt.comp 0 hd_φ').const_add L₀
    change ‖fderiv ℝ (fun u => L₀ + S (fderiv ℝ ch.φ u)) 0‖ ≤ B2
    rw [htot.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ hB2_nn fun v => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    change ‖(fderiv ℝ (fderiv ℝ ch.φ) 0 v w) • (-normal Ω y_b)‖ ≤ B2 * ‖v‖ * ‖w‖
    rw [norm_smul, norm_neg, normal_norm hΩ hy_b, mul_one]
    have hB2' : ‖fderiv ℝ (fderiv ℝ ch.φ) 0‖ ≤ B2 := by
      rwa [show ‖fderiv ℝ (fderiv ℝ ch.φ) 0‖ = ‖iteratedFDeriv ℝ 2 ch.φ 0‖ by
        rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]]
    exact ((fderiv ℝ (fderiv ℝ ch.φ) 0 v).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (((fderiv ℝ (fderiv ℝ ch.φ) 0).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right hB2' (norm_nonneg v))) (norm_nonneg w))
  exact ⟨hcd, hnorm1, horth, hnorm2⟩

/-- `C^2` bounds for `u ↦ ((‖chartSurf ch u - p‖ ^ 2 : ℝ) : ℂ)` at `u = 0`. -/
theorem chart_sq_dist_C2_bound {Ω : Set (V (n + 1))} (hΩ : Domain Ω) {y_b : V (n + 1)} (hy_b : y_b ∈ frontier Ω)
    (ch : BoundaryChart Ω y_b) {B2 : ℝ} (hB2_nn : 0 ≤ B2) (hB2 : ‖iteratedFDeriv ℝ 2 ch.φ 0‖ ≤ B2)
    (p : V (n + 1)) :
    let q : V n → ℂ := fun u => ((‖chartSurf ch u - p‖ ^ 2 : ℝ) : ℂ)
    ContDiffAt ℝ ∞ q 0 ∧
    ‖fderiv ℝ q 0‖ ≤ 2 * ‖y_b - p‖ ∧
    ‖iteratedFDeriv ℝ 2 q 0‖ ≤ 2 * (1 + B2 * ‖y_b - p‖) := by
  intro q
  obtain ⟨hγ_cd, hγ1, _, hγ2⟩ := chartSurf_C2_props hΩ hy_b ch hB2_nn hB2
  have hsub_cd : ContDiff ℝ ∞ (fun u => chartSurf ch u - p) := hγ_cd.sub contDiff_const
  have hsub1 : ‖fderiv ℝ (fun u => chartSurf ch u - p) 0‖ ≤ 1 := by
    have heq : fderiv ℝ (fun u => chartSurf ch u - p) 0 = fderiv ℝ (chartSurf ch) 0 :=
      ((hγ_cd.differentiable (by simp) 0).hasFDerivAt.sub_const p).fderiv
    rwa [heq]
  have hsub2 : ‖iteratedFDeriv ℝ 2 (fun u => chartSurf ch u - p) 0‖ ≤ B2 := by
    have heq : fderiv ℝ (fun u => chartSurf ch u - p) = fderiv ℝ (chartSurf ch) :=
      funext fun u => ((hγ_cd.differentiable (by simp) u).hasFDerivAt.sub_const p).fderiv
    rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, heq]
    rwa [show ‖fderiv ℝ (fderiv ℝ (chartSurf ch)) 0‖ = ‖iteratedFDeriv ℝ 2 (chartSurf ch) 0‖ by
      rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]]
  have hinner := iteratedFDeriv_two_inner_bound hsub_cd.contDiffAt hsub_cd.contDiffAt
    (norm_nonneg (y_b - p)) zero_le_one hB2_nn (norm_nonneg (y_b - p)) zero_le_one hB2_nn
    (by rw [chartSurf_zero]) hsub1 hsub2 (by rw [chartSurf_zero]) hsub1 hsub2
  have hq_eq : q = Complex.ofRealCLM ∘ fun u => ⟪chartSurf ch u - p, chartSurf ch u - p⟫ := by
    ext u; dsimp only [q]; simp
  have hreal_cd : ContDiff ℝ ∞ (fun u => ⟪chartSurf ch u - p, chartSurf ch u - p⟫) :=
    hsub_cd.inner ℝ hsub_cd
  have hq_cd : ContDiffAt ℝ ∞ q 0 := by
    rw [hq_eq]; exact (Complex.ofRealCLM.contDiff.comp hreal_cd).contDiffAt
  have hL_norm : ‖Complex.ofRealCLM‖ ≤ 1 :=
    Complex.ofRealCLM.opNorm_le_bound zero_le_one fun x => by simp
  have hcomp := iteratedFDeriv_two_clm_comp_bound Complex.ofRealCLM hreal_cd.contDiffAt
  refine ⟨hq_cd, ?_, ?_⟩
  · rw [hq_eq]
    calc ‖fderiv ℝ (⇑Complex.ofRealCLM ∘ fun u => ⟪chartSurf ch u - p, chartSurf ch u - p⟫) 0‖
        ≤ ‖Complex.ofRealCLM‖ * ‖fderiv ℝ (fun u => ⟪chartSurf ch u - p, chartSurf ch u - p⟫) 0‖ := hcomp.1
      _ ≤ 1 * (1 * ‖y_b - p‖ + ‖y_b - p‖ * 1) := mul_le_mul hL_norm hinner.2.1 (norm_nonneg _) zero_le_one
      _ = 2 * ‖y_b - p‖ := by ring
  · rw [hq_eq]
    calc ‖iteratedFDeriv ℝ 2 (⇑Complex.ofRealCLM ∘ fun u => ⟪chartSurf ch u - p, chartSurf ch u - p⟫) 0‖
        ≤ ‖Complex.ofRealCLM‖ * ‖iteratedFDeriv ℝ 2 (fun u => ⟪chartSurf ch u - p, chartSurf ch u - p⟫) 0‖ := hcomp.2
      _ ≤ 1 * (B2 * ‖y_b - p‖ + 2 * 1 * 1 + ‖y_b - p‖ * B2) := mul_le_mul hL_norm hinner.2.2 (norm_nonneg _) zero_le_one
      _ = 2 * (1 + B2 * ‖y_b - p‖) := by ring

/-- Sharp `C^2` bounds for `Δp(u) = ((‖chartSurf ch u - reflectPt Ω x‖² - ‖chartSurf ch u - x‖² : ℝ) : ℂ)`
at `u = 0` via `reflectPt_algebra`: `O(d₀³)`, `O(d₀²)`, `O(d₀)`! -/
theorem chart_diff_sq_C2_bound {Ω D : Set (V (n + 1))} (hΩ : Domain Ω) (G : HeatGeom Ω D)
    {x y_b : V (n + 1)} (hx : x ∈ Ω) (hsd_le : sd Ω x ≤ G.r₁ / 4) (hy_b : y_b ∈ frontier Ω)
    (hdist : ‖y_b - x‖ ≤ G.r₁ / 4)
    (ch : BoundaryChart Ω y_b) (hB2 : ‖iteratedFDeriv ℝ 2 ch.φ 0‖ ≤ G.B 2) :
    let Δp : V n → ℂ := fun u =>
      ((‖chartSurf ch u - reflectPt Ω x‖ ^ 2 - ‖chartSurf ch u - x‖ ^ 2 : ℝ) : ℂ)
    let d₀ : ℝ := Real.sqrt (‖y_b - retract Ω x‖ ^ 2 + (sd Ω x) ^ 2)
    ContDiffAt ℝ ∞ Δp 0 ∧
    ‖Δp 0‖ ≤ 4 * G.C_g * d₀ ^ 3 ∧
    ‖fderiv ℝ Δp 0‖ ≤ 4 * G.C_g * d₀ ^ 2 ∧
    ‖iteratedFDeriv ℝ 2 Δp 0‖ ≤ 4 * G.B 2 * d₀ := by
  intro Δp d₀
  have hsd_pos : 0 < sd Ω x := (sd_positive hΩ.2.2.1 (Collar.exterior_nonempty hΩ)).mpr hx
  have hsd_rc : |sd Ω x| ≤ G.r_c := by rw [abs_of_pos hsd_pos]; linarith [G.hr₁_rc]
  have hret_fr : retract Ω x ∈ frontier Ω := (G.hcol x hsd_rc).2.2
  have hnx : ‖normal Ω x‖ = 1 := (G.hcol x hsd_rc).2.1
  have hnorm_ret : normal Ω (retract Ω x) = normal Ω x := normal_retract_eq_of_collar hΩ G.hcol hsd_rc
  have hr_le : ‖y_b - retract Ω x‖ ≤ G.r_g := by
    have hsub : y_b - retract Ω x = (y_b - x) - sd Ω x • normal Ω x := by unfold retract; module
    rw [hsub]
    have h1 : ‖(y_b - x) - sd Ω x • normal Ω x‖ ≤ ‖y_b - x‖ + sd Ω x := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, hnx, mul_one, Real.norm_of_nonneg hsd_pos.le]
    linarith [G.hr₁_rg, G.hr₁]
  have hql := G.hquad_lip (retract Ω x) hret_fr y_b hy_b hr_le
  have hd₀_nn : 0 ≤ d₀ := Real.sqrt_nonneg _
  have hr_le_d0 : ‖y_b - retract Ω x‖ ≤ d₀ := by
    refine le_of_sq_le_sq ?_ hd₀_nn
    rw [Real.sq_sqrt (by positivity)]; linarith [sq_nonneg (sd Ω x)]
  have hsd_le_d0 : sd Ω x ≤ d₀ := by
    refine le_of_sq_le_sq ?_ hd₀_nn
    rw [Real.sq_sqrt (by positivity)]; linarith [sq_nonneg ‖y_b - retract Ω x‖]
  obtain ⟨hγ_cd, hγ1, hγ_orth, hγ2⟩ := chartSurf_C2_props hΩ hy_b ch (G.hB_nn 2) hB2
  have hΔp_eq : Δp = fun u => ((-4 * sd Ω x : ℝ) : ℂ) * ((⟪normal Ω x, chartSurf ch u - retract Ω x⟫ : ℝ) : ℂ) := by
    ext u; dsimp only [Δp]; rw [(reflectPt_algebra Ω x (chartSurf ch u)).1]; push_cast; ring
  have hlin_cd : ContDiff ℝ ∞ (fun u => ((⟪normal Ω x, chartSurf ch u - retract Ω x⟫ : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.inner ℝ (hγ_cd.sub contDiff_const))
  have hΔp_cd : ContDiffAt ℝ ∞ Δp 0 := by rw [hΔp_eq]; exact (contDiff_const.mul hlin_cd).contDiffAt
  -- Order 0
  have h0 : ‖Δp 0‖ ≤ 4 * G.C_g * d₀ ^ 3 := by
    rw [hΔp_eq]
    dsimp only
    rw [chartSurf_zero, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos hsd_pos, ← hnorm_ret]
    have hq0 : |⟪normal Ω (retract Ω x), y_b - retract Ω x⟫| ≤ G.C_g * d₀ ^ 2 :=
      hql.1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hr_le_d0 2) (by linarith [G.hC_g]))
    calc 4 * sd Ω x * |⟪normal Ω (retract Ω x), y_b - retract Ω x⟫|
        ≤ (4 * d₀) * (G.C_g * d₀ ^ 2) := mul_le_mul (by linarith) hq0 (abs_nonneg _) (by positivity)
      _ = 4 * G.C_g * d₀ ^ 3 := by ring
  -- Linear map M(v) = ((-4 sd Ω x) : ℂ) • ((⟪normal Ω x, v⟫ : ℝ) : ℂ)
  let M : V (n + 1) →L[ℝ] ℂ :=
    ((-4 * sd Ω x : ℝ) : ℂ) • (Complex.ofRealCLM.comp (innerSL ℝ (normal Ω x)))
  have hΔp_comp : Δp = fun u => M (chartSurf ch u - retract Ω x) := by
    ext u; rw [hΔp_eq]; rfl
  have hfd_all : ∀ u : V n, fderiv ℝ Δp u = M.comp (fderiv ℝ (chartSurf ch) u) := fun u => by
    rw [hΔp_comp]
    have hsub_d : HasFDerivAt (fun z => chartSurf ch z - retract Ω x) (fderiv ℝ (chartSurf ch) u) u :=
      (hγ_cd.differentiable (by simp) u).hasFDerivAt.sub_const (retract Ω x)
    exact (M.hasFDerivAt.comp u hsub_d).fderiv
  -- Order 1 via orthogonality ⟪normal Ω y_b, fderiv (chartSurf ch) 0 v⟫ = 0!
  have h1 : ‖fderiv ℝ Δp 0‖ ≤ 4 * G.C_g * d₀ ^ 2 := by
    rw [hfd_all 0]
    refine ContinuousLinearMap.opNorm_le_bound _ (by have := G.hC_g; positivity) fun v => ?_
    change ‖((-4 * sd Ω x : ℝ) : ℂ) * ((⟪normal Ω x, fderiv ℝ (chartSurf ch) 0 v⟫ : ℝ) : ℂ)‖ ≤ _
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hsd_pos]
    have hshift : ⟪normal Ω x, fderiv ℝ (chartSurf ch) 0 v⟫ =
        ⟪normal Ω (retract Ω x) - normal Ω y_b, fderiv ℝ (chartSurf ch) 0 v⟫ := by
      rw [hnorm_ret, inner_sub_left, hγ_orth v, sub_zero]
    rw [hshift]
    have hnd : ‖normal Ω (retract Ω x) - normal Ω y_b‖ ≤ G.C_g * d₀ := by
      rw [norm_sub_rev]
      exact hql.2.trans (mul_le_mul_of_nonneg_left hr_le_d0 (by linarith [G.hC_g]))
    have hfv : ‖fderiv ℝ (chartSurf ch) 0 v‖ ≤ ‖v‖ :=
      ((fderiv ℝ (chartSurf ch) 0).le_opNorm v).trans ((mul_le_mul_of_nonneg_right hγ1 (norm_nonneg v)).trans_eq (one_mul _))
    have hin : |⟪normal Ω (retract Ω x) - normal Ω y_b, fderiv ℝ (chartSurf ch) 0 v⟫| ≤ G.C_g * d₀ * ‖v‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul hnd hfv (norm_nonneg _) (by have := G.hC_g; positivity))
    calc 4 * sd Ω x * |⟪normal Ω (retract Ω x) - normal Ω y_b, fderiv ℝ (chartSurf ch) 0 v⟫|
        ≤ (4 * d₀) * (G.C_g * d₀ * ‖v‖) := mul_le_mul (by linarith) hin (abs_nonneg _) (by positivity)
      _ = 4 * G.C_g * d₀ ^ 2 * ‖v‖ := by ring
  -- Order 2
  have h2 : ‖iteratedFDeriv ℝ 2 Δp 0‖ ≤ 4 * G.B 2 * d₀ := by
    have h2_rew : ‖iteratedFDeriv ℝ 2 Δp 0‖ = ‖fderiv ℝ (fderiv ℝ Δp) 0‖ := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
    rw [h2_rew, funext hfd_all]
    let compM : (V n →L[ℝ] V (n + 1)) →L[ℝ] (V n →L[ℝ] ℂ) :=
      ContinuousLinearMap.compL ℝ (V n) (V (n + 1)) ℂ M
    have hd_γ' : HasFDerivAt (fderiv ℝ (chartSurf ch)) (fderiv ℝ (fderiv ℝ (chartSurf ch)) 0) 0 :=
      ((hγ_cd.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiable one_ne_zero 0).hasFDerivAt
    have htot := compM.hasFDerivAt.comp 0 hd_γ'
    change ‖fderiv ℝ (compM ∘ fderiv ℝ (chartSurf ch)) 0‖ ≤ _
    rw [htot.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by have := G.hB_nn 2; positivity) fun v => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by have := G.hB_nn 2; positivity) fun w => ?_
    change ‖((-4 * sd Ω x : ℝ) : ℂ) * ((⟪normal Ω x, fderiv ℝ (fderiv ℝ (chartSurf ch)) 0 v w⟫ : ℝ) : ℂ)‖ ≤ _
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hsd_pos]
    have hγ2' : ‖fderiv ℝ (fderiv ℝ (chartSurf ch)) 0‖ ≤ G.B 2 := by
      rwa [show ‖fderiv ℝ (fderiv ℝ (chartSurf ch)) 0‖ = ‖iteratedFDeriv ℝ 2 (chartSurf ch) 0‖ by
        rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]]
    have hvw : ‖fderiv ℝ (fderiv ℝ (chartSurf ch)) 0 v w‖ ≤ G.B 2 * ‖v‖ * ‖w‖ :=
      ((fderiv ℝ (fderiv ℝ (chartSurf ch)) 0 v).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right (((fderiv ℝ (fderiv ℝ (chartSurf ch)) 0).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right hγ2' (norm_nonneg v))) (norm_nonneg w))
    have hin : |⟪normal Ω x, fderiv ℝ (fderiv ℝ (chartSurf ch)) 0 v w⟫| ≤ G.B 2 * ‖v‖ * ‖w‖ := by
      calc |⟪normal Ω x, fderiv ℝ (fderiv ℝ (chartSurf ch)) 0 v w⟫|
          ≤ ‖normal Ω x‖ * ‖fderiv ℝ (fderiv ℝ (chartSurf ch)) 0 v w‖ := abs_real_inner_le_norm _ _
        _ = ‖fderiv ℝ (fderiv ℝ (chartSurf ch)) 0 v w‖ := by rw [hnx, one_mul]
        _ ≤ G.B 2 * ‖v‖ * ‖w‖ := hvw
    calc 4 * sd Ω x * |⟪normal Ω x, fderiv ℝ (fderiv ℝ (chartSurf ch)) 0 v w⟫|
        ≤ (4 * d₀) * (G.B 2 * ‖v‖ * ‖w‖) := mul_le_mul (by linarith) hin (abs_nonneg _) (by positivity)
      _ = 4 * G.B 2 * d₀ * ‖v‖ * ‖w‖ := by ring
  exact ⟨hΔp_cd, h0, h1, h2⟩

/-- `C^2` bounds for `u ↦ normal Ω (chartSurf ch u)` at `u = 0`. -/
theorem chart_normal_C2_bound {Ω D : Set (V (n + 1))} (hΩ : Domain Ω) (G : HeatGeom Ω D)
    {y_b : V (n + 1)} (hy_b : y_b ∈ frontier Ω) (ch : BoundaryChart Ω y_b)
    (hB2 : ‖iteratedFDeriv ℝ 2 ch.φ 0‖ ≤ G.B 2) :
    ContDiffAt ℝ ∞ (normal Ω ∘ chartSurf ch) 0 ∧
    ‖(normal Ω ∘ chartSurf ch) 0‖ = 1 ∧
    ‖fderiv ℝ (normal Ω ∘ chartSurf ch) 0‖ ≤ G.C_norm ∧
    ‖iteratedFDeriv ℝ 2 (normal Ω ∘ chartSurf ch) 0‖ ≤ G.C_norm * (1 + G.B 2) := by
  obtain ⟨hγ_cd, hγ1, _, hγ2⟩ := chartSurf_C2_props hΩ hy_b ch (G.hB_nn 2) hB2
  have hsd0 : |sd Ω y_b| ≤ G.r_c / 2 := by rw [sd_boundary hy_b, abs_zero]; have := G.hr_c; positivity
  have hnorm_cd : ContDiffAt ℝ ∞ (normal Ω) (chartSurf ch 0) := by
    rw [chartSurf_zero]
    have heq : normal Ω = fun w => -gradient (sd Ω) w := by ext w; simp [normal]
    rw [heq]
    exact ((InnerProductSpace.toDual ℝ (V (n + 1))).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp y_b
      ((G.hcol y_b (hsd0.trans (by linarith [G.hr_c]))).1.fderiv_right (by simp))).neg
  have hnc2 := G.hnorm_C2 y_b hsd0
  have hcomp := iteratedFDeriv_two_comp_bound hnorm_cd hγ_cd.contDiffAt
    (M₁ := G.C_norm) (M₂ := G.C_norm) (G₁ := 1) (G₂ := G.B 2)
    (by linarith [G.hC_norm]) (by linarith [G.hC_norm]) zero_le_one (G.hB_nn 2)
    (by rw [chartSurf_zero]; exact hnc2.1) (by rw [chartSurf_zero]; exact hnc2.2) hγ1 hγ2
  refine ⟨hnorm_cd.comp 0 hγ_cd.contDiffAt, by simp [chartSurf_zero, normal_norm hΩ hy_b], ?_, ?_⟩
  · linarith [hcomp.1]
  · linarith [hcomp.2]

/-- Sharp `C^2` bounds for `A_sum(u) = ((2 * ⟪chartSurf ch u - retract Ω x, normal Ω (chartSurf ch u)⟫ : ℝ) : ℂ)`
and `A_p(u) = ((⟪chartSurf ch u - p, normal Ω (chartSurf ch u)⟫ : ℝ) : ℂ)` at `u = 0`! -/
theorem chart_inner_sum_C2_bound {Ω D : Set (V (n + 1))} (hΩ : Domain Ω) (G : HeatGeom Ω D)
    {x y_b : V (n + 1)} (hx : x ∈ Ω) (hsd_le : sd Ω x ≤ G.r₁ / 4) (hy_b : y_b ∈ frontier Ω)
    (hdist : ‖y_b - x‖ ≤ G.r₁ / 4) (ch : BoundaryChart Ω y_b)
    (hB2 : ‖iteratedFDeriv ℝ 2 ch.φ 0‖ ≤ G.B 2) :
    let Asum : V n → ℂ := fun u =>
      ((2 * ⟪chartSurf ch u - retract Ω x, normal Ω (chartSurf ch u)⟫ : ℝ) : ℂ)
    let d₀ : ℝ := Real.sqrt (‖y_b - retract Ω x‖ ^ 2 + (sd Ω x) ^ 2)
    ContDiffAt ℝ ∞ Asum 0 ∧
    ‖Asum 0‖ ≤ 2 * G.C_g * d₀ ^ 2 ∧
    ‖fderiv ℝ Asum 0‖ ≤ 2 * G.C_norm * d₀ ∧
    ‖iteratedFDeriv ℝ 2 Asum 0‖ ≤ 2 * (G.B 2 + 2 * G.C_norm + G.r₁ * G.C_norm * (1 + G.B 2)) := by
  intro Asum d₀
  have hsd_pos : 0 < sd Ω x := (sd_positive hΩ.2.2.1 (Collar.exterior_nonempty hΩ)).mpr hx
  have hsd_rc : |sd Ω x| ≤ G.r_c := by rw [abs_of_pos hsd_pos]; linarith [G.hr₁_rc]
  have hret_fr : retract Ω x ∈ frontier Ω := (G.hcol x hsd_rc).2.2
  have hnx : ‖normal Ω x‖ = 1 := (G.hcol x hsd_rc).2.1
  have hr_le_r1 : ‖y_b - retract Ω x‖ ≤ G.r₁ := by
    have hsub : y_b - retract Ω x = (y_b - x) - sd Ω x • normal Ω x := by unfold retract; module
    rw [hsub]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, hnx, mul_one, Real.norm_of_nonneg hsd_pos.le]; linarith
  have hr_le_rg : ‖retract Ω x - y_b‖ ≤ G.r_g := by rw [norm_sub_rev]; linarith [G.hr₁_rg, G.hr₁]
  have hql := G.hquad_lip y_b hy_b (retract Ω x) hret_fr hr_le_rg
  have hd₀_nn : 0 ≤ d₀ := Real.sqrt_nonneg _
  have hr_le_d0 : ‖y_b - retract Ω x‖ ≤ d₀ := by
    refine le_of_sq_le_sq ?_ hd₀_nn
    rw [Real.sq_sqrt (by positivity)]; linarith [sq_nonneg (sd Ω x)]
  obtain ⟨hγ_cd, hγ1, hγ_orth, hγ2⟩ := chartSurf_C2_props hΩ hy_b ch (G.hB_nn 2) hB2
  obtain ⟨hν_cd, hν0, hν1, hν2⟩ := chart_normal_C2_bound hΩ G hy_b ch hB2
  let f : V n → V (n + 1) := fun u => chartSurf ch u - retract Ω x
  let g : V n → V (n + 1) := normal Ω ∘ chartSurf ch
  have hf_cd : ContDiff ℝ ∞ f := hγ_cd.sub contDiff_const
  have hf1 : ‖fderiv ℝ f 0‖ ≤ 1 := by
    have heq : fderiv ℝ f 0 = fderiv ℝ (chartSurf ch) 0 :=
      ((hγ_cd.differentiable (by simp) 0).hasFDerivAt.sub_const (retract Ω x)).fderiv
    rwa [heq]
  have hf2 : ‖iteratedFDeriv ℝ 2 f 0‖ ≤ G.B 2 := by
    have heq : fderiv ℝ f = fderiv ℝ (chartSurf ch) :=
      funext fun u => ((hγ_cd.differentiable (by simp) u).hasFDerivAt.sub_const (retract Ω x)).fderiv
    rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, heq]
    rwa [show ‖fderiv ℝ (fderiv ℝ (chartSurf ch)) 0‖ = ‖iteratedFDeriv ℝ 2 (chartSurf ch) 0‖ by
      rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]]
  have hinner := iteratedFDeriv_two_inner_bound hf_cd.contDiffAt hν_cd
    G.hr₁.le zero_le_one (G.hB_nn 2) zero_le_one (by linarith [G.hC_norm]) (by have := G.hB_nn 2; have := G.hC_norm; positivity)
    (by dsimp only [f]; rw [chartSurf_zero]; exact hr_le_r1) hf1 hf2 (le_of_eq hν0) hν1 hν2
  have hA_eq : Asum = ((2 : ℂ) • Complex.ofRealCLM) ∘ fun u => ⟪f u, g u⟫ := by
    ext u; dsimp only [Asum, f, g]; simp
  have hreal_cd : ContDiffAt ℝ ∞ (fun u => ⟪f u, g u⟫) 0 := hf_cd.contDiffAt.inner ℝ hν_cd
  have hA_cd : ContDiffAt ℝ ∞ Asum 0 := by
    rw [hA_eq]; exact ((2 : ℂ) • Complex.ofRealCLM).contDiff.contDiffAt.comp 0 hreal_cd
  -- Order 0
  have h0 : ‖Asum 0‖ ≤ 2 * G.C_g * d₀ ^ 2 := by
    dsimp only [Asum]
    rw [chartSurf_zero, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two,
      real_inner_comm, show ⟪normal Ω y_b, y_b - retract Ω x⟫ = -⟪normal Ω y_b, retract Ω x - y_b⟫ by
        rw [← inner_neg_right, neg_sub], abs_neg]
    have hq := hql.1
    rw [norm_sub_rev] at hq
    calc 2 * |⟪normal Ω y_b, retract Ω x - y_b⟫|
        ≤ 2 * (G.C_g * ‖y_b - retract Ω x‖ ^ 2) := mul_le_mul_of_nonneg_left hq zero_le_two
      _ ≤ 2 * (G.C_g * d₀ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hr_le_d0 2) (by linarith [G.hC_g])) zero_le_two
      _ = 2 * G.C_g * d₀ ^ 2 := by ring
  -- Sharp Order 1 via ⟪fderiv (chartSurf ch) 0 v, normal Ω y_b⟫ = 0!
  have h1 : ‖fderiv ℝ Asum 0‖ ≤ 2 * G.C_norm * d₀ := by
    have hd_fg := (hf_cd.differentiable (by simp) 0).hasFDerivAt.inner ℝ (hν_cd.differentiableAt (by simp)).hasFDerivAt
    have htot := ((2 : ℂ) • Complex.ofRealCLM).hasFDerivAt.comp 0 hd_fg
    rw [hA_eq, htot.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by have := G.hC_norm; positivity) fun v => ?_
    change ‖((2 : ℂ) * (((⟪f 0, fderiv ℝ g 0 v⟫ + ⟪fderiv ℝ f 0 v, g 0⟫ : ℝ) : ℂ)))‖ ≤ _
    have horth_f : ⟪fderiv ℝ f 0 v, g 0⟫ = 0 := by
      have hfeq : fderiv ℝ f 0 = fderiv ℝ (chartSurf ch) 0 :=
        ((hγ_cd.differentiable (by simp) 0).hasFDerivAt.sub_const (retract Ω x)).fderiv
      rw [hfeq, real_inner_comm]
      dsimp only [g, Function.comp_apply]; rw [chartSurf_zero]; exact hγ_orth v
    rw [horth_f, add_zero, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
    have hgv : ‖fderiv ℝ g 0 v‖ ≤ G.C_norm * ‖v‖ :=
      ((fderiv ℝ g 0).le_opNorm v).trans (mul_le_mul_of_nonneg_right hν1 (norm_nonneg v))
    have hf0_le : ‖f 0‖ ≤ d₀ := by dsimp only [f]; rw [chartSurf_zero]; exact hr_le_d0
    calc 2 * |⟪f 0, fderiv ℝ g 0 v⟫|
        ≤ 2 * (‖f 0‖ * ‖fderiv ℝ g 0 v‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) zero_le_two
      _ ≤ 2 * (d₀ * (G.C_norm * ‖v‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hf0_le hgv (norm_nonneg _) hd₀_nn) zero_le_two
      _ = 2 * G.C_norm * d₀ * ‖v‖ := by ring
  -- Order 2 from hinner.2.2 + fast linear post-composition!
  have h2 : ‖iteratedFDeriv ℝ 2 Asum 0‖ ≤ 2 * (G.B 2 + 2 * G.C_norm + G.r₁ * G.C_norm * (1 + G.B 2)) := by
    let L2 : ℝ →L[ℝ] ℂ := (2 : ℂ) • Complex.ofRealCLM
    have hL2_norm : ‖L2‖ ≤ 2 := L2.opNorm_le_bound zero_le_two fun r => by
      change ‖(2 : ℂ) * (r : ℂ)‖ ≤ 2 * ‖r‖
      rw [norm_mul, Complex.norm_ofNat, Complex.norm_real]
    have hcomp := iteratedFDeriv_two_clm_comp_bound L2 hreal_cd
    rw [hA_eq]
    calc ‖iteratedFDeriv ℝ 2 (L2 ∘ fun u => ⟪f u, g u⟫) 0‖
        ≤ ‖L2‖ * ‖iteratedFDeriv ℝ 2 (fun u => ⟪f u, g u⟫) 0‖ := hcomp.2
      _ ≤ 2 * (G.B 2 * 1 + 2 * 1 * G.C_norm + G.r₁ * (G.C_norm * (1 + G.B 2))) :=
          mul_le_mul hL2_norm hinner.2.2 (norm_nonneg _) zero_le_two
      _ = 2 * (G.B 2 + 2 * G.C_norm + G.r₁ * G.C_norm * (1 + G.B 2)) := by ring
  exact ⟨hA_cd, h0, h1, h2⟩

/-- General `C^2` bounds for `A_p(u) = ((⟪chartSurf ch u - p, normal Ω (chartSurf ch u)⟫ : ℝ) : ℂ)` at `u = 0`. -/
theorem chart_inner_pt_C2_bound {Ω D : Set (V (n + 1))} (hΩ : Domain Ω) (G : HeatGeom Ω D)
    {y_b : V (n + 1)} (hy_b : y_b ∈ frontier Ω) (ch : BoundaryChart Ω y_b)
    (hB2 : ‖iteratedFDeriv ℝ 2 ch.φ 0‖ ≤ G.B 2) (p : V (n + 1)) {R : ℝ} (hR : 0 ≤ R) (hpR : ‖y_b - p‖ ≤ R) :
    let Ap : V n → ℂ := fun u => ((⟪chartSurf ch u - p, normal Ω (chartSurf ch u)⟫ : ℝ) : ℂ)
    ContDiffAt ℝ ∞ Ap 0 ∧
    ‖Ap 0‖ ≤ R ∧
    ‖fderiv ℝ Ap 0‖ ≤ 1 + R * G.C_norm ∧
    ‖iteratedFDeriv ℝ 2 Ap 0‖ ≤ G.B 2 + 2 * G.C_norm + R * G.C_norm * (1 + G.B 2) := by
  intro Ap
  obtain ⟨hγ_cd, hγ1, _, hγ2⟩ := chartSurf_C2_props hΩ hy_b ch (G.hB_nn 2) hB2
  obtain ⟨hν_cd, hν0, hν1, hν2⟩ := chart_normal_C2_bound hΩ G hy_b ch hB2
  let f : V n → V (n + 1) := fun u => chartSurf ch u - p
  let g : V n → V (n + 1) := normal Ω ∘ chartSurf ch
  have hf_cd : ContDiff ℝ ∞ f := hγ_cd.sub contDiff_const
  have hf1 : ‖fderiv ℝ f 0‖ ≤ 1 := by
    have heq : fderiv ℝ f 0 = fderiv ℝ (chartSurf ch) 0 :=
      ((hγ_cd.differentiable (by simp) 0).hasFDerivAt.sub_const p).fderiv
    rwa [heq]
  have hf2 : ‖iteratedFDeriv ℝ 2 f 0‖ ≤ G.B 2 := by
    have heq : fderiv ℝ f = fderiv ℝ (chartSurf ch) :=
      funext fun u => ((hγ_cd.differentiable (by simp) u).hasFDerivAt.sub_const p).fderiv
    rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, heq]
    rwa [show ‖fderiv ℝ (fderiv ℝ (chartSurf ch)) 0‖ = ‖iteratedFDeriv ℝ 2 (chartSurf ch) 0‖ by
      rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]]
  have hinner := iteratedFDeriv_two_inner_bound hf_cd.contDiffAt hν_cd
    hR zero_le_one (G.hB_nn 2) zero_le_one (by linarith [G.hC_norm]) (by have := G.hB_nn 2; have := G.hC_norm; positivity)
    (by dsimp only [f]; rw [chartSurf_zero]; exact hpR) hf1 hf2 (le_of_eq hν0) hν1 hν2
  have hA_eq : Ap = Complex.ofRealCLM ∘ fun u => ⟪f u, g u⟫ := rfl
  have hreal_cd : ContDiffAt ℝ ∞ (fun u => ⟪f u, g u⟫) 0 := hf_cd.contDiffAt.inner ℝ hν_cd
  have hL_norm : ‖Complex.ofRealCLM‖ ≤ 1 :=
    Complex.ofRealCLM.opNorm_le_bound zero_le_one fun x => by simp
  have hcomp := iteratedFDeriv_two_clm_comp_bound Complex.ofRealCLM hreal_cd
  rw [hA_eq]
  refine ⟨Complex.ofRealCLM.contDiff.contDiffAt.comp 0 hreal_cd, ?_, ?_, ?_⟩
  · change ‖((⟪f 0, g 0⟫ : ℝ) : ℂ)‖ ≤ R
    rw [Complex.norm_real, Real.norm_eq_abs]; linarith [hinner.1]
  · calc ‖fderiv ℝ (⇑Complex.ofRealCLM ∘ fun u => ⟪f u, g u⟫) 0‖
        ≤ ‖Complex.ofRealCLM‖ * ‖fderiv ℝ (fun u => ⟪f u, g u⟫) 0‖ := hcomp.1
      _ ≤ 1 * (1 * 1 + R * G.C_norm) := mul_le_mul hL_norm hinner.2.1 (norm_nonneg _) zero_le_one
      _ = 1 + R * G.C_norm := by ring
  · calc ‖iteratedFDeriv ℝ 2 (⇑Complex.ofRealCLM ∘ fun u => ⟪f u, g u⟫) 0‖
        ≤ ‖Complex.ofRealCLM‖ * ‖iteratedFDeriv ℝ 2 (fun u => ⟪f u, g u⟫) 0‖ := hcomp.2
      _ ≤ 1 * (G.B 2 * 1 + 2 * 1 * G.C_norm + R * (G.C_norm * (1 + G.B 2))) :=
          mul_le_mul hL_norm hinner.2.2 (norm_nonneg _) zero_le_one
      _ = G.B 2 + 2 * G.C_norm + R * G.C_norm * (1 + G.B 2) := by ring

end Weyl.Dyn
