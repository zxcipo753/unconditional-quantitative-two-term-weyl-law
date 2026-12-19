module

public import TwoTermWeylLawLean.R10DynWaveConv

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric BigOperators
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate RealInnerProductSpace SchwartzMap FourierTransform

namespace Weyl.ShortTime

open Weyl.Dyn

/-!
# Short-Time Complex Gamma-Laplace & Approximate-Identity Evaluation

This module provides the exact 1D analytic bridges wiring the unconditionally proved
complex heat-trace expansion (`Weyl.Dyn.exists_complex_heat_trace_expansion`) into
the short-time smoothed spectral density:

1. `four_pi_rpow_div_gamma` and `boundary_four_pi_rpow_div_gamma`: exact identification
   of the bulk and boundary prefactors with `(d/2) a d` and `((d-1)/2) b d`.
2. `integral_cexp_rpow_eq_Gamma`: for every integer `m ≥ 1` and `z : ℂ` with `0 < z.re`,
   `∫_{u > 0} exp(-z u) u^{m/2 - 1} du = Γ(m/2) z^{-m/2}`.
3. `hsKer_moment_eq`: vanishing moments `∫ v^k hsKer(v) dv = δ_{k,0}` for `hsCutoff`.
4. `shortTime_model_integral_approx`: Fubini evaluation of the short-time model Fourier
   integral `(2π)⁻¹ ∫ exp(i t E / h) hsCutoff(t / h^{1-ε}) dampedWin(s₀, h, t) (4π(h² + i t h))^{-m/2} dt`
   up to `O(h^{5/2 - m})` uniformly on `E ∈ [1/4, 2]`.
-/

/-! ## Section 0: Small Calculus Helpers -/

private lemma contDiff_deriv_infty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) := by
  have hd : deriv f = fun x => fderiv ℝ f x 1 := funext fun _ => rfl
  rw [hd]
  exact (hf.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const

private lemma contDiff_iteratedDeriv_infty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (m : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv m f) := by
  induction m with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ r ihr => rw [iteratedDeriv_succ]; exact contDiff_deriv_infty ihr

private lemma contDiffAt_iteratedDeriv_infty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {x : ℝ} (hf : ContDiffAt ℝ ∞ f x) (m : ℕ) :
    ContDiffAt ℝ ∞ (iteratedDeriv m f) x := by
  induction m with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ r ihr =>
    have hd : iteratedDeriv (r + 1) f = fun y => fderiv ℝ (iteratedDeriv r f) y 1 := by
      ext y; rw [iteratedDeriv_succ]; rfl
    rw [hd]
    exact (ihr.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).clm_apply contDiffAt_const

private lemma hasCompactSupport_iteratedDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hcs : HasCompactSupport f) (m : ℕ) :
    HasCompactSupport (iteratedDeriv m f) := by
  induction m with
  | zero => simpa [iteratedDeriv_zero] using hcs
  | succ r ihr => rw [iteratedDeriv_succ]; exact ihr.deriv

private lemma integrable_finset_sum' {α E ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {s : Finset ι} {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs_int : Integrable (fun x => ∑ i ∈ s, f i x) μ :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [heq]; exact ha_int.add hs_int

private lemma integral_finset_sum' {α E ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Finset ι} {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs_int : Integrable (fun x => ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum' fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [heq, integral_add ha_int hs_int, Finset.sum_insert ha,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma iteratedDeriv_comp_affine {U : Set ℝ} (hU : IsOpen U) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g U) (E δ : ℝ) :
    ∀ (k : ℕ) (t : ℝ), E + t * δ ∈ U →
      iteratedDeriv k (fun u : ℝ => g (E + u * δ)) t = δ ^ k * iteratedDeriv k g (E + t * δ) := by
  intro k
  induction k with
  | zero => intro t _; simp [iteratedDeriv_zero]
  | succ k ih =>
    intro t htU
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hcont : Continuous (fun u : ℝ => E + u * δ) :=
      continuous_const.add (continuous_id.mul continuous_const)
    have hev : (fun u : ℝ => iteratedDeriv k (fun q => g (E + q * δ)) u) =ᶠ[𝓝 t]
        (fun u : ℝ => δ ^ k * iteratedDeriv k g (E + u * δ)) := by
      filter_upwards [hcont.continuousAt.preimage_mem_nhds (hU.mem_nhds htU)] with u hu
      exact ih u hu
    rw [hev.deriv_eq]
    have hgat : ContDiffAt ℝ ∞ g (E + t * δ) := (hg _ htU).contDiffAt (hU.mem_nhds htU)
    have hdk_diff : DifferentiableAt ℝ (iteratedDeriv k g) (E + t * δ) :=
      (contDiffAt_iteratedDeriv_infty hgat k).differentiableAt (by simp)
    have hlin : HasDerivAt (fun u : ℝ => E + u * δ) δ t := by
      simpa using ((hasDerivAt_id t).mul_const δ).const_add E
    have hcomp : HasDerivAt (fun u : ℝ => δ ^ k * iteratedDeriv k g (E + u * δ))
        (δ ^ k * (deriv (iteratedDeriv k g) (E + t * δ) * δ)) t :=
      (hdk_diff.hasDerivAt.comp t hlin).const_mul (δ ^ k)
    rw [hcomp.deriv, pow_succ]; ring

private lemma iteratedDerivWithin_eq_iteratedDeriv_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ∀ x ∈ Icc a b, ContDiffAt ℝ ∞ f x) :
    ∀ (k : ℕ), ∀ x ∈ Icc a b, iteratedDerivWithin k f (Icc a b) x = iteratedDeriv k f x := by
  have huniq : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  intro k
  induction k with
  | zero => intro x _; simp [iteratedDerivWithin_zero, iteratedDeriv_zero]
  | succ k ih =>
    intro x hx
    rw [iteratedDerivWithin_succ, iteratedDeriv_succ, derivWithin_congr ih (ih x hx)]
    have hdiff : DifferentiableAt ℝ (iteratedDeriv k f) x :=
      (contDiffAt_iteratedDeriv_infty (hf x hx) k).differentiableAt (by simp)
    exact hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (huniq x hx)

/-! ## Section 1: Exact Bulk and Boundary Constant Identities -/

theorem four_pi_rpow_div_gamma {d : ℕ} (hd : 1 ≤ d) :
    (4 * Real.pi) ^ (-(d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) = ((d : ℝ) / 2) * a d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) / 2 := by
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    positivity
  have hG_pos : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos hd_pos
  have hG_add : Real.Gamma (1 + (d : ℝ) / 2) = ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2) := by
    rw [add_comm, Real.Gamma_add_one hd_pos.ne']
  have h4pi : (4 * Real.pi) ^ (-(d : ℝ) / 2) = Real.pi ^ ((d : ℝ) / 2) / (2 * Real.pi) ^ d := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have h4 : (4 : ℝ) ^ ((d : ℝ) / 2) = (2 : ℝ) ^ d := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by positivity),
        show (2 : ℝ) * ((d : ℝ) / 2) = (d : ℝ) by ring, Real.rpow_natCast]
    have hpi_ratio : Real.pi ^ ((d : ℝ) / 2) / Real.pi ^ d = (Real.pi ^ ((d : ℝ) / 2))⁻¹ := by
      rw [div_eq_mul_inv, ← Real.rpow_natCast Real.pi d, ← Real.rpow_neg hpi.le, ← Real.rpow_add hpi,
        show (d : ℝ) / 2 + -(d : ℝ) = -((d : ℝ) / 2) by ring, Real.rpow_neg hpi.le]
    rw [show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg (by positivity),
      Real.mul_rpow (by positivity) hpi.le, h4, mul_inv, ← hpi_ratio, mul_pow]
    ring
  unfold a omega
  rw [hG_add, h4pi]
  field_simp [hG_pos.ne', hd_pos.ne', (pow_pos (show 0 < 2 * Real.pi by positivity) d).ne']

theorem boundary_four_pi_rpow_div_gamma {d : ℕ} (hd : 2 ≤ d) :
    (1 / 4 : ℝ) * (4 * Real.pi) ^ (-((d - 1 : ℕ) : ℝ) / 2) / Real.Gamma (((d - 1 : ℕ) : ℝ) / 2) =
      (((d - 1 : ℕ) : ℝ) / 2) * b d := by
  have h1 := four_pi_rpow_div_gamma (d := d - 1) (by omega)
  unfold b
  calc (1 / 4 : ℝ) * (4 * Real.pi) ^ (-((d - 1 : ℕ) : ℝ) / 2) / Real.Gamma (((d - 1 : ℕ) : ℝ) / 2)
      = (1 / 4 : ℝ) * ((4 * Real.pi) ^ (-((d - 1 : ℕ) : ℝ) / 2) / Real.Gamma (((d - 1 : ℕ) : ℝ) / 2)) := by ring
    _ = (1 / 4 : ℝ) * ((((d - 1 : ℕ) : ℝ) / 2) * a (d - 1)) := by rw [h1]
    _ = (((d - 1 : ℕ) : ℝ) / 2) * (a (d - 1) / 4) := by ring

/-! ## Section 2: Complex Gamma-Laplace Integral on `{z : ℂ | 0 < z.re}` -/

theorem integrableOn_exp_neg_mul_rpow {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    IntegrableOn (fun u : ℝ => Real.exp (-a * u) * u ^ (s - 1)) (Ioi 0) volume := by
  have h1 : IntegrableOn (fun v : ℝ => Real.exp (-v) * v ^ (s - 1)) (Ioi 0) volume := by
    have hG := Real.GammaIntegral_convergent hs
    exact hG.congr_fun (fun v _ => by simp [mul_comm]) measurableSet_Ioi
  have h2 : IntegrableOn (fun u : ℝ => Real.exp (-(a * u)) * (a * u) ^ (s - 1)) (Ioi 0) volume := by
    have hi := (integrable_indicator_iff measurableSet_Ioi).mpr h1
    have hcomp := hi.comp_mul_left' ha.ne'
    rw [← integrable_indicator_iff measurableSet_Ioi]
    refine hcomp.congr (Eventually.of_forall fun u => ?_)
    by_cases hu : 0 < u
    · have hau : 0 < a * u := mul_pos ha hu
      simp [Set.indicator_of_mem (show u ∈ Ioi 0 from hu),
        Set.indicator_of_mem (show a * u ∈ Ioi 0 from hau)]
    · have hau : ¬ 0 < a * u := fun h => hu (pos_of_mul_pos_right h ha.le)
      simp [Set.indicator_of_notMem (show u ∉ Ioi 0 from hu),
        Set.indicator_of_notMem (show a * u ∉ Ioi 0 from hau)]
  refine (h2.const_mul (a ^ (1 - s))).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 < u := mem_Ioi.mp hu
  calc a ^ (1 - s) * (Real.exp (-(a * u)) * (a * u) ^ (s - 1))
      = Real.exp (-a * u) * ((a ^ (1 - s) * a ^ (s - 1)) * u ^ (s - 1)) := by
        rw [Real.mul_rpow ha.le hu0.le, neg_mul]; ring
    _ = Real.exp (-a * u) * u ^ (s - 1) := by
        rw [← Real.rpow_add ha, show 1 - s + (s - 1) = 0 by ring, Real.rpow_zero, one_mul]

theorem integral_exp_neg_mul_rpow {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    (∫ u in Ioi (0 : ℝ), Real.exp (-a * u) * u ^ (s - 1)) = Real.Gamma s * a ^ (-s) := by
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
    (fun v : ℝ => Real.exp (-v) * v ^ (s - 1)) (0 : ℝ) ha
  simp only [mul_zero, smul_eq_mul] at hcomp
  have hG : (∫ v in Ioi (0 : ℝ), Real.exp (-v) * v ^ (s - 1)) = Real.Gamma s := by
    rw [Real.Gamma_eq_integral hs]
  rw [hG] at hcomp
  have hrew : (∫ u in Ioi (0 : ℝ), Real.exp (-(a * u)) * (a * u) ^ (s - 1)) =
      a ^ (s - 1) * ∫ u in Ioi (0 : ℝ), Real.exp (-a * u) * u ^ (s - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu0 : 0 < u := mem_Ioi.mp hu
    rw [Real.mul_rpow ha.le hu0.le, neg_mul]; ring
  rw [hrew] at hcomp
  have hpow : a ^ (s - 1) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  calc (∫ u in Ioi (0 : ℝ), Real.exp (-a * u) * u ^ (s - 1))
      = (a ^ (s - 1))⁻¹ * (a ^ (s - 1) * ∫ u in Ioi (0 : ℝ), Real.exp (-a * u) * u ^ (s - 1)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hpow, one_mul]
    _ = (a ^ (s - 1))⁻¹ * (a⁻¹ * Real.Gamma s) := by rw [hcomp]
    _ = Real.Gamma s * ((a ^ (s - 1))⁻¹ * a⁻¹) := by ring
    _ = Real.Gamma s * a ^ (-s) := by
        congr 1
        rw [← Real.rpow_neg ha.le, ← Real.rpow_neg_one a, ← Real.rpow_add ha]
        congr 1; ring

theorem integral_cexp_rpow_eq_Gamma (m : ℕ) (hm : 1 ≤ m) {z : ℂ} (hz : 0 < z.re) :
    (∫ u in Ioi (0 : ℝ), Complex.exp (-z * (u : ℂ)) * ((u ^ ((m : ℝ) / 2 - 1) : ℝ) : ℂ)) =
      ((Real.Gamma ((m : ℝ) / 2) : ℝ) : ℂ) * z ^ (-((m : ℂ) / 2)) := by
  let s : ℝ := (m : ℝ) / 2
  have hs : 0 < s := by
    have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    dsimp only [s]; positivity
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    have hx' : 0 < x.re := hx
    have hy' : 0 < y.re := hy
    change 0 < (a • x + b • y).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · have h1 : 0 < a * x.re := mul_pos ha' hx'
      have h2 : 0 ≤ b * y.re := mul_nonneg hb hy'.le
      linarith
  let F : ℂ → ℂ := fun w =>
    ∫ u in Ioi (0 : ℝ), Complex.exp (-w * (u : ℂ)) * ((u ^ (s - 1) : ℝ) : ℂ)
  let G : ℂ → ℂ := fun w => ((Real.Gamma s : ℝ) : ℂ) * w ^ (-(s : ℂ))
  have hF_diff : DifferentiableOn ℂ F U := fun w₀ hw₀ => by
    have hw₀_re : 0 < w₀.re := hw₀
    let δ : ℝ := w₀.re / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    have hball : Metric.ball w₀ δ ∈ 𝓝 w₀ := Metric.ball_mem_nhds w₀ hδ
    have hmeas : ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable
        (fun u : ℝ => Complex.exp (-w * (u : ℂ)) * ((u ^ (s - 1) : ℝ) : ℂ))
        (volume.restrict (Ioi (0 : ℝ))) := Eventually.of_forall fun w => by
      have hc1 : ContinuousOn (fun u : ℝ => Complex.exp (-w * (u : ℂ))) (Ioi 0) :=
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
      have hc2 : ContinuousOn (fun u : ℝ => ((u ^ (s - 1) : ℝ) : ℂ)) (Ioi 0) :=
        Complex.continuous_ofReal.continuousOn.comp
          (continuousOn_id.rpow_const fun u hu => Or.inl (mem_Ioi.mp hu).ne') (mapsTo_univ _ _)
      exact (hc1.mul hc2).aestronglyMeasurable measurableSet_Ioi
    have hint0 : Integrable (fun u : ℝ => Complex.exp (-w₀ * (u : ℂ)) * ((u ^ (s - 1) : ℝ) : ℂ))
        (volume.restrict (Ioi (0 : ℝ))) := by
      refine (integrableOn_exp_neg_mul_rpow hw₀_re hs).mono' (hmeas.self_of_nhds) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := mem_Ioi.mp hu
      rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _)]
      have hre : (-w₀ * (u : ℂ)).re = -w₀.re * u := by
        simp [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im]
      rw [hre]
    have hF'_meas : AEStronglyMeasurable
        (fun u : ℝ => -(u : ℂ) * Complex.exp (-w₀ * (u : ℂ)) * ((u ^ (s - 1) : ℝ) : ℂ))
        (volume.restrict (Ioi (0 : ℝ))) := by
      have hc1 : ContinuousOn (fun u : ℝ => -(u : ℂ) * Complex.exp (-w₀ * (u : ℂ))) (Ioi 0) :=
        (Complex.continuous_ofReal.neg.mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).continuousOn
      have hc2 : ContinuousOn (fun u : ℝ => ((u ^ (s - 1) : ℝ) : ℂ)) (Ioi 0) :=
        Complex.continuous_ofReal.continuousOn.comp
          (continuousOn_id.rpow_const fun u hu => Or.inl (mem_Ioi.mp hu).ne') (mapsTo_univ _ _)
      exact (hc1.mul hc2).aestronglyMeasurable measurableSet_Ioi
    have hbound_int : Integrable (fun u : ℝ => Real.exp (-δ * u) * u ^ ((s + 1) - 1))
        (volume.restrict (Ioi (0 : ℝ))) := integrableOn_exp_neg_mul_rpow hδ (by linarith)
    have hbound : ∀ᵐ (u : ℝ) ∂volume.restrict (Ioi (0 : ℝ)), ∀ w ∈ Metric.ball w₀ δ,
        ‖-(u : ℂ) * Complex.exp (-w * (u : ℂ)) * ((u ^ (s - 1) : ℝ) : ℂ)‖ ≤
          Real.exp (-δ * u) * u ^ ((s + 1) - 1) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu w hw
      have hu0 : 0 < u := mem_Ioi.mp hu
      have hw_re : δ ≤ w.re := by
        have hd1 : |w.re - w₀.re| < δ := by
          have := Complex.abs_re_le_norm (w - w₀)
          rw [Complex.sub_re] at this
          exact this.trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hw)
        have := (abs_lt.mp hd1).1
        dsimp only [δ] at this ⊢; linarith
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hu0.le,
        Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _)]
      have hre : (-w * (u : ℂ)).re = -w.re * u := by
        simp [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im]
      rw [hre]
      have hexp : Real.exp (-w.re * u) ≤ Real.exp (-δ * u) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hpow : u * u ^ (s - 1) = u ^ ((s + 1) - 1) := by
        rw [show (s + 1) - 1 = 1 + (s - 1) by ring, Real.rpow_add hu0, Real.rpow_one]
      calc u * Real.exp (-w.re * u) * u ^ (s - 1)
          = Real.exp (-w.re * u) * (u * u ^ (s - 1)) := by ring
        _ ≤ Real.exp (-δ * u) * (u * u ^ (s - 1)) :=
            mul_le_mul_of_nonneg_right hexp (by positivity)
        _ = Real.exp (-δ * u) * u ^ ((s + 1) - 1) := by rw [hpow]
    have hdiff_pt : ∀ᵐ (u : ℝ) ∂volume.restrict (Ioi (0 : ℝ)), ∀ w ∈ Metric.ball w₀ δ,
        HasDerivAt (fun x : ℂ => Complex.exp (-x * (u : ℂ)) * ((u ^ (s - 1) : ℝ) : ℂ))
          (-(u : ℂ) * Complex.exp (-w * (u : ℂ)) * ((u ^ (s - 1) : ℝ) : ℂ)) w :=
      Eventually.of_forall fun u w _ => by
        have h1 : HasDerivAt (fun x : ℂ => -x * (u : ℂ)) (-(u : ℂ)) w := by
          simpa using ((hasDerivAt_id w).neg).mul_const (u : ℂ)
        have h2 := (h1.cexp).mul_const ((u ^ (s - 1) : ℝ) : ℂ)
        refine h2.congr_deriv ?_; ring
    exact ((hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun w (u : ℝ) => Complex.exp (-w * (u : ℂ)) * ((u ^ (s - 1) : ℝ) : ℂ))
      (F' := fun w (u : ℝ) => -(u : ℂ) * Complex.exp (-w * (u : ℂ)) * ((u ^ (s - 1) : ℝ) : ℂ))
      hball hmeas hint0 hF'_meas hbound hbound_int hdiff_pt).2.differentiableAt).differentiableWithinAt
  have hG_diff : DifferentiableOn ℂ G U := fun w hw => by
    have hslit : w ∈ Complex.slitPlane := Or.inl hw
    exact ((differentiableAt_id.cpow_const hslit).const_mul _).differentiableWithinAt
  have hF_ana : AnalyticOnNhd ℂ F U := hF_diff.analyticOnNhd hU_open
  have hG_ana : AnalyticOnNhd ℂ G U := hG_diff.analyticOnNhd hU_open
  have hreal : ∀ r : ℝ, 0 < r → F (r : ℂ) = G (r : ℂ) := fun r hr => by
    dsimp only [F, G]
    have heq : (fun u : ℝ => Complex.exp (-(r : ℂ) * (u : ℂ)) * ((u ^ (s - 1) : ℝ) : ℂ)) =
        fun u : ℝ => Complex.ofRealCLM (Real.exp (-r * u) * u ^ (s - 1)) := by
      ext u; change Complex.exp (-(r : ℂ) * (u : ℂ)) * ((u ^ (s - 1) : ℝ) : ℂ) =
        ((Real.exp (-r * u) * u ^ (s - 1) : ℝ) : ℂ)
      rw [Complex.ofReal_mul, Complex.ofReal_exp]; push_cast; ring
    have hint_r : Integrable (fun u : ℝ => Real.exp (-r * u) * u ^ (s - 1))
        (volume.restrict (Ioi (0 : ℝ))) := integrableOn_exp_neg_mul_rpow hr hs
    rw [heq, Complex.ofRealCLM.integral_comp_comm hint_r]
    change ((∫ u in Ioi (0 : ℝ), Real.exp (-r * u) * u ^ (s - 1) : ℝ) : ℂ) = _
    rw [integral_exp_neg_mul_rpow hr hs, Complex.ofReal_mul, Complex.ofReal_cpow hr.le]
    congr 1; push_cast; rfl
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), F w = G w := by
    rw [Filter.frequently_iff]
    intro V hV
    rw [mem_nhdsWithin] at hV
    obtain ⟨W, hW_open, h1W, hsub⟩ := hV
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hW_open 1 h1W
    let t : ℝ := 1 + r / 2
    have ht_pos : 0 < t := by dsimp only [t]; linarith
    have ht_ne : (t : ℂ) ≠ 1 := by
      intro h; have := Complex.ofReal_injective (by simpa using h : (t : ℂ) = ((1 : ℝ) : ℂ))
      dsimp only [t] at this; linarith
    have ht_mem : (t : ℂ) ∈ W := hr_ball (by
      rw [Metric.mem_ball, dist_eq_norm, show (t : ℂ) - 1 = ((r / 2 : ℝ) : ℂ) by dsimp only [t]; push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith)
    exact ⟨(t : ℂ), hsub ⟨ht_mem, ht_ne⟩, hreal t ht_pos⟩
  have h1U : (1 : ℂ) ∈ U := by change (0 : ℝ) < (1 : ℂ).re; simp
  have heq_on := hF_ana.eqOn_of_preconnected_of_frequently_eq hG_ana hU_conv.isPreconnected h1U hfreq
  have hz_eq := heq_on hz
  dsimp only [F, G, s] at hz_eq
  rw [hz_eq]
  congr 2; push_cast; rfl

/-! ## Section 3: Approximate-Identity Kernel of `hsCutoff` and Vanishing Moments -/

/-- Inverse Fourier kernel of `hsCutoff`: `K_hs v = (2π)⁻¹ ∫ e^{i r v} hsCutoff(r) dr`. -/
def hsKer (v : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * ∫ r : ℝ, Complex.exp (Complex.I * ((r * v : ℝ) : ℂ)) * (hsCutoff r : ℂ)

theorem hsCutoff_hasCompactSupport : HasCompactSupport hsCutoff :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun t ht => by
    by_contra hnot
    have hge : 1 ≤ |t| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    exact ht (hsCutoff_eq_zero_of_abs_ge hge)

/-- Rapid decay of `hsKer v`: `∀ m : ℕ, ∃ C > 0, ∀ v, ‖hsKer v‖ ≤ C / (1 + |v|)^m`. -/
theorem exists_hsKer_decay (m : ℕ) :
    ∃ C > 0, ∀ v : ℝ, ‖hsKer v‖ ≤ C / (1 + |v|) ^ m := by
  have hcd : ContDiff ℝ ∞ (fun r : ℝ => (hsCutoff r : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hsCutoff_contDiff
  have hcs : HasCompactSupport (fun r : ℝ => (hsCutoff r : ℂ)) :=
    hsCutoff_hasCompactSupport.comp_left Complex.ofReal_zero
  let I0 : ℝ := ∫ r : ℝ, ‖(hsCutoff r : ℂ)‖
  let Im : ℝ := ∫ r : ℝ, ‖iteratedDeriv m (fun q : ℝ => (hsCutoff q : ℂ)) r‖
  have hI0_nn : 0 ≤ I0 := integral_nonneg fun _ => norm_nonneg _
  have hIm_nn : 0 ≤ Im := integral_nonneg fun _ => norm_nonneg _
  refine ⟨(2 : ℝ) ^ m * (I0 + Im) + 1, by positivity, fun v => ?_⟩
  have h0 : ‖hsKer v‖ ≤ I0 := by
    unfold hsKer
    rw [norm_mul, norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    have h2pi : (2 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
    have hint : ‖∫ r : ℝ, Complex.exp (Complex.I * ((r * v : ℝ) : ℂ)) * (hsCutoff r : ℂ)‖ ≤ I0 := by
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      refine integral_congr_ae (Eventually.of_forall fun r => ?_)
      dsimp only
      rw [norm_mul, show Complex.I * ((r * v : ℝ) : ℂ) = ((r * v : ℝ) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
    calc (2 * Real.pi)⁻¹ * ‖∫ r : ℝ, Complex.exp (Complex.I * ((r * v : ℝ) : ℂ)) * (hsCutoff r : ℂ)‖
        ≤ 1 * I0 := mul_le_mul h2pi hint (norm_nonneg _) zero_le_one
      _ = I0 := one_mul _
  by_cases hv : |v| ≤ 1
  · have h1v : (1 + |v|) ^ m ≤ (2 : ℝ) ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
    rw [le_div_iff₀ (by positivity)]
    calc ‖hsKer v‖ * (1 + |v|) ^ m ≤ I0 * (2 : ℝ) ^ m :=
          mul_le_mul h0 h1v (by positivity) hI0_nn
      _ ≤ (2 : ℝ) ^ m * (I0 + Im) + 1 := by nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) m, hIm_nn]
  · push Not at hv
    have hv0 : v ≠ 0 := by intro h; subst h; simp at hv; linarith
    have hibp := norm_ibp_1d_exp_le m hcd hcs hv0
    have hbd : ‖hsKer v‖ ≤ |v|⁻¹ ^ m * Im := by
      unfold hsKer
      rw [norm_mul, norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      have h2pi : (2 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
      calc (2 * Real.pi)⁻¹ * ‖∫ r : ℝ, Complex.exp (Complex.I * ((r * v : ℝ) : ℂ)) * (hsCutoff r : ℂ)‖
          ≤ 1 * (|v|⁻¹ ^ m * Im) := mul_le_mul h2pi hibp (norm_nonneg _) zero_le_one
        _ = |v|⁻¹ ^ m * Im := one_mul _
    have h1v : 1 + |v| ≤ 2 * |v| := by linarith
    rw [le_div_iff₀ (by positivity)]
    calc ‖hsKer v‖ * (1 + |v|) ^ m
        ≤ (|v|⁻¹ ^ m * Im) * (2 * |v|) ^ m :=
          mul_le_mul hbd (pow_le_pow_left₀ (by positivity) h1v m) (by positivity) (by positivity)
      _ = (2 : ℝ) ^ m * Im * ((|v|⁻¹ * |v|) ^ m) := by rw [mul_pow, mul_pow]; ring
      _ = (2 : ℝ) ^ m * Im := by rw [inv_mul_cancel₀ (abs_pos.mpr hv0).ne', one_pow, mul_one]
      _ ≤ (2 : ℝ) ^ m * (I0 + Im) + 1 := by nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) m, hI0_nn]

theorem hsKer_continuous : Continuous hsKer := by
  unfold hsKer
  have hcs : HasCompactSupport (fun r : ℝ => (hsCutoff r : ℂ)) :=
    hsCutoff_hasCompactSupport.comp_left Complex.ofReal_zero
  have hint : Integrable (fun r : ℝ => ‖(hsCutoff r : ℂ)‖) volume :=
    (Complex.continuous_ofReal.comp hsCutoff_contDiff.continuous).norm.integrable_of_hasCompactSupport
      hcs.norm
  refine continuous_const.mul (MeasureTheory.continuous_of_dominated ?_ ?_ hint ?_)
  · intro v
    exact ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_id.mul continuous_const)))).mul (Complex.continuous_ofReal.comp hsCutoff_contDiff.continuous)).aestronglyMeasurable
  · intro v; refine Eventually.of_forall fun r => ?_
    rw [norm_mul, show Complex.I * ((r * v : ℝ) : ℂ) = ((r * v : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  · refine Eventually.of_forall fun r => ?_
    exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_id)))).mul continuous_const

theorem hsKer_pow_integrable (k : ℕ) :
    Integrable (fun v : ℝ => ((v ^ k : ℝ) : ℂ) * hsKer v) volume := by
  obtain ⟨C, hC, hdec⟩ := exists_hsKer_decay (k + 2)
  have h1 : Integrable (fun v : ℝ => C * (1 + |v|) ^ (-(2 : ℝ))) volume := by
    have h := (integrable_one_add_norm (E := ℝ) (μ := volume) (r := (2 : ℝ)) (by simp)).const_mul C
    exact h.congr (Eventually.of_forall fun v => by dsimp only; rw [Real.norm_eq_abs])
  refine h1.mono' ((Complex.continuous_ofReal.comp (continuous_pow k)).mul hsKer_continuous).aestronglyMeasurable
    (Eventually.of_forall fun v => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow]
  refine (mul_le_mul_of_nonneg_left (hdec v) (pow_nonneg (abs_nonneg v) k)).trans ?_
  rw [Real.rpow_neg (by positivity), Real.rpow_two]
  have hpow : |v| ^ k * (C / (1 + |v|) ^ (k + 2)) = C * (|v| ^ k / (1 + |v|) ^ k) * ((1 + |v|) ^ 2)⁻¹ := by
    rw [pow_add, div_eq_mul_inv, mul_inv]; ring
  rw [hpow]
  have hle1 : |v| ^ k / (1 + |v|) ^ k ≤ 1 :=
    (div_le_one (by positivity)).mpr (pow_le_pow_left₀ (abs_nonneg v) (by linarith) k)
  calc C * (|v| ^ k / (1 + |v|) ^ k) * ((1 + |v|) ^ 2)⁻¹
      ≤ C * 1 * ((1 + |v|) ^ 2)⁻¹ := by gcongr
    _ = C * ((1 + |v|) ^ 2)⁻¹ := by ring

theorem hsKer_integrable : Integrable hsKer volume := by
  simpa [pow_zero] using hsKer_pow_integrable 0

/-- Exact Schwartz representation of `hsKer` via `𝓕⁻`, yielding `∫ v^k hsKer(v) dv = δ_{k,0}`! -/
theorem hsKer_moment_eq (k : ℕ) :
    (∫ v : ℝ, ((v ^ k : ℝ) : ℂ) * hsKer v) = if k = 0 then 1 else 0 := by
  have hcd : ContDiff ℝ ∞ (fun r : ℝ => (hsCutoff r : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hsCutoff_contDiff
  have hcs : HasCompactSupport (fun r : ℝ => (hsCutoff r : ℂ)) :=
    hsCutoff_hasCompactSupport.comp_left Complex.ofReal_zero
  let g_k : ℝ → ℂ := fun r => (Complex.I) ^ k * iteratedDeriv k (fun q : ℝ => (hsCutoff q : ℂ)) r
  have hgk_cd : ContDiff ℝ ∞ g_k := contDiff_const.mul (contDiff_iteratedDeriv_infty hcd k)
  have hgk_cs : HasCompactSupport g_k := (hasCompactSupport_iteratedDeriv hcs k).mul_left
  have hpt : ∀ v : ℝ, ((v ^ k : ℝ) : ℂ) * hsKer v =
      (2 * Real.pi : ℂ)⁻¹ * ∫ r : ℝ, Complex.exp (Complex.I * ((r * v : ℝ) : ℂ)) * g_k r := fun v => by
    by_cases hv : v = 0
    · subst hv
      cases k with
      | zero =>
        simp only [pow_zero, Complex.ofReal_one, one_mul, mul_zero, g_k, iteratedDeriv_zero, hsKer]
      | succ j =>
        simp only [zero_pow (Nat.succ_ne_zero j), Complex.ofReal_zero, zero_mul, mul_zero,
          Complex.exp_zero, one_mul]
        have hiter_cd := contDiff_iteratedDeriv_infty hcd j
        have hiter_cs := hasCompactSupport_iteratedDeriv hcs j
        have h0_int : (∫ r : ℝ, deriv (iteratedDeriv j (fun q : ℝ => (hsCutoff q : ℂ))) r) = 0 := by
          obtain ⟨R, hR⟩ := hiter_cs.isBounded.subset_closedBall (0 : ℝ)
          let M : ℝ := max R 1
          have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
          have hzero : ∀ r : ℝ, M < |r| → iteratedDeriv j (fun q : ℝ => (hsCutoff q : ℂ)) r = 0 := fun r hr => by
            apply image_eq_zero_of_notMem_tsupport
            intro hm; have := hR hm; rw [mem_closedBall, Real.dist_eq, sub_zero] at this
            linarith [le_max_left R 1]
          have hdzero : ∀ r : ℝ, M < |r| → deriv (iteratedDeriv j (fun q : ℝ => (hsCutoff q : ℂ))) r = 0 := fun r hr => by
            have hev : iteratedDeriv j (fun q : ℝ => (hsCutoff q : ℂ)) =ᶠ[𝓝 r] fun _ => 0 :=
              Filter.Eventually.mono ((isOpen_lt continuous_const continuous_abs).mem_nhds hr) hzero
            rw [hev.deriv_eq, deriv_const]
          have hred : (∫ r : ℝ, deriv (iteratedDeriv j (fun q : ℝ => (hsCutoff q : ℂ))) r) =
              ∫ r in (-(M + 1))..(M + 1), deriv (iteratedDeriv j (fun q : ℝ => (hsCutoff q : ℂ))) r := by
            rw [intervalIntegral.integral_of_le (by linarith), setIntegral_congr_set Ioc_ae_eq_Icc,
              ← integral_indicator measurableSet_Icc]
            refine integral_congr_ae (Eventually.of_forall fun r => ?_)
            by_cases hr : r ∈ Icc (-(M + 1)) (M + 1)
            · rw [Set.indicator_of_mem hr]
            · rw [Set.indicator_of_notMem hr]
              have hgt : M < |r| := by
                rw [mem_Icc, not_and_or, not_le, not_le] at hr
                rcases hr with h1 | h2
                · rw [abs_of_neg (by linarith)]; linarith
                · rw [abs_of_pos (by linarith)]; linarith
              exact hdzero r hgt
          rw [hred]
          have hcont_d : Continuous (deriv (iteratedDeriv j (fun q : ℝ => (hsCutoff q : ℂ)))) :=
            (contDiff_deriv_infty hiter_cd).continuous
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -(M + 1)) (b := M + 1)
            (fun r _ => (hiter_cd.differentiable (by simp) r).hasDerivAt)
            (hcont_d.intervalIntegrable _ _)
          rw [hftc, hzero (M + 1) (by rw [abs_of_pos (by linarith)]; linarith),
            hzero (-(M + 1)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith), sub_self]
        symm
        dsimp only [g_k]
        rw [integral_const_mul]
        have heq_d : (fun r : ℝ => iteratedDeriv (j + 1) (fun q : ℝ => (hsCutoff q : ℂ)) r) =
            fun r => deriv (iteratedDeriv j (fun q : ℝ => (hsCutoff q : ℂ))) r := by
          ext r; rw [iteratedDeriv_succ]
        rw [heq_d, h0_int, mul_zero, mul_zero]
    · have hibp : ∀ (m : ℕ) (φ : ℝ → ℂ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
          (∫ r : ℝ, Complex.exp (Complex.I * ((r * v : ℝ) : ℂ)) * φ r) =
            (Complex.I / (v : ℂ)) ^ m *
              ∫ r : ℝ, Complex.exp (Complex.I * ((r * v : ℝ) : ℂ)) * iteratedDeriv m φ r := fun m => by
        induction m with
        | zero => intro φ _ _; simp [iteratedDeriv_zero]
        | succ m ihm =>
          intro φ hφ hcsφ
          have hφ1 : ContDiff ℝ ∞ (deriv φ) := contDiff_deriv_infty hφ
          rw [ibp_1d_exp_one hφ hcsφ hv, ihm (deriv φ) hφ1 hcsφ.deriv, ← mul_assoc, ← pow_succ']
          congr 2; ext r; rw [iteratedDeriv_succ']
      unfold hsKer; dsimp only [g_k]
      rw [hibp k (fun q : ℝ => (hsCutoff q : ℂ)) hcd hcs]
      have hvC : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv
      have hmul : (∫ r : ℝ, Complex.exp (Complex.I * ((r * v : ℝ) : ℂ)) *
            (Complex.I ^ k * iteratedDeriv k (fun q : ℝ => (hsCutoff q : ℂ)) r)) =
          Complex.I ^ k * ∫ r : ℝ, Complex.exp (Complex.I * ((r * v : ℝ) : ℂ)) *
            iteratedDeriv k (fun q : ℝ => (hsCutoff q : ℂ)) r := by
        rw [← integral_const_mul]; congr 1; ext r; ring
      rw [hmul, div_pow, Complex.ofReal_pow]
      field_simp [hvC]
      congr 1; ext r; rw [mul_comm r v]
  let G : 𝓢(ℝ, ℂ) := ccToSchwartz1D hgk_cd hgk_cs
  have hG_inv : (𝓕 (𝓕⁻ G)) 0 = G 0 := by rw [FourierTransform.fourier_fourierInv_eq]
  have hG0_eq : (∫ v : ℝ, ((v ^ k : ℝ) : ℂ) * hsKer v) = G 0 := by
    rw [← hG_inv, SchwartzMap.fourier_coe, Real.fourier_eq]
    have hch := Measure.integral_comp_mul_left
      (fun ξ : ℝ => Real.fourierChar (-inner ℝ ξ (0 : ℝ)) • (𝓕⁻ G) ξ) (2 * Real.pi)⁻¹
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    rw [inv_inv, abs_of_pos h2pi_pos] at hch
    have h1 : (∫ ξ : ℝ, Real.fourierChar (-inner ℝ ξ (0 : ℝ)) • (𝓕⁻ G) ξ) =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ v : ℝ, Real.fourierChar (-inner ℝ (v / (2 * Real.pi)) (0 : ℝ)) • (𝓕⁻ G) (v / (2 * Real.pi)) := by
      have hch' : (∫ v : ℝ, Real.fourierChar (-inner ℝ (v / (2 * Real.pi)) (0 : ℝ)) • (𝓕⁻ G) (v / (2 * Real.pi))) =
          (2 * Real.pi) • ∫ ξ : ℝ, Real.fourierChar (-inner ℝ ξ (0 : ℝ)) • (𝓕⁻ G) ξ := by
        simpa [div_eq_inv_mul] using hch
      rw [hch', Complex.real_smul, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
        inv_mul_cancel₀ h2pi_pos.ne', Complex.ofReal_one, one_mul]
    rw [h1, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only
    rw [hpt v, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
    have h0 : (Real.fourierChar (0 : ℝ) : ℂ) = 1 := by rw [Real.fourierChar_apply]; simp
    simp only [inner_zero_right, neg_zero, Circle.smul_def, smul_eq_mul, h0, one_mul]
    congr 1
    · push_cast; rfl
    · refine integral_congr_ae (Eventually.of_forall fun r => ?_)
      change Complex.exp (Complex.I * ((r * v : ℝ) : ℂ)) * g_k r =
        (Real.fourierChar (inner ℝ r (v / (2 * Real.pi))) : ℂ) * g_k r
      rw [Real.fourierChar_apply]
      congr 2
      have hpiC : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast h2pi_pos.ne'
      simp only [RCLike.inner_apply, conj_trivial]
      push_cast; field_simp [hpiC]
  rw [hG0_eq]
  change g_k 0 = if k = 0 then 1 else 0
  dsimp only [g_k]
  cases k with
  | zero =>
    simp only [pow_zero, iteratedDeriv_zero, one_mul, ↓reduceIte]
    rw [hsCutoff_eq_one_of_abs_le (by norm_num : |(0 : ℝ)| ≤ 1 / 2), Complex.ofReal_one]
  | succ j =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hev : (fun q : ℝ => (hsCutoff q : ℂ)) =ᶠ[𝓝 (0 : ℝ)] fun _ => (1 : ℂ) := by
      have hopen : IsOpen {q : ℝ | |q| < 1 / 2} := isOpen_lt continuous_abs continuous_const
      refine Filter.Eventually.mono (hopen.mem_nhds (by norm_num : |(0 : ℝ)| < 1 / 2)) fun q hq => ?_
      dsimp only
      rw [hsCutoff_eq_one_of_abs_le hq.le, Complex.ofReal_one]
    have hstep : ∀ l : ℕ, iteratedDeriv (l + 1) (fun q : ℝ => (hsCutoff q : ℂ)) =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := fun l => by
      induction l with
      | zero =>
        filter_upwards [hev.eventuallyEq_nhds] with x hx
        rw [iteratedDeriv_one, hx.deriv_eq, deriv_const]
      | succ l ihl =>
        filter_upwards [ihl.eventuallyEq_nhds] with x hx
        rw [iteratedDeriv_succ, hx.deriv_eq, deriv_const]
    rw [(hstep j).eq_of_nhds, mul_zero]

/-! ## Section 4: Modular Helpers for Short-Time Model Integral -/

/-- `dampedWin s₀ h t - 1` vanishes quadratically in `(t, h)`. -/
private theorem dampedWin_sub_one_bound {s₀ : ℝ} (hs₀ : 0 < s₀) :
    ∃ C_dw > 0, ∀ {h : ℝ}, 0 < h → h ≤ 1 → ∀ t : ℝ,
      ‖dampedWin s₀ h t - 1‖ ≤ C_dw * (t ^ 2 + h * |t| + h ^ 2) := by
  let f : ℝ → ℝ := fun t => kHat (t / s₀)
  have hf_cd : ContDiff ℝ ∞ f := kHat_contDiff.comp (contDiff_id.div_const s₀)
  have hf0 : f 0 = 1 := by dsimp only [f]; rw [zero_div, kHat_zero]
  have hf_even : ∀ t : ℝ, f (-t) = f t := fun t => by dsimp only [f]; rw [neg_div, kHat_even]
  have hfd0 : deriv f 0 = 0 := by
    have h1 : HasDerivAt f (deriv f 0) 0 := (hf_cd.differentiable (by simp) 0).hasDerivAt
    have hneg : HasDerivAt (fun t : ℝ => -t) (-1) 0 := hasDerivAt_neg (0 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ => f (-t)) (deriv f 0 * (-1)) 0 :=
      (by simpa [neg_zero] using h1 : HasDerivAt f (deriv f 0) (-0)).comp 0 hneg
    have h3 : (fun t => f (-t)) = f := funext hf_even
    rw [h3] at h2
    have heq := h1.unique h2
    linarith
  have hcd1 : ContDiff ℝ ∞ (deriv f) := contDiff_deriv_infty hf_cd
  have hcd2 : ContDiff ℝ ∞ (iteratedDeriv 2 f) := contDiff_iteratedDeriv_infty hf_cd 2
  have hf2_zero : ∀ t : ℝ, s₀ < |t| → iteratedDeriv 2 f t = 0 := fun t ht => by
    have hlt : (2 / 3) * s₀ < |t| := by linarith
    have hev : f =ᶠ[𝓝 t] fun _ => 0 :=
      Filter.Eventually.mono ((isOpen_lt continuous_const continuous_abs).mem_nhds hlt) fun r hr =>
        kHat_eq_zero_of_abs_ge (by rw [abs_div, abs_of_pos hs₀, le_div_iff₀ hs₀]; exact hr.le)
    have h1 : deriv f =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [hev.eventuallyEq_nhds] with r hr; rw [hr.deriv_eq, deriv_const]
    have h2 : iteratedDeriv 2 f =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [h1.eventuallyEq_nhds] with r hr
      rw [iteratedDeriv_succ, iteratedDeriv_one, hr.deriv_eq, deriv_const]
    exact h2.eq_of_nhds
  obtain ⟨M2, hM2⟩ := (isCompact_Icc (a := -s₀) (b := s₀)).exists_bound_of_continuousOn hcd2.continuous.continuousOn
  let B2 : ℝ := max M2 0 + 1
  have hB2_pos : 0 < B2 := by dsimp only [B2]; linarith [le_max_right M2 0]
  have hbd2 : ∀ t : ℝ, |iteratedDeriv 2 f t| ≤ B2 := fun t => by
    by_cases ht : t ∈ Icc (-s₀) s₀
    · have h := hM2 t ht; rw [Real.norm_eq_abs] at h
      dsimp only [B2]; linarith [le_max_left M2 0]
    · have hgt : s₀ < |t| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [hf2_zero t hgt, abs_zero]; exact hB2_pos.le
  have hbd1 : ∀ t : ℝ, |deriv f t| ≤ B2 * |t| := fun t => by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := t)
      (fun x _ => by
        have := (hcd1.differentiable (by simp) x).hasDerivAt
        rwa [show deriv (deriv f) x = iteratedDeriv 2 f x by rw [iteratedDeriv_succ, iteratedDeriv_one]] at this)
      (hcd2.continuous.intervalIntegrable 0 t)
    rw [hfd0, sub_zero] at hftc
    rw [← hftc]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := B2)
      (f := iteratedDeriv 2 f) (a := 0) (b := t) fun x _ => by simpa [Real.norm_eq_abs] using hbd2 x
    simpa [Real.norm_eq_abs, mul_comm] using hle
  have hbd0 : ∀ t : ℝ, |f t - 1| ≤ B2 * t ^ 2 := fun t => by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := t)
      (fun x _ => (hf_cd.differentiable (by simp) x).hasDerivAt)
      (hcd1.continuous.intervalIntegrable 0 t)
    rw [hf0] at hftc
    rw [← hftc]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := B2 * |t|)
      (f := deriv f) (a := 0) (b := t) fun x hx => by
        have hx_le : |x| ≤ |t| := by
          rcases le_or_gt 0 t with ht0 | ht0
          · rw [Set.uIoc_of_le ht0] at hx
            rw [abs_of_pos hx.1, abs_of_nonneg ht0]; exact hx.2
          · rw [Set.uIoc_of_ge ht0.le] at hx
            rw [abs_of_nonpos hx.2, abs_of_neg ht0]; linarith [hx.1]
        rw [Real.norm_eq_abs]
        exact (hbd1 x).trans (mul_le_mul_of_nonneg_left hx_le hB2_pos.le)
    simpa [Real.norm_eq_abs, sq_abs, mul_assoc, sq] using hle
  refine ⟨B2, hB2_pos, fun {h} hh _hh1 t => ?_⟩
  unfold dampedWin
  have hrew : ((kHat (t / s₀) : ℝ) : ℂ) - Complex.I * (h : ℂ) * ((deriv (fun r : ℝ => kHat (r / s₀)) t : ℝ) : ℂ) -
      ((h ^ 2 / 2 : ℝ) : ℂ) * ((iteratedDeriv 2 (fun r : ℝ => kHat (r / s₀)) t : ℝ) : ℂ) - 1 =
      (((f t - 1 : ℝ) : ℂ) - Complex.I * (h : ℂ) * ((deriv f t : ℝ) : ℂ)) -
        ((h ^ 2 / 2 : ℝ) : ℂ) * ((iteratedDeriv 2 f t : ℝ) : ℂ) := by
    dsimp only [f]; push_cast; ring
  rw [hrew]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
    Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hh.le,
    abs_of_nonneg (show 0 ≤ h ^ 2 / 2 by positivity)]
  have h0 := hbd0 t
  have h1 : h * |deriv f t| ≤ B2 * (h * |t|) := by
    calc h * |deriv f t| ≤ h * (B2 * |t|) := mul_le_mul_of_nonneg_left (hbd1 t) hh.le
      _ = B2 * (h * |t|) := by ring
  have h2 : h ^ 2 / 2 * |iteratedDeriv 2 f t| ≤ B2 * h ^ 2 := by
    calc h ^ 2 / 2 * |iteratedDeriv 2 f t| ≤ h ^ 2 / 2 * B2 :=
          mul_le_mul_of_nonneg_left (hbd2 t) (by positivity)
      _ ≤ B2 * h ^ 2 := by nlinarith [sq_nonneg h, hB2_pos]
  nlinarith

private lemma continuous_dampedWin_sub_one {s₀ h : ℝ} :
    Continuous (fun s : ℝ => dampedWin s₀ h (h * s) - 1) := by
  have hf_cd : ContDiff ℝ ∞ (fun t : ℝ => kHat (t / s₀)) := kHat_contDiff.comp (contDiff_id.div_const s₀)
  have hcd1 : Continuous (deriv (fun t : ℝ => kHat (t / s₀))) := (contDiff_deriv_infty hf_cd).continuous
  have hcd2 : Continuous (iteratedDeriv 2 (fun t : ℝ => kHat (t / s₀))) :=
    (contDiff_iteratedDeriv_infty hf_cd 2).continuous
  unfold dampedWin
  exact (((Complex.continuous_ofReal.comp (hf_cd.continuous.comp (continuous_const.mul continuous_id))).sub
    (continuous_const.mul (Complex.continuous_ofReal.comp (hcd1.comp (continuous_const.mul continuous_id))))).sub
    (continuous_const.mul (Complex.continuous_ofReal.comp (hcd2.comp (continuous_const.mul continuous_id))))).sub
    continuous_const

private lemma continuous_one_add_I_mul_cpow (m : ℕ) :
    Continuous (fun s : ℝ => (1 + Complex.I * (s : ℂ)) ^ (-((m : ℕ) : ℂ) / 2)) :=
  (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).cpow continuous_const
    fun _ => Or.inl (by simp)

/-- Term A: Fubini approximate-identity bound on `(2π)⁻¹ ∫ e^{i s E} hsCutoff(h^ε s) (1 + i s)^{-m/2} ds`. -/
private theorem shortTime_fubini_conv_approx (m : ℕ) (hm : 1 ≤ m)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C_conv > 0, ∀ {h E : ℝ}, 0 < h → h ≤ 1 → E ∈ Icc (1 / 4 : ℝ) 2 →
      ‖(2 * Real.pi : ℂ)⁻¹ *
          (∫ s : ℝ, Complex.exp (Complex.I * ((s * E : ℝ) : ℂ)) *
            ((hsCutoff (h ^ ε * s) : ℝ) : ℂ) * (1 + Complex.I * (s : ℂ)) ^ (-((m : ℕ) : ℂ) / 2)) -
        (((Real.Gamma ((m : ℝ) / 2))⁻¹ * Real.exp (-E) * E ^ ((m : ℝ) / 2 - 1) : ℝ) : ℂ)‖ ≤
        C_conv * h ^ (3 / 2 : ℝ) := by
  let s_exp : ℝ := (m : ℝ) / 2
  have hs_pos : 0 < s_exp := by
    have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    dsimp only [s_exp]; positivity
  have hG_pos : 0 < Real.Gamma s_exp := Real.Gamma_pos_of_pos hs_pos
  let K : ℕ := Nat.ceil (2 / ε) + 2
  have hK_eps : (2 : ℝ) ≤ (K : ℝ) * ε := by
    have h1 : 2 / ε ≤ (K : ℝ) := (Nat.le_ceil _).trans (by dsimp only [K]; exact_mod_cast Nat.le_add_right _ 2)
    exact (div_le_iff₀ hε).mp h1
  have hK_ge1 : 1 ≤ K := by dsimp only [K]; omega
  let g_m : ℝ → ℝ := fun u =>
    if 0 < u then (Real.Gamma s_exp)⁻¹ * Real.exp (-u) * u ^ (s_exp - 1) else 0
  have hgm_int : Integrable g_m volume := by
    have h1 : IntegrableOn (fun u : ℝ => (Real.Gamma s_exp)⁻¹ * (Real.exp (-1 * u) * u ^ (s_exp - 1))) (Ioi 0) volume :=
      (integrableOn_exp_neg_mul_rpow one_pos hs_pos).const_mul _
    rw [← integrable_indicator_iff measurableSet_Ioi] at h1
    refine h1.congr (Eventually.of_forall fun u => ?_)
    by_cases hu : 0 < u
    · simp only [Set.indicator_of_mem (show u ∈ Ioi 0 from hu), g_m, hu, ↓reduceIte, neg_one_mul]
      ring
    · simp only [Set.indicator_of_notMem (show u ∉ Ioi 0 from hu), g_m, hu, ↓reduceIte]
  let g_sm : ℝ → ℝ := fun u => (Real.Gamma s_exp)⁻¹ * Real.exp (-u) * u ^ (s_exp - 1)
  have hg_sm_cd : ContDiffOn ℝ ∞ g_sm (Ioi 0) := by
    have h1 : ContDiffOn ℝ ∞ (fun u : ℝ => (Real.Gamma s_exp)⁻¹ * Real.exp (-u)) (Ioi 0) :=
      (contDiff_const.mul (Real.contDiff_exp.comp contDiff_neg)).contDiffOn
    have h2 : ContDiffOn ℝ ∞ (fun u : ℝ => u ^ (s_exp - 1)) (Ioi 0) := fun u hu =>
      ((contDiffAt_id.rpow_const_of_ne (mem_Ioi.mp hu).ne').contDiffWithinAt)
    exact h1.mul h2
  have hg_sm_at : ∀ x ∈ Icc (1 / 8 : ℝ) 3, ContDiffAt ℝ ∞ g_sm x := fun x hx =>
    (hg_sm_cd x (show (0 : ℝ) < x by linarith [hx.1])).contDiffAt
      (isOpen_Ioi.mem_nhds (show (0 : ℝ) < x by linarith [hx.1]))
  have hg_cd_Icc : ∀ k : ℕ, ContinuousOn (iteratedDeriv k g_sm) (Icc (1 / 8 : ℝ) 3) := fun k x hx =>
    (contDiffAt_iteratedDeriv_infty (hg_sm_at x hx) k).continuousAt.continuousWithinAt
  choose M_j hMj using fun j : Fin (K + 1) =>
    (isCompact_Icc (a := (1 / 8 : ℝ)) (b := 3)).exists_bound_of_continuousOn (hg_cd_Icc j.1)
  let M_all : ℝ := (∑ j : Fin (K + 1), max (M_j j) 0) + 1
  have hMall_pos : 0 < M_all := by
    dsimp only [M_all]
    linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin (K + 1))))
      fun j _ => le_max_right (M_j j) 0]
  have hMall_bd : ∀ j : Fin (K + 1), ∀ x ∈ Icc (1 / 8 : ℝ) 3, |iteratedDeriv j.1 g_sm x| ≤ M_all := fun j x hx => by
    have h1 : |iteratedDeriv j.1 g_sm x| ≤ max (M_j j) 0 := by
      simpa only [Real.norm_eq_abs] using (hMj j x hx).trans (le_max_left _ _)
    have h2 : max (M_j j) 0 ≤ ∑ l : Fin (K + 1), max (M_j l) 0 :=
      Finset.single_le_sum (fun l _ => le_max_right (M_j l) 0) (Finset.mem_univ j)
    dsimp only [M_all]; linarith
  let M_P : ℝ := (∑ j ∈ Finset.range K, M_all / (Nat.factorial j : ℝ)) + 1
  have hMP_pos : 0 < M_P := by
    dsimp only [M_P]
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.range K) =>
      div_nonneg hMall_pos.le (Nat.cast_nonneg (Nat.factorial j))]
  have hker_K_int : Integrable (fun v : ℝ => |v| ^ K * ‖hsKer v‖) volume := by
    have h := (hsKer_pow_integrable K).norm
    exact h.congr (Eventually.of_forall fun v => by
      dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow])
  let I_K : ℝ := ∫ v : ℝ, |v| ^ K * ‖hsKer v‖
  have hIK_nn : 0 ≤ I_K := integral_nonneg fun _ => by positivity
  have hinv2_int : Integrable (fun v : ℝ => (1 + |v|) ^ (-(2 : ℝ))) volume := by
    have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := (2 : ℝ)) (by simp)
    exact h.congr (Eventually.of_forall fun v => by dsimp only; rw [Real.norm_eq_abs])
  let I_inv2 : ℝ := ∫ v : ℝ, (1 + |v|) ^ (-(2 : ℝ))
  have hIinv2_nn : 0 ≤ I_inv2 := integral_nonneg fun _ => by positivity
  obtain ⟨C_far, hCfar_pos, hker_far⟩ := exists_hsKer_decay (2 * K + 2)
  let I_gm : ℝ := ∫ u : ℝ, ‖g_m u‖
  have hIgm_nn : 0 ≤ I_gm := integral_nonneg fun _ => norm_nonneg _
  let C_conv : ℝ := M_all / (Nat.factorial (K - 1) : ℝ) * I_K +
    C_far * (8 : ℝ) ^ (2 * K + 2) * I_gm +
    M_P * (8 : ℝ) ^ (2 * K) * C_far * I_inv2 + 1
  refine ⟨C_conv, by dsimp only [C_conv]; positivity, fun {h E} hh hh1 hE => ?_⟩
  have hE_pos : 0 < E := by linarith [hE.1]
  have hhe_pos : 0 < h ^ ε := Real.rpow_pos_of_pos hh ε
  have hhe_le1 : h ^ ε ≤ 1 := Real.rpow_le_one hh.le hh1 hε.le
  have hgmE : g_m E = (Real.Gamma ((m : ℝ) / 2))⁻¹ * Real.exp (-E) * E ^ ((m : ℝ) / 2 - 1) := by
    dsimp only [g_m, s_exp]; simp [hE_pos]
  rw [← hgmE]
  -- Step 1: Fubini via `integral_cexp_rpow_eq_Gamma`
  have hfub : (2 * Real.pi : ℂ)⁻¹ *
      (∫ s : ℝ, Complex.exp (Complex.I * ((s * E : ℝ) : ℂ)) *
        ((hsCutoff (h ^ ε * s) : ℝ) : ℂ) * (1 + Complex.I * (s : ℂ)) ^ (-((m : ℕ) : ℂ) / 2)) =
      ∫ u : ℝ, (g_m u : ℂ) * (((h ^ ε)⁻¹ : ℝ) : ℂ) * hsKer ((h ^ ε)⁻¹ * (E - u)) := by
    have hpow_int : ∀ s : ℝ, (1 + Complex.I * (s : ℂ)) ^ (-((m : ℕ) : ℂ) / 2) =
        ∫ u : ℝ, Complex.exp (-Complex.I * ((s * u : ℝ) : ℂ)) * (g_m u : ℂ) := fun s => by
      have hG := integral_cexp_rpow_eq_Gamma m hm (z := 1 + Complex.I * (s : ℂ)) (by simp)
      have hG_ne : ((Real.Gamma s_exp : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hG_pos.ne'
      have hexp_eq : (-((m : ℕ) : ℂ) / 2) = -(((m : ℕ) : ℂ) / 2) := by ring
      have h1 : (1 + Complex.I * (s : ℂ)) ^ (-((m : ℕ) : ℂ) / 2) =
          ((Real.Gamma s_exp : ℝ) : ℂ)⁻¹ *
            ∫ u in Ioi (0 : ℝ), Complex.exp (-(1 + Complex.I * (s : ℂ)) * (u : ℂ)) *
              ((u ^ (s_exp - 1) : ℝ) : ℂ) := by
        rw [hexp_eq, hG]; dsimp only [s_exp]; rw [← mul_assoc, inv_mul_cancel₀ hG_ne, one_mul]
      rw [h1, ← integral_const_mul, ← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      by_cases hu : 0 < u
      · simp only [Set.indicator_of_mem (show u ∈ Ioi 0 from hu), g_m, hu, ↓reduceIte]
        have hexp : Complex.exp (-(1 + Complex.I * (s : ℂ)) * (u : ℂ)) =
            Complex.exp (-Complex.I * ((s * u : ℝ) : ℂ)) * ((Real.exp (-u) : ℝ) : ℂ) := by
          rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp]; push_cast; ring
      · simp only [Set.indicator_of_notMem (show u ∉ Ioi 0 from hu), g_m, hu, ↓reduceIte,
          Complex.ofReal_zero, mul_zero]
    have hprod_int : Integrable (fun p : ℝ × ℝ =>
        Complex.exp (Complex.I * ((p.1 * (E - p.2) : ℝ) : ℂ)) *
          ((hsCutoff (h ^ ε * p.1) : ℝ) : ℂ) * (g_m p.2 : ℂ)) (volume.prod volume) := by
      have h1 : Integrable (fun s : ℝ => ‖(hsCutoff (h ^ ε * s) : ℂ)‖) volume := by
        have hc : Continuous (fun s : ℝ => ‖(hsCutoff (h ^ ε * s) : ℂ)‖) :=
          (Complex.continuous_ofReal.comp (hsCutoff_contDiff.continuous.comp
            (continuous_const.mul continuous_id))).norm
        have hcs : HasCompactSupport (fun s : ℝ => hsCutoff (h ^ ε * s)) :=
          hsCutoff_hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft₀ (h ^ ε) hhe_pos.ne')
        exact hc.integrable_of_hasCompactSupport (hcs.comp_left Complex.ofReal_zero).norm
      have h2 : Integrable (fun u : ℝ => ‖(g_m u : ℂ)‖) volume :=
        hgm_int.norm.congr (Eventually.of_forall fun u => by dsimp only; rw [Complex.norm_real])
      refine (h1.mul_prod h2).mono' ?_ (Eventually.of_forall fun p => ?_)
      · have hm1 : AEStronglyMeasurable (fun p : ℝ × ℝ =>
            Complex.exp (Complex.I * ((p.1 * (E - p.2) : ℝ) : ℂ)) *
              ((hsCutoff (h ^ ε * p.1) : ℝ) : ℂ)) (volume.prod volume) :=
          ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_fst.mul (continuous_const.sub continuous_snd))))).mul
            (Complex.continuous_ofReal.comp (hsCutoff_contDiff.continuous.comp
              (continuous_const.mul continuous_fst)))).aestronglyMeasurable
        have hm2 : AEStronglyMeasurable (fun p : ℝ × ℝ => (g_m p.2 : ℂ)) (volume.prod volume) :=
          (Complex.continuous_ofReal.comp_aestronglyMeasurable hgm_int.aestronglyMeasurable).comp_snd
        exact hm1.mul hm2
      · rw [norm_mul, norm_mul,
          show Complex.I * ((p.1 * (E - p.2) : ℝ) : ℂ) = ((p.1 * (E - p.2) : ℝ) : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, one_mul]
    have hrew1 : (∫ s : ℝ, Complex.exp (Complex.I * ((s * E : ℝ) : ℂ)) *
          ((hsCutoff (h ^ ε * s) : ℝ) : ℂ) * (1 + Complex.I * (s : ℂ)) ^ (-((m : ℕ) : ℂ) / 2)) =
        ∫ s : ℝ, ∫ u : ℝ, Complex.exp (Complex.I * ((s * (E - u) : ℝ) : ℂ)) *
          ((hsCutoff (h ^ ε * s) : ℝ) : ℂ) * (g_m u : ℂ) := by
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      dsimp only
      rw [hpow_int s, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only
      have hexp : Complex.exp (Complex.I * ((s * E : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((s * u : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((s * (E - u) : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc Complex.exp (Complex.I * ((s * E : ℝ) : ℂ)) * ((hsCutoff (h ^ ε * s) : ℝ) : ℂ) *
            (Complex.exp (-Complex.I * ((s * u : ℝ) : ℂ)) * (g_m u : ℂ))
          = (Complex.exp (Complex.I * ((s * E : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * ((s * u : ℝ) : ℂ))) *
              ((hsCutoff (h ^ ε * s) : ℝ) : ℂ) * (g_m u : ℂ) := by ring
        _ = _ := by rw [hexp]
    rw [hrew1, integral_integral_swap hprod_int, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only
    have hinner : (∫ s : ℝ, Complex.exp (Complex.I * ((s * (E - u) : ℝ) : ℂ)) *
          ((hsCutoff (h ^ ε * s) : ℝ) : ℂ) * (g_m u : ℂ)) =
        (g_m u : ℂ) * (((h ^ ε)⁻¹ : ℝ) : ℂ) *
          ∫ r : ℝ, Complex.exp (Complex.I * ((r * ((h ^ ε)⁻¹ * (E - u)) : ℝ) : ℂ)) * (hsCutoff r : ℂ) := by
      rw [integral_mul_const]
      have hch := Measure.integral_comp_mul_left
        (fun r : ℝ => Complex.exp (Complex.I * ((r * ((h ^ ε)⁻¹ * (E - u)) : ℝ) : ℂ)) * (hsCutoff r : ℂ)) (h ^ ε)
      rw [abs_of_pos (inv_pos.mpr hhe_pos), Complex.real_smul] at hch
      have hpt_s : (fun s : ℝ => Complex.exp (Complex.I * ((s * (E - u) : ℝ) : ℂ)) * ((hsCutoff (h ^ ε * s) : ℝ) : ℂ)) =
          fun s => Complex.exp (Complex.I * (((h ^ ε * s) * ((h ^ ε)⁻¹ * (E - u)) : ℝ) : ℂ)) *
            ((hsCutoff (h ^ ε * s) : ℝ) : ℂ) := by
        ext s; congr 3; field_simp [hhe_pos.ne']
      rw [hpt_s, hch]; ring
    rw [hinner]; unfold hsKer; ring
  rw [hfub]
  -- Step 2: Change variable `v = (h ^ ε)⁻¹ * (E - u)`
  have hch_v : (∫ u : ℝ, (g_m u : ℂ) * (((h ^ ε)⁻¹ : ℝ) : ℂ) * hsKer ((h ^ ε)⁻¹ * (E - u))) =
      ∫ v : ℝ, (g_m (E - h ^ ε * v) : ℂ) * hsKer v := by
    have h1 := MeasureTheory.integral_sub_left_eq_self
      (fun w : ℝ => (g_m (E - w) : ℂ) * (((h ^ ε)⁻¹ : ℝ) : ℂ) * hsKer ((h ^ ε)⁻¹ * w)) volume E
    have h1' : (∫ u : ℝ, (g_m u : ℂ) * (((h ^ ε)⁻¹ : ℝ) : ℂ) * hsKer ((h ^ ε)⁻¹ * (E - u))) =
        ∫ w : ℝ, (g_m (E - w) : ℂ) * (((h ^ ε)⁻¹ : ℝ) : ℂ) * hsKer ((h ^ ε)⁻¹ * w) := by
      simpa [sub_sub_cancel] using h1
    rw [h1']
    have h2 := Measure.integral_comp_mul_left
      (fun w : ℝ => (g_m (E - w) : ℂ) * (((h ^ ε)⁻¹ : ℝ) : ℂ) * hsKer ((h ^ ε)⁻¹ * w)) (h ^ ε)
    rw [abs_of_pos (inv_pos.mpr hhe_pos), Complex.real_smul] at h2
    have h3 : (∫ w : ℝ, (g_m (E - w) : ℂ) * (((h ^ ε)⁻¹ : ℝ) : ℂ) * hsKer ((h ^ ε)⁻¹ * w)) =
        ((h ^ ε : ℝ) : ℂ) * ∫ v : ℝ, (g_m (E - h ^ ε * v) : ℂ) * (((h ^ ε)⁻¹ : ℝ) : ℂ) *
          hsKer ((h ^ ε)⁻¹ * (h ^ ε * v)) := by
      rw [h2, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hhe_pos.ne', Complex.ofReal_one, one_mul]
    rw [h3, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only
    have hhv : (h ^ ε)⁻¹ * (h ^ ε * v) = v := by field_simp [hhe_pos.ne']
    rw [hhv, ← mul_assoc, mul_comm ((h ^ ε : ℝ) : ℂ), mul_assoc ((g_m (E - h ^ ε * v) : ℂ)),
      ← Complex.ofReal_mul, inv_mul_cancel₀ hhe_pos.ne', Complex.ofReal_one, mul_one]
  rw [hch_v]
  -- Step 3: Subtract Taylor polynomial `P` of degree `K - 1`
  let P : ℝ → ℝ := fun v =>
    ∑ j ∈ Finset.range K, (iteratedDeriv j g_sm E / (Nat.factorial j : ℝ)) * (-h ^ ε * v) ^ j
  have hP_rew : (fun v : ℝ => (P v : ℂ) * hsKer v) =
      fun v => ∑ j ∈ Finset.range K,
        (((iteratedDeriv j g_sm E / (Nat.factorial j : ℝ)) * (-h ^ ε) ^ j : ℝ) : ℂ) *
          (((v ^ j : ℝ) : ℂ) * hsKer v) := by
    ext v; dsimp only [P]; rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow]; push_cast; ring
  have hterm_int : ∀ j ∈ Finset.range K,
      Integrable (fun v : ℝ => (((iteratedDeriv j g_sm E / (Nat.factorial j : ℝ)) * (-h ^ ε) ^ j : ℝ) : ℂ) *
        (((v ^ j : ℝ) : ℂ) * hsKer v)) volume := fun j _ => (hsKer_pow_integrable j).const_mul _
  have hP_int_eq : (∫ v : ℝ, (P v : ℂ) * hsKer v) = (g_m E : ℂ) := by
    rw [hP_rew, integral_finset_sum' hterm_int]
    have hsum_val : (∑ j ∈ Finset.range K,
          ∫ v : ℝ, (((iteratedDeriv j g_sm E / (Nat.factorial j : ℝ)) * (-h ^ ε) ^ j : ℝ) : ℂ) *
            (((v ^ j : ℝ) : ℂ) * hsKer v)) =
        ∑ j ∈ Finset.range K, if j = 0 then (g_sm E : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, hsKer_moment_eq j]
      cases j with
      | zero => simp [iteratedDeriv_zero]
      | succ l => simp
    rw [hsum_val, Finset.sum_ite_eq']
    have h0K : 0 ∈ Finset.range K := Finset.mem_range.mpr (by omega)
    simp [h0K, g_m, g_sm, hE_pos]
  have hP_int : Integrable (fun v : ℝ => (P v : ℂ) * hsKer v) volume := by
    rw [hP_rew]; exact integrable_finset_sum' hterm_int
  have hgm_v_int : Integrable (fun v : ℝ => (g_m (E - h ^ ε * v) : ℂ) * hsKer v) volume := by
    obtain ⟨C0, hC0, hker0⟩ := exists_hsKer_decay 0
    have h1 : Integrable (fun v : ℝ => g_m (E - h ^ ε * v)) volume :=
      (hgm_int.comp_sub_left E).comp_mul_left' hhe_pos.ne'
    refine (h1.norm.const_mul C0).mono'
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable h1.aestronglyMeasurable).mul
        hsKer_continuous.aestronglyMeasurable) (Eventually.of_forall fun v => ?_)
    rw [norm_mul, Complex.norm_real]
    have hbd0 : ‖hsKer v‖ ≤ C0 := by simpa [pow_zero, div_one] using hker0 v
    calc ‖g_m (E - h ^ ε * v)‖ * ‖hsKer v‖ ≤ ‖g_m (E - h ^ ε * v)‖ * C0 :=
          mul_le_mul_of_nonneg_left hbd0 (norm_nonneg _)
      _ = C0 * ‖g_m (E - h ^ ε * v)‖ := by ring
  rw [← hP_int_eq, ← integral_sub hgm_v_int hP_int]
  -- Step 4: Near/far majorant
  have hgm_v_norm_int : Integrable (fun v : ℝ => ‖g_m (E - h ^ ε * v)‖) volume :=
    ((hgm_int.comp_sub_left E).comp_mul_left' hhe_pos.ne').norm
  have hgm_v_norm_eval : (∫ v : ℝ, ‖g_m (E - h ^ ε * v)‖) = (h ^ ε)⁻¹ * I_gm := by
    have h1 := Measure.integral_comp_mul_left (fun w : ℝ => ‖g_m (E - w)‖) (h ^ ε)
    rw [abs_of_pos (inv_pos.mpr hhe_pos), smul_eq_mul] at h1
    have h2 := MeasureTheory.integral_sub_left_eq_self (fun u : ℝ => ‖g_m u‖) volume E
    rw [h1, h2]
  let c1 : ℝ := (M_all / (Nat.factorial (K - 1) : ℝ)) * (h ^ ε) ^ K
  let c2 : ℝ := C_far * (8 * h ^ ε) ^ (2 * K + 2)
  let c3 : ℝ := M_P * (8 : ℝ) ^ (2 * K) * C_far * (h ^ ε) ^ K
  have hdom1 : Integrable (fun v : ℝ => c1 * (|v| ^ K * ‖hsKer v‖)) volume := hker_K_int.const_mul c1
  have hdom2 : Integrable (fun v : ℝ => c2 * ‖g_m (E - h ^ ε * v)‖) volume := hgm_v_norm_int.const_mul c2
  have hdom3 : Integrable (fun v : ℝ => c3 * (1 + |v|) ^ (-(2 : ℝ))) volume := hinv2_int.const_mul c3
  have hdom_int : Integrable (fun v : ℝ => c1 * (|v| ^ K * ‖hsKer v‖) + c2 * ‖g_m (E - h ^ ε * v)‖ +
      c3 * (1 + |v|) ^ (-(2 : ℝ))) volume := (hdom1.add hdom2).add hdom3
  have hpt_bd : ∀ v : ℝ, ‖(g_m (E - h ^ ε * v) : ℂ) * hsKer v - (P v : ℂ) * hsKer v‖ ≤
      c1 * (|v| ^ K * ‖hsKer v‖) + c2 * ‖g_m (E - h ^ ε * v)‖ + c3 * (1 + |v|) ^ (-(2 : ℝ)) := fun v => by
    have hsub_mul : (g_m (E - h ^ ε * v) : ℂ) * hsKer v - (P v : ℂ) * hsKer v =
        ((g_m (E - h ^ ε * v) - P v : ℝ) : ℂ) * hsKer v := by push_cast; ring
    rw [hsub_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hnn1 : 0 ≤ c1 * (|v| ^ K * ‖hsKer v‖) := by dsimp only [c1]; positivity
    have hnn2 : 0 ≤ c2 * ‖g_m (E - h ^ ε * v)‖ := by dsimp only [c2]; positivity
    have hnn3 : 0 ≤ c3 * (1 + |v|) ^ (-(2 : ℝ)) := by dsimp only [c3]; positivity
    by_cases hnear : |h ^ ε * v| ≤ 1 / 8
    · -- Near region: apply `taylor_mean_remainder_bound` to `φ(u) = g_sm(E + u * δ)` on `Icc 0 1`!
      let δ : ℝ := -(h ^ ε * v)
      have hδ_abs : |δ| ≤ 1 / 8 := by dsimp only [δ]; rwa [abs_neg]
      have hline : ∀ u ∈ Icc (0 : ℝ) 1, E + u * δ ∈ Icc (1 / 8 : ℝ) 3 := fun u hu => by
        have h1 : |u * δ| ≤ 1 / 8 := by
          rw [abs_mul, abs_of_nonneg hu.1]
          calc u * |δ| ≤ 1 * (1 / 8) := mul_le_mul hu.2 hδ_abs (abs_nonneg _) zero_le_one
            _ = 1 / 8 := one_mul _
        have ha := abs_le.mp h1
        exact ⟨by linarith [hE.1], by linarith [hE.2]⟩
      have hu_pos : 0 < E - h ^ ε * v := by
        have := hline 1 ⟨zero_le_one, le_rfl⟩
        dsimp only [δ] at this; linarith [this.1]
      have hgm_eq : g_m (E - h ^ ε * v) = g_sm (E - h ^ ε * v) := by
        dsimp only [g_m, g_sm]; simp [hu_pos]
      rw [hgm_eq]
      let φ : ℝ → ℝ := fun u => g_sm (E + u * δ)
      have hφ_at : ∀ u ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ φ u := fun u hu =>
        (hg_sm_at (E + u * δ) (hline u hu)).comp u
          (contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const))
      have hφ_cd : ContDiffOn ℝ ((K - 1 : ℕ) + 1) φ (Icc (0 : ℝ) 1) :=
        fun u hu => ((hφ_at u hu).of_le (by simp)).contDiffWithinAt
      have hrem := taylor_mean_remainder_bound (f := φ) (a := (0 : ℝ)) (b := 1) (x := 1)
        (n := K - 1) (C := M_all * |δ| ^ K) hφ_cd ⟨zero_le_one, le_rfl⟩ (fun y hy => by
          rw [show K - 1 + 1 = K by omega,
            iteratedDerivWithin_eq_iteratedDeriv_Icc zero_lt_one hφ_at K y hy,
            iteratedDeriv_comp_affine isOpen_Ioi hg_sm_cd E δ K y (show (0 : ℝ) < E + y * δ by linarith [(hline y hy).1]),
            Real.norm_eq_abs, abs_mul, abs_pow]
          have hbd := hMall_bd ⟨K, Nat.lt_succ_self K⟩ (E + y * δ) (hline y hy)
          calc |δ| ^ K * |iteratedDeriv K g_sm (E + y * δ)|
              ≤ |δ| ^ K * M_all := mul_le_mul_of_nonneg_left hbd (by positivity)
            _ = M_all * |δ| ^ K := by ring)
      have hP_eq : taylorWithinEval φ (K - 1) (Icc (0 : ℝ) 1) 0 1 = P v := by
        rw [taylor_within_apply]
        dsimp only [P]
        rw [show K - 1 + 1 = K by omega]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [iteratedDerivWithin_eq_iteratedDeriv_Icc zero_lt_one hφ_at j 0 ⟨le_rfl, zero_le_one⟩,
          iteratedDeriv_comp_affine isOpen_Ioi hg_sm_cd E δ j 0 (show (0 : ℝ) < E + 0 * δ by linarith [hE.1])]
        simp only [sub_zero, one_pow, smul_eq_mul, zero_mul, add_zero]
        dsimp only [δ]; ring
      have hφ1 : φ 1 = g_sm (E - h ^ ε * v) := by dsimp only [φ, δ]; ring_nf
      rw [hφ1, hP_eq, show K - 1 + 1 = K by omega, sub_zero, one_pow, mul_one, Real.norm_eq_abs] at hrem
      have hδ_pow : |δ| ^ K = (h ^ ε) ^ K * |v| ^ K := by
        dsimp only [δ]; rw [abs_neg, abs_mul, abs_of_pos hhe_pos, mul_pow]
      rw [hδ_pow] at hrem
      have hmul_le : |g_sm (E - h ^ ε * v) - P v| * ‖hsKer v‖ ≤ c1 * (|v| ^ K * ‖hsKer v‖) := by
        have h1 := mul_le_mul_of_nonneg_right hrem (norm_nonneg (hsKer v))
        exact h1.trans_eq (by dsimp only [c1]; ring)
      have hnn2' : 0 ≤ c2 * ‖g_sm (E - h ^ ε * v)‖ := by dsimp only [c2]; positivity
      linarith [hmul_le, hnn2', hnn3]
    · -- Far region `|h^ε v| > 1/8`
      push Not at hnear
      have h1v_ge : (8 * h ^ ε)⁻¹ ≤ 1 + |v| := by
        have hv_gt : (8 * h ^ ε)⁻¹ < |v| := by
          rw [abs_mul, abs_of_pos hhe_pos] at hnear
          rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
          linarith
        linarith
      have hker_v := hker_far v
      have hterm1 : |g_m (E - h ^ ε * v)| * ‖hsKer v‖ ≤ c2 * ‖g_m (E - h ^ ε * v)‖ := by
        have hdec_v : ‖hsKer v‖ ≤ c2 := by
          refine hker_v.trans ?_
          dsimp only [c2]; rw [div_eq_mul_inv]
          refine mul_le_mul_of_nonneg_left ?_ hCfar_pos.le
          have hpow_ge : ((8 * h ^ ε)⁻¹) ^ (2 * K + 2) ≤ (1 + |v|) ^ (2 * K + 2) :=
            pow_le_pow_left₀ (by positivity) h1v_ge _
          rw [inv_pow] at hpow_ge
          exact (inv_anti₀ (by positivity) hpow_ge).trans_eq (inv_inv _)
        rw [Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right hdec_v (abs_nonneg _)
      have hterm2 : |P v| * ‖hsKer v‖ ≤ c3 * (1 + |v|) ^ (-(2 : ℝ)) := by
        have hPv_le : |P v| ≤ M_P * (8 * (1 + |v|)) ^ K := by
          dsimp only [P]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hsum_le : (∑ j ∈ Finset.range K, |(iteratedDeriv j g_sm E / (Nat.factorial j : ℝ)) * (-h ^ ε * v) ^ j|) ≤
              ∑ j ∈ Finset.range K, (M_all / (Nat.factorial j : ℝ)) * (8 * (1 + |v|)) ^ K := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hj_lt : j < K + 1 := Nat.lt_succ_of_lt (Finset.mem_range.mp hj)
            rw [abs_mul, abs_div, abs_of_nonneg (a := (Nat.factorial j : ℝ)) (Nat.cast_nonneg _),
              abs_pow, abs_mul, abs_neg, abs_of_pos hhe_pos]
            have hm_j : |iteratedDeriv j g_sm E| ≤ M_all :=
              hMall_bd ⟨j, hj_lt⟩ E ⟨by linarith [hE.1], by linarith [hE.2]⟩
            have hpow_j : (h ^ ε * |v|) ^ j ≤ (8 * (1 + |v|)) ^ K := by
              have h1 : h ^ ε * |v| ≤ 8 * (1 + |v|) := by
                have := mul_le_mul_of_nonneg_right hhe_le1 (abs_nonneg v)
                linarith [abs_nonneg v]
              calc (h ^ ε * |v|) ^ j ≤ (8 * (1 + |v|)) ^ j := pow_le_pow_left₀ (by positivity) h1 j
                _ ≤ (8 * (1 + |v|)) ^ K := pow_le_pow_right₀ (by linarith [abs_nonneg v]) (Nat.le_of_lt (Finset.mem_range.mp hj))
            exact mul_le_mul (div_le_div_of_nonneg_right hm_j (Nat.cast_nonneg _)) hpow_j (by positivity) (by positivity)
          refine hsum_le.trans ?_
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (by dsimp only [M_P]; linarith) (by positivity)
        have hker_split : (1 + |v|) ^ K * ‖hsKer v‖ ≤ C_far * (8 * h ^ ε) ^ K * (1 + |v|) ^ (-(2 : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_left hker_v (pow_nonneg (by positivity : (0 : ℝ) ≤ 1 + |v|) K)
          have hpow_eq : (1 + |v|) ^ K * (C_far / (1 + |v|) ^ (2 * K + 2)) =
              C_far * ((1 + |v|) ^ K)⁻¹ * (1 + |v|) ^ (-(2 : ℝ)) := by
            have h2k : (1 + |v|) ^ (2 * K + 2) = (1 + |v|) ^ K * (1 + |v|) ^ K * (1 + |v|) ^ 2 := by
              rw [show 2 * K + 2 = (K + K) + 2 by omega, pow_add, pow_add]
            rw [h2k, Real.rpow_neg (by positivity), Real.rpow_two]
            have hpos : (1 + |v|) ^ K ≠ 0 := (pow_pos (by positivity) K).ne'
            have hpos2 : (1 + |v|) ^ 2 ≠ 0 := (pow_pos (by positivity) 2).ne'
            field_simp [hpos, hpos2]
          rw [hpow_eq] at h1
          refine h1.trans ?_
          have hinvK : ((1 + |v|) ^ K)⁻¹ ≤ (8 * h ^ ε) ^ K := by
            have hpow_ge : ((8 * h ^ ε)⁻¹) ^ K ≤ (1 + |v|) ^ K := pow_le_pow_left₀ (by positivity) h1v_ge K
            rw [inv_pow] at hpow_ge
            exact (inv_anti₀ (by positivity) hpow_ge).trans_eq (inv_inv _)
          gcongr
        calc |P v| * ‖hsKer v‖
            ≤ (M_P * (8 * (1 + |v|)) ^ K) * ‖hsKer v‖ := mul_le_mul_of_nonneg_right hPv_le (norm_nonneg _)
          _ = M_P * (8 : ℝ) ^ K * ((1 + |v|) ^ K * ‖hsKer v‖) := by rw [mul_pow]; ring
          _ ≤ M_P * (8 : ℝ) ^ K * (C_far * (8 * h ^ ε) ^ K * (1 + |v|) ^ (-(2 : ℝ))) :=
              mul_le_mul_of_nonneg_left hker_split (by positivity)
          _ = c3 * (1 + |v|) ^ (-(2 : ℝ)) := by
              dsimp only [c3]; rw [mul_pow, show 2 * K = K + K by omega, pow_add]; ring
      have htri : |g_m (E - h ^ ε * v) - P v| * ‖hsKer v‖ ≤
          |g_m (E - h ^ ε * v)| * ‖hsKer v‖ + |P v| * ‖hsKer v‖ := by
        have := abs_sub (g_m (E - h ^ ε * v)) (P v)
        nlinarith [norm_nonneg (hsKer v)]
      linarith
  have hint_norm : Integrable (fun v : ℝ => ‖(g_m (E - h ^ ε * v) : ℂ) * hsKer v - (P v : ℂ) * hsKer v‖) volume :=
    (hgm_v_int.sub hP_int).norm
  have hle_int := (norm_integral_le_integral_norm _).trans (integral_mono hint_norm hdom_int hpt_bd)
  have heval_dom : (∫ v : ℝ, (c1 * (|v| ^ K * ‖hsKer v‖) + c2 * ‖g_m (E - h ^ ε * v)‖ +
      c3 * (1 + |v|) ^ (-(2 : ℝ)))) =
      (M_all / (Nat.factorial (K - 1) : ℝ) * I_K) * (h ^ ε) ^ K +
      (C_far * (8 : ℝ) ^ (2 * K + 2) * I_gm) * (h ^ ε) ^ (2 * K + 1) +
      (M_P * (8 : ℝ) ^ (2 * K) * C_far * I_inv2) * (h ^ ε) ^ K := by
    have hdom12 : Integrable (fun v : ℝ => c1 * (|v| ^ K * ‖hsKer v‖) + c2 * ‖g_m (E - h ^ ε * v)‖) volume :=
      hdom1.add hdom2
    rw [integral_add hdom12 hdom3, integral_add hdom1 hdom2,
      integral_const_mul, integral_const_mul, integral_const_mul, hgm_v_norm_eval]
    dsimp only [c1, c2, c3, I_K, I_inv2]
    have hpow2K : (8 * h ^ ε) ^ (2 * K + 2) * (h ^ ε)⁻¹ = (8 : ℝ) ^ (2 * K + 2) * (h ^ ε) ^ (2 * K + 1) := by
      rw [mul_pow, mul_assoc, pow_succ (h ^ ε), mul_assoc, mul_inv_cancel₀ hhe_pos.ne', mul_one]
    calc M_all / (Nat.factorial (K - 1) : ℝ) * (h ^ ε) ^ K * I_K +
          C_far * (8 * h ^ ε) ^ (2 * K + 2) * ((h ^ ε)⁻¹ * I_gm) +
          M_P * (8 : ℝ) ^ (2 * K) * C_far * (h ^ ε) ^ K * I_inv2
        = (M_all / (Nat.factorial (K - 1) : ℝ) * I_K) * (h ^ ε) ^ K +
          C_far * ((8 * h ^ ε) ^ (2 * K + 2) * (h ^ ε)⁻¹) * I_gm +
          (M_P * (8 : ℝ) ^ (2 * K) * C_far * I_inv2) * (h ^ ε) ^ K := by ring
      _ = _ := by rw [hpow2K]; ring
  rw [heval_dom] at hle_int
  have hK_le : (h ^ ε) ^ K ≤ h ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast (h ^ ε) K, ← Real.rpow_mul hh.le]
    exact Real.rpow_le_rpow_of_exponent_ge hh hh1 (by linarith [mul_comm ε (K : ℝ), hK_eps])
  have h2K_le : (h ^ ε) ^ (2 * K + 1) ≤ h ^ (3 / 2 : ℝ) :=
    (pow_le_pow_of_le_one hhe_pos.le hhe_le1 (by omega : K ≤ 2 * K + 1)).trans hK_le
  refine hle_int.trans ?_
  calc (M_all / (Nat.factorial (K - 1) : ℝ) * I_K) * (h ^ ε) ^ K +
        (C_far * (8 : ℝ) ^ (2 * K + 2) * I_gm) * (h ^ ε) ^ (2 * K + 1) +
        (M_P * (8 : ℝ) ^ (2 * K) * C_far * I_inv2) * (h ^ ε) ^ K
      ≤ (M_all / (Nat.factorial (K - 1) : ℝ) * I_K) * h ^ (3 / 2 : ℝ) +
        (C_far * (8 : ℝ) ^ (2 * K + 2) * I_gm) * h ^ (3 / 2 : ℝ) +
        (M_P * (8 : ℝ) ^ (2 * K) * C_far * I_inv2) * h ^ (3 / 2 : ℝ) := by gcongr
    _ ≤ C_conv * h ^ (3 / 2 : ℝ) := by dsimp only [C_conv]; nlinarith [Real.rpow_pos_of_pos hh (3 / 2 : ℝ)]

/-- Term B: quadratic error from replacing `dampedWin s₀ h (h * s)` by `1` on `|s| ≤ h^{-ε}`. -/
private theorem shortTime_dampedWin_rem_bound (m : ℕ)
    {s₀ ε : ℝ} (hs₀ : 0 < s₀) (hε : 0 < ε) (hε_le : 3 * ε ≤ 1 / 2) :
    ∃ C_dw_tot > 0, ∀ {h E : ℝ}, 0 < h → h ≤ 1 →
      ‖(2 * Real.pi : ℂ)⁻¹ *
          ∫ s : ℝ, Complex.exp (Complex.I * ((s * E : ℝ) : ℂ)) *
            ((hsCutoff (h ^ ε * s) : ℝ) : ℂ) * (dampedWin s₀ h (h * s) - 1) *
            (1 + Complex.I * (s : ℂ)) ^ (-((m : ℕ) : ℂ) / 2)‖ ≤
        C_dw_tot * h ^ (3 / 2 : ℝ) := by
  obtain ⟨C_dw, hCdw_pos, hdw_bd⟩ := dampedWin_sub_one_bound hs₀
  refine ⟨8 * C_dw + 1, by positivity, fun {h E} hh hh1 => ?_⟩
  have hhe_pos : 0 < h ^ ε := Real.rpow_pos_of_pos hh ε
  have hhe_le1 : h ^ ε ≤ 1 := Real.rpow_le_one hh.le hh1 hε.le
  let R_s : ℝ := (h ^ ε)⁻¹
  have hRs_pos : 0 < R_s := inv_pos.mpr hhe_pos
  have hRs_ge1 : 1 ≤ R_s := (one_le_inv₀ hhe_pos).mpr hhe_le1
  have hpt_b : ∀ s : ℝ,
      ‖Complex.exp (Complex.I * ((s * E : ℝ) : ℂ)) *
        ((hsCutoff (h ^ ε * s) : ℝ) : ℂ) * (dampedWin s₀ h (h * s) - 1) *
        (1 + Complex.I * (s : ℂ)) ^ (-((m : ℕ) : ℂ) / 2)‖ ≤
      (Icc (-R_s) R_s).indicator (fun _ => 3 * C_dw * h ^ 2 * R_s ^ 2) s := fun s => by
    by_cases hs_mem : s ∈ Icc (-R_s) R_s
    · rw [indicator_of_mem hs_mem]
      have hs_abs : |s| ≤ R_s := abs_le.mpr hs_mem
      rw [norm_mul, norm_mul, norm_mul,
        show Complex.I * ((s * E : ℝ) : ℂ) = ((s * E : ℝ) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (hsCutoff_nonneg _)]
      have hpow_le1 : ‖(1 + Complex.I * (s : ℂ)) ^ (-((m : ℕ) : ℂ) / 2)‖ ≤ 1 := by
        have hne : (1 + Complex.I * (s : ℂ)) ≠ 0 := by
          intro hz; have := congrArg Complex.re hz; simp at this
        rw [Complex.norm_cpow_of_ne_zero hne]
        have hre_exp : (-((m : ℕ) : ℂ) / 2).re = -(m : ℝ) / 2 := by simp
        have him_exp : (-((m : ℕ) : ℂ) / 2).im = 0 := by simp
        rw [hre_exp, him_exp, mul_zero, Real.exp_zero, div_one]
        have hnorm_ge1 : 1 ≤ ‖1 + Complex.I * (s : ℂ)‖ := by
          have := Complex.re_le_norm (1 + Complex.I * (s : ℂ))
          simpa using this
        exact Real.rpow_le_one_of_one_le_of_nonpos hnorm_ge1 (by
          have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; linarith)
      have hdw_s : ‖dampedWin s₀ h (h * s) - 1‖ ≤ 3 * C_dw * h ^ 2 * R_s ^ 2 := by
        refine (hdw_bd hh hh1 (h * s)).trans ?_
        rw [mul_pow, abs_mul, abs_of_pos hh]
        have h1 : h ^ 2 * s ^ 2 ≤ h ^ 2 * R_s ^ 2 :=
          mul_le_mul_of_nonneg_left (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg s) hs_abs 2) (sq_nonneg h)
        have h2 : h * (h * |s|) ≤ h ^ 2 * R_s ^ 2 := by
          have : |s| ≤ R_s ^ 2 := hs_abs.trans (by nlinarith [hRs_ge1])
          calc h * (h * |s|) = h ^ 2 * |s| := by ring
            _ ≤ h ^ 2 * R_s ^ 2 := mul_le_mul_of_nonneg_left this (sq_nonneg h)
        have h3 : h ^ 2 ≤ h ^ 2 * R_s ^ 2 := le_mul_of_one_le_right (sq_nonneg h) (by nlinarith [hRs_ge1])
        nlinarith [hCdw_pos]
      calc hsCutoff (h ^ ε * s) * ‖dampedWin s₀ h (h * s) - 1‖ * ‖(1 + Complex.I * (s : ℂ)) ^ (-((m : ℕ) : ℂ) / 2)‖
          ≤ 1 * (3 * C_dw * h ^ 2 * R_s ^ 2) * 1 := by
            refine mul_le_mul (mul_le_mul (hsCutoff_le_one _) hdw_s (norm_nonneg _) zero_le_one)
              hpow_le1 (norm_nonneg _) (by positivity)
        _ = 3 * C_dw * h ^ 2 * R_s ^ 2 := by ring
    · rw [indicator_of_notMem hs_mem]
      have hge : 1 ≤ |h ^ ε * s| := by
        rw [abs_mul, abs_of_pos hhe_pos]
        rw [mem_Icc, not_and_or, not_le, not_le] at hs_mem
        rcases hs_mem with h1 | h2
        · rw [abs_of_neg (by linarith)]; dsimp only [R_s] at h1
          have : (h ^ ε)⁻¹ < -s := by linarith
          calc (1 : ℝ) = h ^ ε * (h ^ ε)⁻¹ := (mul_inv_cancel₀ hhe_pos.ne').symm
            _ ≤ h ^ ε * (-s) := mul_le_mul_of_nonneg_left this.le hhe_pos.le
        · rw [abs_of_pos (by linarith)]; dsimp only [R_s] at h2
          calc (1 : ℝ) = h ^ ε * (h ^ ε)⁻¹ := (mul_inv_cancel₀ hhe_pos.ne').symm
            _ ≤ h ^ ε * s := mul_le_mul_of_nonneg_left h2.le hhe_pos.le
      rw [hsCutoff_eq_zero_of_abs_ge hge, Complex.ofReal_zero, mul_zero, zero_mul, zero_mul, norm_zero]
  have hdom_b : Integrable ((Icc (-R_s) R_s).indicator (fun _ : ℝ => 3 * C_dw * h ^ 2 * R_s ^ 2)) volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hint_b : Integrable (fun s : ℝ => ‖Complex.exp (Complex.I * ((s * E : ℝ) : ℂ)) *
      ((hsCutoff (h ^ ε * s) : ℝ) : ℂ) * (dampedWin s₀ h (h * s) - 1) *
      (1 + Complex.I * (s : ℂ)) ^ (-((m : ℕ) : ℂ) / 2)‖) volume := by
    refine hdom_b.mono' ?_ (Eventually.of_forall fun s => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt_b s)
    exact ((((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_id.mul continuous_const)))).mul
      (Complex.continuous_ofReal.comp (hsCutoff_contDiff.continuous.comp (continuous_const.mul continuous_id)))).mul
      continuous_dampedWin_sub_one).mul (continuous_one_add_I_mul_cpow m)).norm.aestronglyMeasurable
  rw [norm_mul, norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  have h2pi : (2 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  have hint_le : ‖∫ s : ℝ, Complex.exp (Complex.I * ((s * E : ℝ) : ℂ)) *
      ((hsCutoff (h ^ ε * s) : ℝ) : ℂ) * (dampedWin s₀ h (h * s) - 1) *
      (1 + Complex.I * (s : ℂ)) ^ (-((m : ℕ) : ℂ) / 2)‖ ≤
      6 * C_dw * h ^ (2 - 3 * ε) := by
    refine (norm_integral_le_integral_norm _).trans ((integral_mono hint_b hdom_b hpt_b).trans ?_)
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
    have hpow_eq : (R_s - -R_s) * (3 * C_dw * h ^ 2 * R_s ^ 2) = 6 * C_dw * h ^ (2 - 3 * ε) := by
      dsimp only [R_s]
      have hR3 : (h ^ ε)⁻¹ * (h ^ ε)⁻¹ ^ 2 = h ^ (-3 * ε) := by
        rw [← pow_succ', inv_pow, ← Real.rpow_natCast (h ^ ε) 3, ← Real.rpow_mul hh.le,
          ← Real.rpow_neg hh.le]; congr 1; push_cast; ring
      calc ((h ^ ε)⁻¹ - -(h ^ ε)⁻¹) * (3 * C_dw * h ^ 2 * (h ^ ε)⁻¹ ^ 2)
          = 6 * C_dw * (h ^ (2 : ℝ) * ((h ^ ε)⁻¹ * (h ^ ε)⁻¹ ^ 2)) := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
        _ = 6 * C_dw * (h ^ (2 : ℝ) * h ^ (-3 * ε)) := by rw [hR3]
        _ = 6 * C_dw * h ^ (2 - 3 * ε) := by rw [← Real.rpow_add hh]; congr 2; ring
    exact hpow_eq.le
  have hpow_32 : h ^ (2 - 3 * ε) ≤ h ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hh hh1 (by linarith)
  calc (2 * Real.pi)⁻¹ * ‖∫ s : ℝ, _‖
      ≤ 1 * (6 * C_dw * h ^ (2 - 3 * ε)) := mul_le_mul h2pi hint_le (norm_nonneg _) zero_le_one
    _ ≤ 6 * C_dw * h ^ (3 / 2 : ℝ) := by rw [one_mul]; gcongr
    _ ≤ (8 * C_dw + 1) * h ^ (3 / 2 : ℝ) := by nlinarith [Real.rpow_pos_of_pos hh (3 / 2 : ℝ)]

/-! ## Section 5: Main Short-Time Model Integral Theorem -/

/-- Exact Fubini evaluation of
`(2π)⁻¹ ∫ exp(i t E / h) hsCutoff(t / h^{1-ε}) dampedWin(s₀, h, t) (4π(h² + i t h))^{-m/2} dt`
up to `O(h^{5/2 - m})` uniformly for `E ∈ [1/4, 2]` and `0 < h ≤ 1`. -/
theorem shortTime_model_integral_approx (m : ℕ) (hm : 1 ≤ m)
    {s₀ ε : ℝ} (hs₀ : 0 < s₀) (hε : 0 < ε) (hε_le : 3 * ε ≤ 1 / 2) :
    ∃ C > 0, ∀ {h E : ℝ}, 0 < h → h ≤ 1 → E ∈ Icc (1 / 4 : ℝ) 2 →
      ‖(2 * Real.pi : ℂ)⁻¹ *
          (∫ t : ℝ, Complex.exp (Complex.I * ((t * E / h : ℝ) : ℂ)) *
            ((hsCutoff (t / h ^ (1 - ε)) : ℝ) : ℂ) * dampedWin s₀ h t *
            (4 * (Real.pi : ℂ) * (((h ^ 2 : ℝ) : ℂ) + Complex.I * ((t * h : ℝ) : ℂ))) ^ (-((m : ℕ) : ℂ) / 2)) -
        (((4 * Real.pi) ^ (-(m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2) *
          Real.exp (-E) * E ^ ((m : ℝ) / 2 - 1) * h ^ (1 - (m : ℝ)) : ℝ) : ℂ)‖ ≤
        C * h ^ ((5 / 2 : ℝ) - (m : ℝ)) := by
  obtain ⟨C_conv, hCconv_pos, hconv⟩ := shortTime_fubini_conv_approx m hm hε
  obtain ⟨C_dw_tot, hCdw_pos, hdw⟩ := shortTime_dampedWin_rem_bound m hs₀ hε hε_le
  let P4 : ℝ := (4 * Real.pi) ^ (-(m : ℝ) / 2)
  have hP4_pos : 0 < P4 := by dsimp only [P4]; positivity
  refine ⟨P4 * (C_conv + C_dw_tot) + 1, by positivity, fun {h E} hh hh1 hE => ?_⟩
  have hhe_pos : 0 < h ^ ε := Real.rpow_pos_of_pos hh ε
  -- Change of variables `t = h * s`
  have hchg : (∫ t : ℝ, Complex.exp (Complex.I * ((t * E / h : ℝ) : ℂ)) *
        ((hsCutoff (t / h ^ (1 - ε)) : ℝ) : ℂ) * dampedWin s₀ h t *
        (4 * (Real.pi : ℂ) * (((h ^ 2 : ℝ) : ℂ) + Complex.I * ((t * h : ℝ) : ℂ))) ^ (-((m : ℕ) : ℂ) / 2)) =
      (((P4 * h ^ (1 - (m : ℝ)) : ℝ) : ℂ)) *
        ∫ s : ℝ, Complex.exp (Complex.I * ((s * E : ℝ) : ℂ)) *
          ((hsCutoff (h ^ ε * s) : ℝ) : ℂ) * dampedWin s₀ h (h * s) *
          (1 + Complex.I * (s : ℂ)) ^ (-((m : ℕ) : ℂ) / 2) := by
    have hcomp := Measure.integral_comp_mul_left
      (fun t : ℝ => Complex.exp (Complex.I * ((t * E / h : ℝ) : ℂ)) *
        ((hsCutoff (t / h ^ (1 - ε)) : ℝ) : ℂ) * dampedWin s₀ h t *
        (4 * (Real.pi : ℂ) * (((h ^ 2 : ℝ) : ℂ) + Complex.I * ((t * h : ℝ) : ℂ))) ^ (-((m : ℕ) : ℂ) / 2)) h
    rw [abs_of_pos (inv_pos.mpr hh), Complex.real_smul] at hcomp
    have hinv : (∫ t : ℝ, Complex.exp (Complex.I * ((t * E / h : ℝ) : ℂ)) *
          ((hsCutoff (t / h ^ (1 - ε)) : ℝ) : ℂ) * dampedWin s₀ h t *
          (4 * (Real.pi : ℂ) * (((h ^ 2 : ℝ) : ℂ) + Complex.I * ((t * h : ℝ) : ℂ))) ^ (-((m : ℕ) : ℂ) / 2)) =
        (h : ℂ) * ∫ s : ℝ, Complex.exp (Complex.I * (((h * s) * E / h : ℝ) : ℂ)) *
          ((hsCutoff ((h * s) / h ^ (1 - ε)) : ℝ) : ℂ) * dampedWin s₀ h (h * s) *
          (4 * (Real.pi : ℂ) * (((h ^ 2 : ℝ) : ℂ) + Complex.I * (((h * s) * h : ℝ) : ℂ))) ^ (-((m : ℕ) : ℂ) / 2) := by
      rw [hcomp, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hh.ne', Complex.ofReal_one, one_mul]
    rw [hinv, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    dsimp only
    have harg1 : (h * s) * E / h = s * E := by field_simp [hh.ne']
    have harg2 : (h * s) / h ^ (1 - ε) = h ^ ε * s := by
      have hdiv : h / h ^ (1 - ε) = h ^ ε := by
        calc h / h ^ (1 - ε) = h ^ (1 : ℝ) * h ^ (-(1 - ε)) := by
              rw [div_eq_mul_inv, Real.rpow_one, Real.rpow_neg hh.le]
          _ = h ^ (1 + -(1 - ε)) := (Real.rpow_add hh 1 (-(1 - ε))).symm
          _ = h ^ ε := by congr 1; ring
      rw [mul_div_right_comm, hdiv]
    have harg3 : 4 * (Real.pi : ℂ) * (((h ^ 2 : ℝ) : ℂ) + Complex.I * (((h * s) * h : ℝ) : ℂ)) =
        ((4 * Real.pi * h ^ 2 : ℝ) : ℂ) * (1 + Complex.I * (s : ℂ)) := by push_cast; ring
    have hcpow : (((4 * Real.pi * h ^ 2 : ℝ) : ℂ) * (1 + Complex.I * (s : ℂ))) ^ (-((m : ℕ) : ℂ) / 2) =
        (((P4 * h ^ (-(m : ℝ)) : ℝ) : ℂ)) * (1 + Complex.I * (s : ℂ)) ^ (-((m : ℕ) : ℂ) / 2) := by
      rw [Complex.ofReal_mul_cpow (by positivity : (0 : ℝ) ≤ 4 * Real.pi * h ^ 2)]
      congr 1
      have h4pih : (4 * Real.pi * h ^ 2) ^ (-(m : ℝ) / 2) = P4 * h ^ (-(m : ℝ)) := by
        dsimp only [P4]
        rw [Real.mul_rpow (by positivity) (sq_nonneg h), ← Real.rpow_natCast h 2, ← Real.rpow_mul hh.le]
        congr 2; push_cast; ring
      rw [show (-((m : ℕ) : ℂ) / 2) = (((-(m : ℝ) / 2 : ℝ) : ℂ)) by push_cast; ring,
        ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 4 * Real.pi * h ^ 2), h4pih]
    have hh_comb : (h : ℂ) * (((P4 * h ^ (-(m : ℝ)) : ℝ) : ℂ)) = (((P4 * h ^ (1 - (m : ℝ)) : ℝ) : ℂ)) := by
      rw [← Complex.ofReal_mul]; congr 1
      calc h * (P4 * h ^ (-(m : ℝ))) = P4 * (h ^ (1 : ℝ) * h ^ (-(m : ℝ))) := by rw [Real.rpow_one]; ring
        _ = P4 * h ^ (1 - (m : ℝ)) := by rw [← Real.rpow_add hh, ← sub_eq_add_neg]
    rw [harg1, harg2, harg3, hcpow]
    calc (h : ℂ) * (Complex.exp (Complex.I * ((s * E : ℝ) : ℂ)) * ((hsCutoff (h ^ ε * s) : ℝ) : ℂ) *
            dampedWin s₀ h (h * s) *
            ((((P4 * h ^ (-(m : ℝ)) : ℝ) : ℂ)) * (1 + Complex.I * (s : ℂ)) ^ (-((m : ℕ) : ℂ) / 2)))
        = ((h : ℂ) * (((P4 * h ^ (-(m : ℝ)) : ℝ) : ℂ))) *
            (Complex.exp (Complex.I * ((s * E : ℝ) : ℂ)) * ((hsCutoff (h ^ ε * s) : ℝ) : ℂ) *
              dampedWin s₀ h (h * s) * (1 + Complex.I * (s : ℂ)) ^ (-((m : ℕ) : ℂ) / 2)) := by ring
      _ = _ := by rw [hh_comb]
  -- Split `dampedWin = 1 + (dampedWin - 1)`
  have hcs_s : HasCompactSupport (fun s : ℝ => hsCutoff (h ^ ε * s)) :=
    hsCutoff_hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft₀ (h ^ ε) hhe_pos.ne')
  have hi_a : Integrable (fun s : ℝ => Complex.exp (Complex.I * ((s * E : ℝ) : ℂ)) *
      ((hsCutoff (h ^ ε * s) : ℝ) : ℂ) * (1 + Complex.I * (s : ℂ)) ^ (-((m : ℕ) : ℂ) / 2)) volume := by
    have hc : Continuous (fun s : ℝ => Complex.exp (Complex.I * ((s * E : ℝ) : ℂ)) *
        ((hsCutoff (h ^ ε * s) : ℝ) : ℂ) * (1 + Complex.I * (s : ℂ)) ^ (-((m : ℕ) : ℂ) / 2)) :=
      ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.mul continuous_const)))).mul
        (Complex.continuous_ofReal.comp (hsCutoff_contDiff.continuous.comp (continuous_const.mul continuous_id)))).mul
        (continuous_one_add_I_mul_cpow m)
    exact hc.integrable_of_hasCompactSupport ((hcs_s.comp_left Complex.ofReal_zero).mul_left.mul_right)
  have hi_b : Integrable (fun s : ℝ => Complex.exp (Complex.I * ((s * E : ℝ) : ℂ)) *
      ((hsCutoff (h ^ ε * s) : ℝ) : ℂ) * (dampedWin s₀ h (h * s) - 1) *
      (1 + Complex.I * (s : ℂ)) ^ (-((m : ℕ) : ℂ) / 2)) volume := by
    have hc : Continuous (fun s : ℝ => Complex.exp (Complex.I * ((s * E : ℝ) : ℂ)) *
        ((hsCutoff (h ^ ε * s) : ℝ) : ℂ) * (dampedWin s₀ h (h * s) - 1) *
        (1 + Complex.I * (s : ℂ)) ^ (-((m : ℕ) : ℂ) / 2)) :=
      (((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.mul continuous_const)))).mul
        (Complex.continuous_ofReal.comp (hsCutoff_contDiff.continuous.comp (continuous_const.mul continuous_id)))).mul
        continuous_dampedWin_sub_one).mul (continuous_one_add_I_mul_cpow m)
    exact hc.integrable_of_hasCompactSupport (((hcs_s.comp_left Complex.ofReal_zero).mul_left.mul_right).mul_right)
  have hsplit : (∫ s : ℝ, Complex.exp (Complex.I * ((s * E : ℝ) : ℂ)) *
        ((hsCutoff (h ^ ε * s) : ℝ) : ℂ) * dampedWin s₀ h (h * s) *
        (1 + Complex.I * (s : ℂ)) ^ (-((m : ℕ) : ℂ) / 2)) =
      (∫ s : ℝ, Complex.exp (Complex.I * ((s * E : ℝ) : ℂ)) *
        ((hsCutoff (h ^ ε * s) : ℝ) : ℂ) * (1 + Complex.I * (s : ℂ)) ^ (-((m : ℕ) : ℂ) / 2)) +
      (∫ s : ℝ, Complex.exp (Complex.I * ((s * E : ℝ) : ℂ)) *
        ((hsCutoff (h ^ ε * s) : ℝ) : ℂ) * (dampedWin s₀ h (h * s) - 1) *
        (1 + Complex.I * (s : ℂ)) ^ (-((m : ℕ) : ℂ) / 2)) := by
    rw [← integral_add hi_a hi_b]; congr 1; ext s; ring
  let targetE : ℝ := (Real.Gamma ((m : ℝ) / 2))⁻¹ * Real.exp (-E) * E ^ ((m : ℝ) / 2 - 1)
  have htarget_eq : (((4 * Real.pi) ^ (-(m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2) *
      Real.exp (-E) * E ^ ((m : ℝ) / 2 - 1) * h ^ (1 - (m : ℝ)) : ℝ) : ℂ) =
      (((P4 * h ^ (1 - (m : ℝ)) : ℝ) : ℂ)) * (targetE : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1; dsimp only [P4, targetE]; ring
  let Z : ℂ :=
    ((2 * Real.pi : ℂ)⁻¹ *
      (∫ s : ℝ, Complex.exp (Complex.I * ((s * E : ℝ) : ℂ)) *
        ((hsCutoff (h ^ ε * s) : ℝ) : ℂ) * (1 + Complex.I * (s : ℂ)) ^ (-((m : ℕ) : ℂ) / 2)) -
      (targetE : ℂ)) +
    (2 * Real.pi : ℂ)⁻¹ *
      (∫ s : ℝ, Complex.exp (Complex.I * ((s * E : ℝ) : ℂ)) *
        ((hsCutoff (h ^ ε * s) : ℝ) : ℂ) * (dampedWin s₀ h (h * s) - 1) *
        (1 + Complex.I * (s : ℂ)) ^ (-((m : ℕ) : ℂ) / 2))
  have hfactor : (2 * Real.pi : ℂ)⁻¹ *
        (∫ t : ℝ, Complex.exp (Complex.I * ((t * E / h : ℝ) : ℂ)) *
          ((hsCutoff (t / h ^ (1 - ε)) : ℝ) : ℂ) * dampedWin s₀ h t *
          (4 * (Real.pi : ℂ) * (((h ^ 2 : ℝ) : ℂ) + Complex.I * ((t * h : ℝ) : ℂ))) ^ (-((m : ℕ) : ℂ) / 2)) -
        (((4 * Real.pi) ^ (-(m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2) *
          Real.exp (-E) * E ^ ((m : ℝ) / 2 - 1) * h ^ (1 - (m : ℝ)) : ℝ) : ℂ) =
      (((P4 * h ^ (1 - (m : ℝ)) : ℝ) : ℂ)) * Z := by
    dsimp only [Z]; rw [hchg, hsplit, htarget_eq]; ring
  rw [hfactor, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hsum : ‖Z‖ ≤ C_conv * h ^ (3 / 2 : ℝ) + C_dw_tot * h ^ (3 / 2 : ℝ) :=
    (norm_add_le _ _).trans (add_le_add (hconv hh hh1 hE) (hdw hh hh1))
  have hpow_add : h ^ (1 - (m : ℝ)) * h ^ (3 / 2 : ℝ) = h ^ ((5 / 2 : ℝ) - (m : ℝ)) := by
    rw [← Real.rpow_add hh]; congr 1; ring
  calc P4 * h ^ (1 - (m : ℝ)) * ‖Z‖
      ≤ P4 * h ^ (1 - (m : ℝ)) * (C_conv * h ^ (3 / 2 : ℝ) + C_dw_tot * h ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = P4 * (C_conv + C_dw_tot) * (h ^ (1 - (m : ℝ)) * h ^ (3 / 2 : ℝ)) := by ring
    _ = P4 * (C_conv + C_dw_tot) * h ^ ((5 / 2 : ℝ) - (m : ℝ)) := by rw [hpow_add]
    _ ≤ (P4 * (C_conv + C_dw_tot) + 1) * h ^ ((5 / 2 : ℝ) - (m : ℝ)) := by
        nlinarith [Real.rpow_pos_of_pos hh ((5 / 2 : ℝ) - (m : ℝ))]

end Weyl.ShortTime
