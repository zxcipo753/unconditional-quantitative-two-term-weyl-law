module

public import TwoTermWeylLawLean.R10DynHeatTrace

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal BigOperators ComplexConjugate Classical

namespace Weyl.Dyn

open Dirichlet Boundary MeasureId GaussDiv

variable {d n : ℕ}

/-! ## Section 1: Absorption helpers, `C^2` linear-combination rules, and exact `cGauss` normal derivatives -/

/-- Universal Gaussian absorption `(d₀ / t)^k * exp(-3 d₀² / (16 t²)) ≤ C * exp(-d₀² / (16 t²))`. -/
theorem absorb_d0_pow (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ d₀ t : ℝ, 0 ≤ d₀ → 0 < t →
      (d₀ / t) ^ k * Real.exp (-(3 * d₀ ^ 2) / (16 * t ^ 2)) ≤ C * Real.exp (-(d₀ ^ 2) / (16 * t ^ 2)) := by
  obtain ⟨C₀, hC₀, hbd⟩ := pow_mul_exp_neg_sq_le k
  let s8 : ℝ := Real.sqrt 8
  have hs8 : 0 < s8 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨C₀ * s8 ^ k, by positivity, fun d₀ t hd₀ ht => ?_⟩
  have hsplit : -(3 * d₀ ^ 2) / (16 * t ^ 2) = -((d₀ / (s8 * t)) ^ 2) + -(d₀ ^ 2) / (16 * t ^ 2) := by
    rw [div_pow, mul_pow, show s8 ^ 2 = 8 from Real.sq_sqrt (by norm_num)]
    field_simp [ht.ne']; ring
  rw [hsplit, Real.exp_add, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have h1 := hbd (d₀ / (s8 * t)) (by positivity)
  have hpow : (d₀ / t) ^ k = s8 ^ k * (d₀ / (s8 * t)) ^ k := by
    rw [div_pow, div_pow, mul_pow]; field_simp [ht.ne', hs8.ne']
  rw [hpow, mul_assoc]
  calc s8 ^ k * ((d₀ / (s8 * t)) ^ k * Real.exp (-((d₀ / (s8 * t)) ^ 2)))
      ≤ s8 ^ k * C₀ := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = C₀ * s8 ^ k := mul_comm _ _

/-- Convert collar distance `exp(-d₀² / (16 s L²))` into `2 * collarWeight Ω L x * exp(-‖y - x‖² / (96 s L²))`
when `sd Ω y ≤ √s L` and `y_b = retract Ω y`. -/
theorem exp_d0_to_collar_dist {Ω D : Set (V (n + 1))} (hΩ : Domain Ω) (G : HeatGeom Ω D)
    {L s : ℝ} (hL : 0 < L) (hs : 0 < s) (hs1 : s ≤ 1)
    {x y : V (n + 1)} (hx : x ∈ Ω) (hsd_x : sd Ω x ≤ G.r₁ / 4)
    (hy : y ∈ Ω) (hsd_y : sd Ω y ≤ Real.sqrt s * L) (hL_r1 : L ≤ G.r₁ / 8) :
    let d₀ : ℝ := Real.sqrt (‖retract Ω y - retract Ω x‖ ^ 2 + (sd Ω x) ^ 2)
    Real.exp (-(d₀ ^ 2) / (16 * (Real.sqrt s * L) ^ 2)) ≤
      2 * collarWeight Ω L x * Real.exp (-(‖y - x‖ ^ 2) / (96 * (Real.sqrt s * L) ^ 2)) := by
  intro d₀
  have hsdx_pos : 0 < sd Ω x := (sd_positive hΩ.2.2.1 (Collar.exterior_nonempty hΩ)).mpr hx
  have hsdy_pos : 0 < sd Ω y := (sd_positive hΩ.2.2.1 (Collar.exterior_nonempty hΩ)).mpr hy
  have hsdx_rc : |sd Ω x| ≤ G.r_c := by rw [abs_of_pos hsdx_pos]; linarith [G.hr₁_rc]
  have hsdy_rc : |sd Ω y| ≤ G.r_c := by
    rw [abs_of_pos hsdy_pos]
    have hsq : Real.sqrt s ≤ 1 := Real.sqrt_le_one.mpr hs1
    nlinarith [G.hr₁_rc, G.hr₁]
  have hnx : ‖normal Ω x‖ = 1 := (G.hcol x hsdx_rc).2.1
  have hny : ‖normal Ω y‖ = 1 := (G.hcol y hsdy_rc).2.1
  let t : ℝ := Real.sqrt s * L
  have ht_pos : 0 < t := mul_pos (Real.sqrt_pos.mpr hs) hL
  have ht_sq : t ^ 2 = s * L ^ 2 := by dsimp only [t]; rw [mul_pow, Real.sq_sqrt hs.le]
  have hd0_sq : d₀ ^ 2 = ‖retract Ω y - retract Ω x‖ ^ 2 + (sd Ω x) ^ 2 := Real.sq_sqrt (by positivity)
  have htri : ‖y - x‖ ≤ t + ‖retract Ω y - retract Ω x‖ + sd Ω x := by
    have hdec : y - x = (-(sd Ω y)) • normal Ω y + (retract Ω y - retract Ω x) + (sd Ω x) • normal Ω x := by
      unfold retract; module
    rw [hdec]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
    · refine add_le_add ?_ le_rfl
      rw [norm_smul, hny, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos hsdy_pos]
      exact hsd_y
    · rw [norm_smul, hnx, mul_one, Real.norm_of_nonneg hsdx_pos.le]
  have hnorm_sq : ‖y - x‖ ^ 2 ≤ 3 * (t ^ 2 + d₀ ^ 2) := by
    rw [hd0_sq]
    have h1 : ‖y - x‖ ^ 2 ≤ (t + ‖retract Ω y - retract Ω x‖ + sd Ω x) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (t - ‖retract Ω y - retract Ω x‖), sq_nonneg (t - sd Ω x),
      sq_nonneg (‖retract Ω y - retract Ω x‖ - sd Ω x)]
  have hexp_1_32 : Real.exp (1 / 32 : ℝ) ≤ 2 := by
    have h1 : Real.exp (1 / 32 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
    have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have := Real.exp_one_lt_d9
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ 2 ^ 2 := by
        rw [← Real.exp_natCast_mul]; norm_num; linarith
      exact le_of_sq_le_sq hsq zero_le_two
    exact h1.trans h2
  unfold collarWeight
  rw [mul_assoc, ← Real.exp_add]
  have hle_exp : Real.exp (-(d₀ ^ 2) / (16 * t ^ 2)) ≤
      Real.exp (1 / 32 : ℝ) * Real.exp (-(sd Ω x) ^ 2 / (16384 * L ^ 2) + -(‖y - x‖ ^ 2) / (96 * t ^ 2)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsd_dom : (sd Ω x) ^ 2 / (16384 * L ^ 2) ≤ (sd Ω x) ^ 2 / (32 * t ^ 2) := by
      rw [ht_sq]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith [sq_nonneg L])
    have hmain : -(d₀ ^ 2 / (16 * t ^ 2)) ≤
        1 / 32 + (-(sd Ω x ^ 2 / (32 * t ^ 2)) + -(‖y - x‖ ^ 2 / (96 * t ^ 2))) := by
      have hden : 0 < 96 * t ^ 2 := by positivity
      rw [show -(d₀ ^ 2 / (16 * t ^ 2)) = (-(6 * d₀ ^ 2)) / (96 * t ^ 2) by field_simp [ht_pos.ne']; ring,
        show (1 / 32 : ℝ) + (-(sd Ω x ^ 2 / (32 * t ^ 2)) + -(‖y - x‖ ^ 2 / (96 * t ^ 2))) =
          (3 * t ^ 2 - 3 * (sd Ω x) ^ 2 - ‖y - x‖ ^ 2) / (96 * t ^ 2) by field_simp [ht_pos.ne']; ring]
      refine div_le_div_of_nonneg_right ?_ hden.le
      have hsd_d0 : (sd Ω x) ^ 2 ≤ d₀ ^ 2 := by rw [hd0_sq]; linarith [sq_nonneg ‖retract Ω y - retract Ω x‖]
      linarith
    rw [neg_div, neg_div, neg_div]
    linarith
  exact hle_exp.trans (mul_le_mul_of_nonneg_right hexp_1_32 (Real.exp_pos _).le)

/-- Collar partition coherence: if `x ∈ Ω`, `sd Ω x < G.r₁ / 4`, `y_b ∈ frontier Ω`, and
`‖y_b - x‖ < G.r₁ / 4`, then `retract Ω x ∈ D ↔ y_b ∈ D`. -/
theorem collar_same_partition {Ω D : Set (V (n + 1))} (hΩ : Domain Ω) (G : HeatGeom Ω D)
    {x y_b : V (n + 1)} (hx : x ∈ Ω) (hsd_x : sd Ω x < G.r₁ / 4)
    (hy_b : y_b ∈ frontier Ω) (hdist : ‖y_b - x‖ < G.r₁ / 4) :
    retract Ω x ∈ D ↔ y_b ∈ D := by
  have hsd_pos : 0 < sd Ω x := (sd_positive hΩ.2.2.1 (Collar.exterior_nonempty hΩ)).mpr hx
  have hsd_rc : |sd Ω x| ≤ G.r_c := by rw [abs_of_pos hsd_pos]; linarith [G.hr₁_rc]
  have hret_fr : retract Ω x ∈ frontier Ω := (G.hcol x hsd_rc).2.2
  have hsep_lt : ‖retract Ω x - y_b‖ < G.δ_sep := by
    have hsub : retract Ω x - y_b = sd Ω x • normal Ω x - (y_b - x) := by unfold retract; module
    rw [hsub]
    have htri : ‖sd Ω x • normal Ω x - (y_b - x)‖ ≤ sd Ω x + ‖y_b - x‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, (G.hcol x hsd_rc).2.1, mul_one, Real.norm_of_nonneg hsd_pos.le]
    linarith [G.hr₁_sep, G.hr₁]
  constructor
  · intro hrxD; by_contra hyD
    have hge := G.hsep (retract Ω x) hrxD y_b ⟨hy_b, hyD⟩; linarith
  · intro hyD; by_contra hrxD
    have hge := G.hsep y_b hyD (retract Ω x) ⟨hret_fr, hrxD⟩
    rw [norm_sub_rev] at hge; linarith

/-- Exact directional derivative of `z ↦ cGauss (n + 1) ((s : ℂ) * α') (z - p)` at `y` along `v`. -/
theorem cGauss_fderiv_vec_eq {α' : ℂ} (hα : 0 < α'.re) {s : ℝ} (hs : 0 < s) (p y v : V (n + 1)) :
    fderiv ℝ (fun z => cGauss (n + 1) ((s : ℂ) * α') (z - p)) y v =
      (-((⟪y - p, v⟫ : ℝ) : ℂ) / (2 * ((s : ℂ) * α'))) * cGauss (n + 1) ((s : ℂ) * α') (y - p) := by
  have hα0 : α' ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hα; linarith
  have hsα0 : (s : ℂ) * α' ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne') hα0
  have hdecomp : v = ∑ i : Fin (n + 1), v i • axis i := by
    ext k; simp [axis, EuclideanSpace.single, Pi.single_apply]
  conv_lhs => rw [hdecomp, map_sum]
  have hterm : ∀ i : Fin (n + 1),
      fderiv ℝ (fun z => cGauss (n + 1) ((s : ℂ) * α') (z - p)) y (v i • axis i) =
        (-(((y - p) i * v i : ℝ) : ℂ) / (2 * ((s : ℂ) * α'))) * cGauss (n + 1) ((s : ℂ) * α') (y - p) := fun i => by
    rw [map_smul, Complex.real_smul]
    have hcomp := ((cGauss_contDiff (n + 1) ((s : ℂ) * α')).differentiable (by simp) (y - p)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).sub_const p)
    change ((v i : ℝ) : ℂ) * (fderiv ℝ (cGauss (n + 1) ((s : ℂ) * α') ∘ fun x => id x - p) y (axis i)) = _
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    change ((v i : ℝ) : ℂ) * partialAt i (cGauss (n + 1) ((s : ℂ) * α')) (y - p) = _
    rw [cGauss_partialAt (n + 1) hsα0 (y - p) i]; push_cast; ring
  simp_rw [hterm, ← Finset.sum_mul, ← Finset.sum_div]
  congr 2
  rw [PiLp.inner_apply, Finset.sum_neg_distrib]; push_cast
  congr 1; refine Finset.sum_congr rfl fun i _ => ?_; simp [mul_comm]

/-- Exact directional derivative of `z ↦ α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (z - p)` at `y` along `v`. -/
theorem cGauss_lap_fderiv_vec_eq {α' : ℂ} (hα : 0 < α'.re) {s : ℝ} (hs : 0 < s) (p y v : V (n + 1)) :
    fderiv ℝ (fun z => α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (z - p)) y v =
      (((1 + ((n + 1 : ℕ) : ℂ) / 2) / (2 * (s : ℂ) ^ 2 * α')) * ((⟪y - p, v⟫ : ℝ) : ℂ) -
        (1 / (8 * (s : ℂ) ^ 3 * α' ^ 2)) * ((⟪y - p, v⟫ : ℝ) : ℂ) * ((‖y - p‖ ^ 2 : ℝ) : ℂ)) *
        cGauss (n + 1) ((s : ℂ) * α') (y - p) := by
  have hα0 : α' ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hα; linarith
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hsα0 : (s : ℂ) * α' ≠ 0 := mul_ne_zero hs0 hα0
  have hlap_eq : (fun z => α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (z - p)) =
      fun z => (-((n + 1 : ℕ) : ℂ) / (2 * (s : ℂ)) + (4 * (s : ℂ) ^ 2 * α')⁻¹ * ((‖z - p‖ ^ 2 : ℝ) : ℂ)) *
        cGauss (n + 1) ((s : ℂ) * α') (z - p) := by
    ext z; rw [cGauss_lap (n + 1) hsα0 (z - p)]; field_simp [hs0, hα0]
  rw [hlap_eq]
  have hnsq : HasFDerivAt (fun z : V (n + 1) => ‖z - p‖ ^ 2) ((2 : ℝ) • innerSL ℝ (y - p)) y := by
    have h1 := ((hasFDerivAt_id y).sub_const p).norm_sq
    refine h1.congr_fderiv ?_
    ext w; change (2 : ℕ) • ⟪y - p, w⟫ = (2 : ℝ) * ⟪y - p, w⟫; simp [nsmul_eq_mul]
  have hc1 : HasFDerivAt (fun z : V (n + 1) => -((n + 1 : ℕ) : ℂ) / (2 * (s : ℂ)) +
        (4 * (s : ℂ) ^ 2 * α')⁻¹ * ((‖z - p‖ ^ 2 : ℝ) : ℂ))
      ((4 * (s : ℂ) ^ 2 * α')⁻¹ • (Complex.ofRealCLM.comp ((2 : ℝ) • innerSL ℝ (y - p)))) y :=
    (((Complex.ofRealCLM.hasFDerivAt.comp y hnsq).const_smul (4 * (s : ℂ) ^ 2 * α')⁻¹).const_add
      (-((n + 1 : ℕ) : ℂ) / (2 * (s : ℂ)))).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hc2 : HasFDerivAt (fun z : V (n + 1) => cGauss (n + 1) ((s : ℂ) * α') (z - p))
      (fderiv ℝ (fun z => cGauss (n + 1) ((s : ℂ) * α') (z - p)) y) y :=
    (((cGauss_contDiff (n + 1) ((s : ℂ) * α')).comp (contDiff_id.sub contDiff_const)).differentiable (by simp) y).hasFDerivAt
  change fderiv ℝ ((fun z => -((n + 1 : ℕ) : ℂ) / (2 * (s : ℂ)) +
      (4 * (s : ℂ) ^ 2 * α')⁻¹ * ((‖z - p‖ ^ 2 : ℝ) : ℂ)) *
    (fun z => cGauss (n + 1) ((s : ℂ) * α') (z - p))) y v = _
  rw [(hc1.mul hc2).fderiv]
  change (-((n + 1 : ℕ) : ℂ) / (2 * (s : ℂ)) + (4 * (s : ℂ) ^ 2 * α')⁻¹ * ((‖y - p‖ ^ 2 : ℝ) : ℂ)) *
      fderiv ℝ (fun z => cGauss (n + 1) ((s : ℂ) * α') (z - p)) y v +
    cGauss (n + 1) ((s : ℂ) * α') (y - p) *
      ((4 * (s : ℂ) ^ 2 * α')⁻¹ * (((2 * ⟪y - p, v⟫ : ℝ) : ℂ))) = _
  rw [cGauss_fderiv_vec_eq hα hs p y v]
  push_cast; field_simp [hs0, hα0]; ring

/-- Simple `C^2` scaling & sum/difference helpers at `u = 0`. -/
theorem iteratedFDeriv_two_const_mul_bound (c : ℂ) {f : V n → ℂ} (hf : ContDiffAt ℝ ∞ f 0) :
    ‖fderiv ℝ (fun u => c * f u) 0‖ ≤ ‖c‖ * ‖fderiv ℝ f 0‖ ∧
    ‖iteratedFDeriv ℝ 2 (fun u => c * f u) 0‖ ≤ ‖c‖ * ‖iteratedFDeriv ℝ 2 f 0‖ := by
  let Lc : ℂ →L[ℝ] ℂ := c • ContinuousLinearMap.id ℝ ℂ
  have hLc_norm : ‖Lc‖ ≤ ‖c‖ := Lc.opNorm_le_bound (norm_nonneg c) fun z => by
    change ‖c * z‖ ≤ ‖c‖ * ‖z‖; rw [norm_mul]
  have hcomp := iteratedFDeriv_two_clm_comp_bound Lc hf
  have heq : (fun u => c * f u) = Lc ∘ f := rfl
  rw [heq]
  exact ⟨hcomp.1.trans (mul_le_mul_of_nonneg_right hLc_norm (norm_nonneg _)),
    hcomp.2.trans (mul_le_mul_of_nonneg_right hLc_norm (norm_nonneg _))⟩

theorem iteratedFDeriv_two_add_bound {f g : V n → ℂ} (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) :
    ‖fderiv ℝ (fun u => f u + g u) 0‖ ≤ ‖fderiv ℝ f 0‖ + ‖fderiv ℝ g 0‖ ∧
    ‖iteratedFDeriv ℝ 2 (fun u => f u + g u) 0‖ ≤ ‖iteratedFDeriv ℝ 2 f 0‖ + ‖iteratedFDeriv ℝ 2 g 0‖ := by
  have hfd_eq : (fun u : V n => fderiv ℝ (fun z => f z + g z) u) =ᶠ[𝓝 (0 : V n)]
      fun u => fderiv ℝ f u + fderiv ℝ g u := by
    have h1 := (hf.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).eventually (by simp)
    have h2 := (hg.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).eventually (by simp)
    filter_upwards [h1, h2] with u hfu hgu
    exact ((hfu.differentiableAt (by norm_num)).hasFDerivAt.fun_add (hgu.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have h1 : ‖fderiv ℝ (fun u => f u + g u) 0‖ ≤ ‖fderiv ℝ f 0‖ + ‖fderiv ℝ g 0‖ := by
    rw [hfd_eq.eq_of_nhds]; exact norm_add_le _ _
  refine ⟨h1, ?_⟩
  have h2_rew : ‖iteratedFDeriv ℝ 2 (fun u => f u + g u) 0‖ = ‖fderiv ℝ (fderiv ℝ (fun u => f u + g u)) 0‖ := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
  rw [h2_rew, hfd_eq.fderiv_eq]
  have hd1 := ((hf.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  have hd2 := ((hg.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  rw [(hd1.fun_add hd2).fderiv]
  have hle := norm_add_le (fderiv ℝ (fderiv ℝ f) 0) (fderiv ℝ (fderiv ℝ g) 0)
  rw [show ‖fderiv ℝ (fderiv ℝ f) 0‖ = ‖iteratedFDeriv ℝ 2 f 0‖ by
    rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one],
    show ‖fderiv ℝ (fderiv ℝ g) 0‖ = ‖iteratedFDeriv ℝ 2 g 0‖ by
    rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]] at hle
  exact hle

theorem iteratedFDeriv_two_sub_bound {f g : V n → ℂ} (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) :
    ‖fderiv ℝ (fun u => f u - g u) 0‖ ≤ ‖fderiv ℝ f 0‖ + ‖fderiv ℝ g 0‖ ∧
    ‖iteratedFDeriv ℝ 2 (fun u => f u - g u) 0‖ ≤ ‖iteratedFDeriv ℝ 2 f 0‖ + ‖iteratedFDeriv ℝ 2 g 0‖ := by
  have heq : (fun u => f u - g u) = fun u => f u + (-1 : ℂ) * g u := by ext u; ring
  rw [heq]
  have ha := iteratedFDeriv_two_add_bound hf ((contDiffAt_const (c := (-1 : ℂ))).mul hg)
  have hm := iteratedFDeriv_two_const_mul_bound (-1 : ℂ) hg
  simp only [norm_neg, norm_one, one_mul] at hm
  exact ⟨ha.1.trans (add_le_add le_rfl hm.1), ha.2.trans (add_le_add le_rfl hm.2)⟩

/-! ## Section 2: Modular Subcase 2A helpers (single far Gaussian & `locBump` normal derivative) -/

/-- Helper 2A.1: Core exponential decay and `C^2` bounds for `E(u) = exp(-‖chartSurf ch u - p‖² / (4 s α'))`
in the far regime `G.r₁ / 32 ≤ ‖y_b - p‖ ≤ G.r₁ + 1` and `|sd Ω x| ≤ G.r₁ / 2`. -/
private theorem single_cGauss_far_core {Ω D : Set (V (n + 1))} (hΩ : Domain Ω) (G : HeatGeom Ω D) :
    ∃ (C_core K_e : ℝ), 0 < C_core ∧ 1 ≤ K_e ∧
      ∀ {α' : ℂ}, 0 < α'.re → gaussLen α' ≤ G.r₁ / 8 →
      ∀ {s : ℝ}, 0 < s → s ≤ 1 →
      ∀ {x y_b p : V (n + 1)}, |sd Ω x| ≤ G.r₁ / 2 → y_b ∈ frontier Ω →
      ∀ (ch : BoundaryChart Ω y_b), ‖iteratedFDeriv ℝ 2 ch.φ 0‖ ≤ G.B 2 →
      G.r₁ / 32 ≤ ‖y_b - p‖ → ‖y_b - p‖ ≤ G.r₁ + 1 →
        let ρ : ℝ := ‖α'‖ / α'.re
        let t : ℝ := Real.sqrt s * gaussLen α'
        let W : ℝ := collarWeight Ω (gaussLen α') x
        let G0 : ℂ := (4 * (Real.pi : ℂ) * ((s : ℂ) * α')) ^ (-((n + 1 : ℕ) : ℂ) / 2)
        let q : V n → ℂ := fun u => (4 * ((s : ℂ) * α'))⁻¹ * ((‖chartSurf ch u - p‖ ^ 2 : ℝ) : ℂ)
        ‖G0‖ * Real.exp (-(‖y_b - p‖ ^ 2) / (4 * t ^ 2)) ≤ C_core * ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * t ^ 14 * W ∧
        ContDiffAt ℝ ∞ q 0 ∧
        ‖Complex.exp (-q 0)‖ ≤ K_e * ρ ^ 2 / t ^ 4 * Real.exp (-(‖y_b - p‖ ^ 2) / (4 * t ^ 2)) ∧
        ‖fderiv ℝ (fun u => Complex.exp (-q u)) 0‖ ≤ K_e * ρ ^ 2 / t ^ 4 * Real.exp (-(‖y_b - p‖ ^ 2) / (4 * t ^ 2)) ∧
        ‖iteratedFDeriv ℝ 2 (fun u => Complex.exp (-q u)) 0‖ ≤
          K_e * ρ ^ 2 / t ^ 4 * Real.exp (-(‖y_b - p‖ ^ 2) / (4 * t ^ 2)) := by
  let c_far : ℝ := (15 / 16 : ℝ) * (G.r₁ / 32) ^ 2 / 4
  have hc_far : 0 < c_far := by dsimp only [c_far]; have := G.hr₁; positivity
  obtain ⟨C_e, hC_e, hexp_bd⟩ := exp_neg_div_sq_le_pow (n + 15) hc_far
  let R : ℝ := G.r₁ + 1
  have hR_pos : 0 < R := by dsimp only [R]; have := G.hr₁; positivity
  let K_q1 : ℝ := R / 2
  let K_q2 : ℝ := (1 + G.B 2 * R) / 2
  let K_e : ℝ := max 1 (max K_q1 (K_q2 + K_q1 ^ 2))
  let C_core : ℝ := (4 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e
  refine ⟨C_core, K_e, by dsimp only [C_core]; positivity, le_max_left _ _,
    fun {α'} hα hL {s} hs hs1 {x y_b p} hsdx hy_b ch hB2 hp_lo hp_hi => ?_⟩
  intro ρ t W G0 q
  have hα0 : α' ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hα; linarith
  have hαn : 0 < ‖α'‖ := norm_pos_iff.mpr hα0
  have hL_pos : 0 < gaussLen α' := gaussLen_pos hα
  have ht_pos : 0 < t := mul_pos (Real.sqrt_pos.mpr hs) hL_pos
  have ht_le1 : t ≤ 1 := by
    have hsq : Real.sqrt s ≤ 1 := Real.sqrt_le_one.mpr hs1
    have hL1 : gaussLen α' ≤ 1 := hL.trans (by linarith [G.hr₁_one, G.hr₁])
    dsimp only [t]; nlinarith [Real.sqrt_nonneg s]
  have ht_sq : t ^ 2 = s * gaussLen α' ^ 2 := by dsimp only [t]; rw [mul_pow, Real.sq_sqrt hs.le]
  have hρ_ge1 : 1 ≤ ρ := by dsimp only [ρ]; rw [one_le_div hα]; exact Complex.re_le_norm α'
  have hρ_pos : 0 < ρ := by linarith
  have h4sα : ‖4 * ((s : ℂ) * α')‖ = 4 * t ^ 2 / ρ := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hs.le,
      ht_sq, gaussLen_sq_eq hα]
    dsimp only [ρ]; field_simp [hα.ne', hαn.ne']
  have hG0_norm : ‖G0‖ = ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * (4 * Real.pi * t ^ 2) ^ (-((n + 1 : ℕ) : ℝ) / 2) := by
    have h1 := norm_cGauss_scaled (n + 1) hα hs (0 : V (n + 1))
    simp only [cGauss, norm_zero, zero_pow two_ne_zero, Complex.ofReal_zero, neg_zero, zero_div,
      Complex.exp_zero, mul_one, Real.exp_zero] at h1
    rw [h1, cGauss_prefactor_eq (n + 1) hα hs, ht_sq]
  have hcore_exp : ‖G0‖ * Real.exp (-(‖y_b - p‖ ^ 2) / (4 * t ^ 2)) ≤
      C_core * ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * t ^ 14 * W := by
    have hexp_split : Real.exp (-(‖y_b - p‖ ^ 2) / (4 * t ^ 2)) ≤ Real.exp (-c_far / t ^ 2) * W := by
      unfold W collarWeight
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 : (G.r₁ / 32) ^ 2 ≤ ‖y_b - p‖ ^ 2 := pow_le_pow_left₀ (by have := G.hr₁; positivity) hp_lo 2
      have h2 : (sd Ω x) ^ 2 ≤ (G.r₁ / 2) ^ 2 := by
        rw [← sq_abs (sd Ω x)]; exact pow_le_pow_left₀ (abs_nonneg _) hsdx 2
      have h3 : (sd Ω x) ^ 2 / (16384 * gaussLen α' ^ 2) ≤ ((1 / 16 : ℝ) * (G.r₁ / 32) ^ 2) / (4 * t ^ 2) := by
        rw [ht_sq]
        have : 16384 * (s * gaussLen α' ^ 2) ≤ 16384 * gaussLen α' ^ 2 := by nlinarith [sq_nonneg (gaussLen α')]
        have hstep := div_le_div₀ (by positivity) h2 (by positivity) this
        exact hstep.trans_eq (by field_simp [hs.ne', hL_pos.ne']; ring)
      have h4 : (G.r₁ / 32) ^ 2 / (4 * t ^ 2) ≤ (‖y_b - p‖ ^ 2) / (4 * t ^ 2) :=
        div_le_div_of_nonneg_right h1 (by positivity)
      have hc_eq : -c_far / t ^ 2 = -((15 / 16 : ℝ) * (G.r₁ / 32) ^ 2 / (4 * t ^ 2)) := by
        dsimp only [c_far]; ring
      rw [hc_eq, neg_div, neg_div]
      linarith [show (15 / 16 : ℝ) * (G.r₁ / 32) ^ 2 / (4 * t ^ 2) + (1 / 16 : ℝ) * (G.r₁ / 32) ^ 2 / (4 * t ^ 2) =
        (G.r₁ / 32) ^ 2 / (4 * t ^ 2) by ring]
    have hexp2 := hexp_bd t ht_pos
    have hpow_simp : (4 * Real.pi * t ^ 2) ^ (-((n + 1 : ℕ) : ℝ) / 2) * t ^ (n + 15) =
        (4 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ) / 2) * t ^ 14 := by
      rw [Real.mul_rpow (by positivity) (sq_nonneg t), ← Real.rpow_natCast t 2,
        ← Real.rpow_mul ht_pos.le, mul_assoc, ← Real.rpow_natCast t (n + 15),
        ← Real.rpow_add ht_pos,
        show ((2 : ℕ) : ℝ) * (-((n + 1 : ℕ) : ℝ) / 2) + ((n + 15 : ℕ) : ℝ) = ((14 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    rw [hG0_norm]
    calc ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * (4 * Real.pi * t ^ 2) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
          Real.exp (-(‖y_b - p‖ ^ 2) / (4 * t ^ 2))
        ≤ ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * (4 * Real.pi * t ^ 2) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
          ((C_e * t ^ (n + 15)) * W) :=
          mul_le_mul_of_nonneg_left (hexp_split.trans (mul_le_mul_of_nonneg_right hexp2 (collarWeight_pos _ _ _).le)) (by positivity)
      _ = C_e * ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * ((4 * Real.pi * t ^ 2) ^ (-((n + 1 : ℕ) : ℝ) / 2) * t ^ (n + 15)) * W := by ring
      _ = C_core * ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * t ^ 14 * W := by rw [hpow_simp]; dsimp only [C_core]; ring
  have hsq := chart_sq_dist_C2_bound hΩ hy_b ch (G.hB_nn 2) hB2 p
  have hq_cd : ContDiffAt ℝ ∞ q 0 := contDiffAt_const.mul hsq.1
  have hq_mul := iteratedFDeriv_two_const_mul_bound ((4 * ((s : ℂ) * α'))⁻¹) hsq.1
  have hq1 : ‖fderiv ℝ q 0‖ ≤ K_q1 * ρ / t ^ 2 := by
    refine hq_mul.1.trans ?_
    rw [norm_inv, h4sα]
    have h1 := mul_le_mul_of_nonneg_left (hsq.2.1.trans (by linarith : 2 * ‖y_b - p‖ ≤ 2 * R)) (by positivity : (0 : ℝ) ≤ (4 * t ^ 2 / ρ)⁻¹)
    exact h1.trans_eq (by dsimp only [K_q1]; field_simp [ht_pos.ne', hρ_pos.ne']; ring)
  have hq2 : ‖iteratedFDeriv ℝ 2 q 0‖ ≤ K_q2 * ρ / t ^ 2 := by
    refine hq_mul.2.trans ?_
    rw [norm_inv, h4sα]
    have hB_le : 2 * (1 + G.B 2 * ‖y_b - p‖) ≤ 2 * (1 + G.B 2 * R) := by
      have := mul_le_mul_of_nonneg_left hp_hi (G.hB_nn 2); linarith
    have h1 := mul_le_mul_of_nonneg_left (hsq.2.2.trans hB_le) (by positivity : (0 : ℝ) ≤ (4 * t ^ 2 / ρ)⁻¹)
    exact h1.trans_eq (by dsimp only [K_q2]; field_simp [ht_pos.ne', hρ_pos.ne']; ring)
  have hq_re : ‖y_b - p‖ ^ 2 / (4 * t ^ 2) ≤ (q 0).re := by
    dsimp only [q]; rw [chartSurf_zero, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.inv_re, Complex.normSq_eq_norm_sq, h4sα]
    have h4re : (4 * ((s : ℂ) * α')).re = 4 * s * α'.re := by simp; ring
    rw [h4re, ht_sq, gaussLen_sq_eq hα]
    exact le_of_eq (by dsimp only [ρ]; field_simp [hs.ne', hα.ne', hαn.ne'])
  have hKq1_nn : 0 ≤ K_q1 := by dsimp only [K_q1]; positivity
  have hKq2_nn : 0 ≤ K_q2 := by dsimp only [K_q2]; have := G.hB_nn 2; positivity
  have hE_bd := iteratedFDeriv_two_cexp_neg_bound hq_cd (by positivity) (by positivity) hq1 hq2 hq_re
  have hKe_ge1 : 1 ≤ K_e := le_max_left _ _
  have hKe_pos : 0 < K_e := lt_of_lt_of_le zero_lt_one hKe_ge1
  have hρ_le_ρ2 : ρ ≤ ρ ^ 2 := by nlinarith
  have ht2_le1 : t ^ 2 ≤ 1 := pow_le_one₀ ht_pos.le ht_le1
  have ht4_le1 : t ^ 4 ≤ 1 := pow_le_one₀ ht_pos.le ht_le1
  have ht4_pos : 0 < t ^ 4 := pow_pos ht_pos 4
  have ht4_le_t2 : t ^ 4 ≤ t ^ 2 := by
    rw [show t ^ 4 = t ^ 2 * t ^ 2 by ring]; exact mul_le_of_le_one_right (sq_nonneg t) ht2_le1
  have hexp_eq : Real.exp (-(‖y_b - p‖ ^ 2 / (4 * t ^ 2))) = Real.exp (-(‖y_b - p‖ ^ 2) / (4 * t ^ 2)) := by
    congr 1; ring
  rw [hexp_eq] at hE_bd
  refine ⟨hcore_exp, hq_cd, ?_, ?_, ?_⟩
  · refine hE_bd.1.trans ?_
    have hfac : 1 ≤ K_e * ρ ^ 2 / t ^ 4 :=
      (one_le_div ht4_pos).mpr (ht4_le1.trans (one_le_mul_of_one_le_of_one_le hKe_ge1 (one_le_pow₀ hρ_ge1)))
    simpa [one_mul] using mul_le_mul_of_nonneg_right hfac (Real.exp_pos _).le
  · refine hE_bd.2.1.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    have hK : K_q1 ≤ K_e := (le_max_left _ _).trans (le_max_right _ _)
    have h1 : K_q1 * ρ / t ^ 2 ≤ K_e * ρ ^ 2 / t ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul hK hρ_le_ρ2 hρ_pos.le hKe_pos.le) (sq_nonneg t)
    exact h1.trans (div_le_div_of_nonneg_left (mul_nonneg hKe_pos.le (sq_nonneg ρ)) ht4_pos ht4_le_t2)
  · refine hE_bd.2.2.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    have hK : K_q2 + K_q1 ^ 2 ≤ K_e := (le_max_right _ _).trans (le_max_right _ _)
    have ha : K_q2 * ρ / t ^ 2 ≤ K_q2 * ρ ^ 2 / t ^ 4 := by
      have h1a : K_q2 * ρ / t ^ 2 ≤ K_q2 * ρ ^ 2 / t ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hρ_le_ρ2 hKq2_nn) (sq_nonneg t)
      exact h1a.trans (div_le_div_of_nonneg_left (mul_nonneg hKq2_nn (sq_nonneg ρ)) ht4_pos ht4_le_t2)
    have h1 : K_q2 * ρ / t ^ 2 + (K_q1 * ρ / t ^ 2) ^ 2 ≤ (K_q2 + K_q1 ^ 2) * ρ ^ 2 / t ^ 4 := by
      have hb : (K_q1 * ρ / t ^ 2) ^ 2 = K_q1 ^ 2 * ρ ^ 2 / t ^ 4 := by ring
      rw [hb, show (K_q2 + K_q1 ^ 2) * ρ ^ 2 / t ^ 4 = K_q2 * ρ ^ 2 / t ^ 4 + K_q1 ^ 2 * ρ ^ 2 / t ^ 4 by ring]
      linarith
    exact h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK (sq_nonneg ρ)) ht4_pos.le)

/-- Helper 2A.2a: Single far `cGauss` time-derivative bounds at `y_b`. -/
private theorem single_cGauss_far_dt {Ω D : Set (V (n + 1))} (hΩ : Domain Ω) (G : HeatGeom Ω D)
    {C_core : ℝ} (hCcore_pos : 0 < C_core) {α' : ℂ} (hα : 0 < α'.re) (hL : gaussLen α' ≤ G.r₁ / 8)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) {x y_b p : V (n + 1)} (hy_b : y_b ∈ frontier Ω) (hp_hi : ‖y_b - p‖ ≤ G.r₁ + 1)
    (hcG_le : ‖cGauss (n + 1) ((s : ℂ) * α') (y_b - p)‖ ≤
      C_core * (‖α'‖ / α'.re) ^ (((n + 1 : ℕ) : ℝ) / 2) * (Real.sqrt s * gaussLen α') ^ 14 * collarWeight Ω (gaussLen α') x) :
    let R : ℝ := G.r₁ + 1
    let K_dt : ℝ := max (((n + 1 : ℕ) : ℝ) / 2 + R ^ 2 / 4) ((1 + ((n + 1 : ℕ) : ℝ) / 2) / 2 * R + R ^ 3 / 8)
    let ρ : ℝ := ‖α'‖ / α'.re
    let t : ℝ := Real.sqrt s * gaussLen α'
    let W : ℝ := collarWeight Ω (gaussLen α') x
    ‖α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (y_b - p)‖ ≤
      (C_core * K_dt) * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 2) * s⁻¹ * t ^ 6 * W ∧
    ‖fderiv ℝ (fun z => α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (z - p)) y_b (normal Ω y_b)‖ ≤
      (C_core * K_dt) * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * s⁻¹ * t ^ 6 * W := by
  intro R K_dt ρ t W
  have hα0 : α' ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hα; linarith
  have hαn : 0 < ‖α'‖ := norm_pos_iff.mpr hα0
  have hsα0 : (s : ℂ) * α' ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne') hα0
  have hR_pos : 0 < R := by dsimp only [R]; have := G.hr₁; positivity
  have hKdt_nn : 0 ≤ K_dt := by dsimp only [K_dt]; positivity
  have hL_pos : 0 < gaussLen α' := gaussLen_pos hα
  have ht_pos : 0 < t := mul_pos (Real.sqrt_pos.mpr hs) hL_pos
  have ht_le1 : t ≤ 1 := by
    have hsq : Real.sqrt s ≤ 1 := Real.sqrt_le_one.mpr hs1
    have hL1 : gaussLen α' ≤ 1 := hL.trans (by linarith [G.hr₁_one, G.hr₁])
    dsimp only [t]; exact (mul_le_mul hsq hL1 hL_pos.le zero_le_one).trans_eq (mul_one 1)
  have ht_sq : t ^ 2 = s * gaussLen α' ^ 2 := by dsimp only [t]; rw [mul_pow, Real.sq_sqrt hs.le]
  have ht4_pos : 0 < t ^ 4 := pow_pos ht_pos 4
  have ht4_le_t2 : t ^ 4 ≤ t ^ 2 := by
    rw [show t ^ 4 = t ^ 2 * t ^ 2 by ring]; exact mul_le_of_le_one_right (sq_nonneg t) (pow_le_one₀ ht_pos.le ht_le1)
  have hρ_ge1 : 1 ≤ ρ := by dsimp only [ρ]; rw [one_le_div hα]; exact Complex.re_le_norm α'
  have hρ_pos : 0 < ρ := by linarith
  have hρ_le_ρ2 : ρ ≤ ρ ^ 2 := by nlinarith
  have hρ_le_ρ3 : ρ ≤ ρ ^ 3 := by nlinarith
  have hρ2_le_ρ3 : ρ ^ 2 ≤ ρ ^ 3 := by nlinarith
  have hW_pos : 0 < W := collarWeight_pos _ _ _
  have hpow_ρ2 : ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * ρ ^ 2 = ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 2) := by
    rw [← Real.rpow_natCast ρ 2, ← Real.rpow_add hρ_pos]; norm_num
  have hpow_ρ3 : ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * ρ ^ 3 = ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) := by
    rw [← Real.rpow_natCast ρ 3, ← Real.rpow_add hρ_pos]; norm_num
  constructor
  · have hrew : α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (y_b - p) =
        (-((n + 1 : ℕ) : ℂ) / (2 * (s : ℂ)) + ((‖y_b - p‖ ^ 2 : ℝ) : ℂ) / (4 * (s : ℂ) ^ 2 * α')) *
          cGauss (n + 1) ((s : ℂ) * α') (y_b - p) := by
      rw [cGauss_lap (n + 1) hsα0 (y_b - p)]; field_simp [Complex.ofReal_ne_zero.mpr hs.ne', hα0]
    rw [hrew, norm_mul]
    have hfac : ‖-((n + 1 : ℕ) : ℂ) / (2 * (s : ℂ)) + ((‖y_b - p‖ ^ 2 : ℝ) : ℂ) / (4 * (s : ℂ) ^ 2 * α')‖ ≤
        K_dt * ρ ^ 2 * s⁻¹ / t ^ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_div, norm_neg, Complex.norm_natCast, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hs.le,
        norm_div, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), norm_mul, norm_mul, Complex.norm_ofNat,
        norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.le]
      have ht1 : ((n + 1 : ℕ) : ℝ) / (2 * s) ≤ ((n + 1 : ℕ) : ℝ) / 2 * ρ ^ 2 * s⁻¹ / t ^ 2 := by
        have h1 : 1 ≤ ρ ^ 2 / t ^ 2 := (one_le_div (sq_pos_of_pos ht_pos)).mpr
          ((pow_le_one₀ ht_pos.le ht_le1).trans (one_le_pow₀ hρ_ge1))
        calc ((n + 1 : ℕ) : ℝ) / (2 * s) = ((n + 1 : ℕ) : ℝ) / 2 * s⁻¹ * 1 := by field_simp [hs.ne']
          _ ≤ ((n + 1 : ℕ) : ℝ) / 2 * s⁻¹ * (ρ ^ 2 / t ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = ((n + 1 : ℕ) : ℝ) / 2 * ρ ^ 2 * s⁻¹ / t ^ 2 := by ring
      have ht2 : ‖y_b - p‖ ^ 2 / (4 * s ^ 2 * ‖α'‖) ≤ R ^ 2 / 4 * ρ ^ 2 * s⁻¹ / t ^ 2 := by
        have hden : 4 * s ^ 2 * ‖α'‖ = 4 * s * (t ^ 2 / ρ) := by
          rw [ht_sq, gaussLen_sq_eq hα]; dsimp only [ρ]; field_simp [hs.ne', hα.ne', hαn.ne']
        rw [hden]
        calc ‖y_b - p‖ ^ 2 / (4 * s * (t ^ 2 / ρ))
            ≤ R ^ 2 / (4 * s * (t ^ 2 / ρ)) := div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hp_hi 2) (by positivity)
          _ = R ^ 2 / 4 * ρ * s⁻¹ / t ^ 2 := by field_simp [hs.ne', ht_pos.ne', hρ_pos.ne']
          _ ≤ R ^ 2 / 4 * ρ ^ 2 * s⁻¹ / t ^ 2 :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ_le_ρ2 (by positivity)) (by positivity)) (sq_nonneg t)
      calc ((n + 1 : ℕ) : ℝ) / (2 * s) + ‖y_b - p‖ ^ 2 / (4 * s ^ 2 * ‖α'‖)
          ≤ (((n + 1 : ℕ) : ℝ) / 2 + R ^ 2 / 4) * ρ ^ 2 * s⁻¹ / t ^ 2 := (add_le_add ht1 ht2).trans_eq (by ring)
        _ ≤ K_dt * ρ ^ 2 * s⁻¹ / t ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg ρ)) (by positivity)) (sq_nonneg t)
    have ht12_le : t ^ 12 ≤ t ^ 6 := pow_le_pow_of_le_one ht_pos.le ht_le1 (by omega)
    calc _ * ‖cGauss (n + 1) ((s : ℂ) * α') (y_b - p)‖
        ≤ (K_dt * ρ ^ 2 * s⁻¹ / t ^ 2) * (C_core * ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * t ^ 14 * W) :=
          mul_le_mul hfac hcG_le (norm_nonneg _) (by positivity)
      _ = (C_core * K_dt) * t ^ 12 * ((ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * ρ ^ 2) * s⁻¹ * W) := by field_simp [ht_pos.ne']
      _ = (C_core * K_dt) * t ^ 12 * (ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 2) * s⁻¹ * W) := by rw [hpow_ρ2]
      _ ≤ (C_core * K_dt) * t ^ 6 * (ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 2) * s⁻¹ * W) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht12_le (mul_nonneg hCcore_pos.le hKdt_nn)) (by positivity)
      _ = (C_core * K_dt) * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 2) * s⁻¹ * t ^ 6 * W := by ring
  · rw [cGauss_lap_fderiv_vec_eq hα hs p y_b (normal Ω y_b), norm_mul]
    have hA_le : |⟪y_b - p, normal Ω y_b⟫| ≤ R := by
      calc |⟪y_b - p, normal Ω y_b⟫| ≤ ‖y_b - p‖ * ‖normal Ω y_b‖ := abs_real_inner_le_norm _ _
        _ = ‖y_b - p‖ := by rw [normal_norm hΩ hy_b, mul_one]
        _ ≤ R := hp_hi
    have hfac : ‖((1 + ((n + 1 : ℕ) : ℂ) / 2) / (2 * (s : ℂ) ^ 2 * α')) * ((⟪y_b - p, normal Ω y_b⟫ : ℝ) : ℂ) -
        (1 / (8 * (s : ℂ) ^ 3 * α' ^ 2)) * ((⟪y_b - p, normal Ω y_b⟫ : ℝ) : ℂ) * ((‖y_b - p‖ ^ 2 : ℝ) : ℂ)‖ ≤
        K_dt * ρ ^ 3 * s⁻¹ / t ^ 4 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.le,
        Complex.norm_real, Real.norm_eq_abs,
        norm_mul, norm_mul, norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat, norm_pow, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg hs.le, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      have h1d : ‖(1 : ℂ) + ((n + 1 : ℕ) : ℂ) / 2‖ = 1 + ((n + 1 : ℕ) : ℝ) / 2 := by
        have : (1 : ℂ) + ((n + 1 : ℕ) : ℂ) / 2 = (((1 + ((n + 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ)) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [h1d]
      have hden1 : 2 * s ^ 2 * ‖α'‖ = 2 * s * (t ^ 2 / ρ) := by
        rw [ht_sq, gaussLen_sq_eq hα]; dsimp only [ρ]; field_simp [hs.ne', hα.ne', hαn.ne']
      have hden2 : 8 * s ^ 3 * ‖α'‖ ^ 2 = 8 * s * (t ^ 4 / ρ ^ 2) := by
        rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, ht_sq, gaussLen_sq_eq hα]; dsimp only [ρ]
        field_simp [hs.ne', hα.ne', hαn.ne']
      rw [hden1, hden2]
      have ht1 : (1 + ((n + 1 : ℕ) : ℝ) / 2) / (2 * s * (t ^ 2 / ρ)) * |⟪y_b - p, normal Ω y_b⟫| ≤
          (1 + ((n + 1 : ℕ) : ℝ) / 2) / 2 * R * ρ ^ 3 * s⁻¹ / t ^ 4 := by
        have h1 := mul_le_mul_of_nonneg_left hA_le (by positivity : (0 : ℝ) ≤ (1 + ((n + 1 : ℕ) : ℝ) / 2) / (2 * s * (t ^ 2 / ρ)))
        have h2 : (1 + ((n + 1 : ℕ) : ℝ) / 2) / (2 * s * (t ^ 2 / ρ)) * R =
            (1 + ((n + 1 : ℕ) : ℝ) / 2) / 2 * R * s⁻¹ * (ρ / t ^ 2) := by field_simp [hs.ne', ht_pos.ne', hρ_pos.ne']
        have h3 : ρ / t ^ 2 ≤ ρ ^ 3 / t ^ 4 :=
          (div_le_div_of_nonneg_right hρ_le_ρ3 (sq_nonneg t)).trans
            (div_le_div_of_nonneg_left (pow_nonneg hρ_pos.le 3) ht4_pos ht4_le_t2)
        rw [h2] at h1
        calc _ ≤ (1 + ((n + 1 : ℕ) : ℝ) / 2) / 2 * R * s⁻¹ * (ρ ^ 3 / t ^ 4) :=
              h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
          _ = (1 + ((n + 1 : ℕ) : ℝ) / 2) / 2 * R * ρ ^ 3 * s⁻¹ / t ^ 4 := by ring
      have ht2 : 1 / (8 * s * (t ^ 4 / ρ ^ 2)) * |⟪y_b - p, normal Ω y_b⟫| * ‖y_b - p‖ ^ 2 ≤
          R ^ 3 / 8 * ρ ^ 3 * s⁻¹ / t ^ 4 := by
        have h3 : |⟪y_b - p, normal Ω y_b⟫| * ‖y_b - p‖ ^ 2 ≤ R ^ 3 :=
          (mul_le_mul hA_le (pow_le_pow_left₀ (norm_nonneg _) hp_hi 2) (sq_nonneg _) hR_pos.le).trans_eq (by ring)
        calc 1 / (8 * s * (t ^ 4 / ρ ^ 2)) * |⟪y_b - p, normal Ω y_b⟫| * ‖y_b - p‖ ^ 2
            = 1 / (8 * s * (t ^ 4 / ρ ^ 2)) * (|⟪y_b - p, normal Ω y_b⟫| * ‖y_b - p‖ ^ 2) := by ring
          _ ≤ 1 / (8 * s * (t ^ 4 / ρ ^ 2)) * R ^ 3 := mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = R ^ 3 / 8 * ρ ^ 2 * s⁻¹ / t ^ 4 := by field_simp [hs.ne', ht_pos.ne', hρ_pos.ne']
          _ ≤ R ^ 3 / 8 * ρ ^ 3 * s⁻¹ / t ^ 4 :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ2_le_ρ3 (by positivity)) (by positivity)) ht4_pos.le
      calc _ ≤ ((1 + ((n + 1 : ℕ) : ℝ) / 2) / 2 * R + R ^ 3 / 8) * ρ ^ 3 * s⁻¹ / t ^ 4 := (add_le_add ht1 ht2).trans_eq (by ring)
        _ ≤ K_dt * ρ ^ 3 * s⁻¹ / t ^ 4 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)) ht4_pos.le
    have ht10_le : t ^ 10 ≤ t ^ 6 := pow_le_pow_of_le_one ht_pos.le ht_le1 (by omega)
    calc _ * ‖cGauss (n + 1) ((s : ℂ) * α') (y_b - p)‖
        ≤ (K_dt * ρ ^ 3 * s⁻¹ / t ^ 4) * (C_core * ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * t ^ 14 * W) :=
          mul_le_mul hfac hcG_le (norm_nonneg _) (by positivity)
      _ = (C_core * K_dt) * t ^ 10 * ((ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * ρ ^ 3) * s⁻¹ * W) := by field_simp [ht_pos.ne']
      _ = (C_core * K_dt) * t ^ 10 * (ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * s⁻¹ * W) := by rw [hpow_ρ3]
      _ ≤ (C_core * K_dt) * t ^ 6 * (ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * s⁻¹ * W) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht10_le (mul_nonneg hCcore_pos.le hKdt_nn)) (by positivity)
      _ = (C_core * K_dt) * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * s⁻¹ * t ^ 6 * W := by ring

/-- Helper 2A.2: Single far `cGauss` chart `C^2` & `∂_s` bounds (assembling `single_cGauss_far_core`). -/
private theorem single_cGauss_far_bounds {Ω D : Set (V (n + 1))} (hΩ : Domain Ω) (G : HeatGeom Ω D) :
    ∃ C_s : ℝ, 0 < C_s ∧
      ∀ {α' : ℂ}, 0 < α'.re → gaussLen α' ≤ G.r₁ / 8 →
      ∀ {s : ℝ}, 0 < s → s ≤ 1 →
      ∀ {x y_b p : V (n + 1)}, |sd Ω x| ≤ G.r₁ / 2 → y_b ∈ frontier Ω →
      ∀ (ch : BoundaryChart Ω y_b), ‖iteratedFDeriv ℝ 2 ch.φ 0‖ ≤ G.B 2 →
      G.r₁ / 32 ≤ ‖y_b - p‖ → ‖y_b - p‖ ≤ G.r₁ + 1 →
        let ρ : ℝ := ‖α'‖ / α'.re
        let t : ℝ := Real.sqrt s * gaussLen α'
        let W : ℝ := collarWeight Ω (gaussLen α') x
        let f₀ : V n → ℂ := fun u => cGauss (n + 1) ((s : ℂ) * α') (chartSurf ch u - p)
        let f₁ : V n → ℂ := fun u => fderiv ℝ (fun z => cGauss (n + 1) ((s : ℂ) * α') (z - p))
          (chartSurf ch u) (normal Ω (chartSurf ch u))
        (ContDiffAt ℝ ∞ f₀ 0 ∧ ‖f₀ 0‖ ≤ C_s * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 2) * t ^ 6 * W ∧
          ‖fderiv ℝ f₀ 0‖ ≤ C_s * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 2) * t ^ 6 * W ∧
          ‖iteratedFDeriv ℝ 2 f₀ 0‖ ≤ C_s * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 2) * t ^ 6 * W) ∧
        (ContDiffAt ℝ ∞ f₁ 0 ∧ ‖f₁ 0‖ ≤ C_s * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * t ^ 6 * W ∧
          ‖fderiv ℝ f₁ 0‖ ≤ C_s * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * t ^ 6 * W ∧
          ‖iteratedFDeriv ℝ 2 f₁ 0‖ ≤ C_s * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * t ^ 6 * W) ∧
        ‖α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (y_b - p)‖ ≤
          C_s * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 2) * s⁻¹ * t ^ 6 * W ∧
        ‖fderiv ℝ (fun z => α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (z - p)) y_b (normal Ω y_b)‖ ≤
          C_s * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * s⁻¹ * t ^ 6 * W := by
  obtain ⟨C_core, K_e, hCcore_pos, hKe_ge1, hcore⟩ := single_cGauss_far_core hΩ G
  let R : ℝ := G.r₁ + 1
  have hR_pos : 0 < R := by dsimp only [R]; have := G.hr₁; positivity
  let K_A : ℝ := max R (max (1 + R * G.C_norm) (G.B 2 + 2 * G.C_norm + R * G.C_norm * (1 + G.B 2)))
  let K_dt : ℝ := max (((n + 1 : ℕ) : ℝ) / 2 + R ^ 2 / 4) ((1 + ((n + 1 : ℕ) : ℝ) / 2) / 2 * R + R ^ 3 / 8)
  let C_s : ℝ := C_core * max (max K_e (4 * K_A * K_e)) K_dt
  have hKe_pos : 0 < K_e := by linarith
  have hKA_nn : 0 ≤ K_A := hR_pos.le.trans (le_max_left _ _)
  have hCs_pos : 0 < C_s := by dsimp only [C_s]; positivity
  refine ⟨C_s, hCs_pos, fun {α'} hα hL {s} hs hs1 {x y_b p} hsdx hy_b ch hB2 hp_lo hp_hi => ?_⟩
  intro ρ t W f₀ f₁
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
  have hW_pos : 0 < W := collarWeight_pos _ _ _
  have h2sα : ‖2 * ((s : ℂ) * α')‖ = 2 * t ^ 2 / ρ := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hs.le,
      ht_sq, gaussLen_sq_eq hα]
    dsimp only [ρ]; field_simp [hα.ne', hαn.ne']
  obtain ⟨hcore_exp, hq_cd, hE0, hE1, hE2⟩ := hcore hα hL hs hs1 hsdx hy_b ch hB2 hp_lo hp_hi
  let G0 : ℂ := (4 * (Real.pi : ℂ) * ((s : ℂ) * α')) ^ (-((n + 1 : ℕ) : ℂ) / 2)
  let q : V n → ℂ := fun u => (4 * ((s : ℂ) * α'))⁻¹ * ((‖chartSurf ch u - p‖ ^ 2 : ℝ) : ℂ)
  have hE_cd : ContDiffAt ℝ ∞ (fun u => Complex.exp (-q u)) 0 := hq_cd.neg.cexp
  have hpow_ρ2 : ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * ρ ^ 2 = ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 2) := by
    rw [← Real.rpow_natCast ρ 2, ← Real.rpow_add hρ_pos]; norm_num
  have hpow_ρ3 : ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * ρ ^ 3 = ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) := by
    rw [← Real.rpow_natCast ρ 3, ← Real.rpow_add hρ_pos]; norm_num
  -- Part 1: f₀
  have hf0_eq : f₀ = fun u => G0 * Complex.exp (-q u) := by
    ext u; dsimp only [f₀, G0, q, cGauss]; congr 2; ring
  have hf0_mul := iteratedFDeriv_two_const_mul_bound G0 hE_cd
  have hscale_f0 : ‖G0‖ * (K_e * ρ ^ 2 / t ^ 4 * Real.exp (-(‖y_b - p‖ ^ 2) / (4 * t ^ 2))) ≤
      C_s * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 2) * t ^ 6 * W := by
    have hKe_le : K_e ≤ max (max K_e (4 * K_A * K_e)) K_dt := (le_max_left _ _).trans (le_max_left _ _)
    have ht10_le : t ^ 10 ≤ t ^ 6 := pow_le_pow_of_le_one ht_pos.le ht_le1 (by omega)
    calc ‖G0‖ * (K_e * ρ ^ 2 / t ^ 4 * Real.exp (-(‖y_b - p‖ ^ 2) / (4 * t ^ 2)))
        = K_e * ρ ^ 2 / t ^ 4 * (‖G0‖ * Real.exp (-(‖y_b - p‖ ^ 2) / (4 * t ^ 2))) := by ring
      _ ≤ K_e * ρ ^ 2 / t ^ 4 * (C_core * ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * t ^ 14 * W) :=
          mul_le_mul_of_nonneg_left hcore_exp (by positivity)
      _ = C_core * K_e * (ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * ρ ^ 2) * t ^ 10 * W := by field_simp [ht_pos.ne']
      _ = (C_core * K_e) * t ^ 10 * (ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 2) * W) := by rw [hpow_ρ2]; ring
      _ ≤ C_s * t ^ 6 * (ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 2) * W) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hKe_le hCcore_pos.le) ht10_le (by positivity) (by positivity)) (by positivity)
      _ = C_s * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 2) * t ^ 6 * W := by ring
  have hf0_all : ContDiffAt ℝ ∞ f₀ 0 ∧ ‖f₀ 0‖ ≤ C_s * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 2) * t ^ 6 * W ∧
      ‖fderiv ℝ f₀ 0‖ ≤ C_s * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 2) * t ^ 6 * W ∧
      ‖iteratedFDeriv ℝ 2 f₀ 0‖ ≤ C_s * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 2) * t ^ 6 * W := by
    rw [hf0_eq]
    exact ⟨contDiffAt_const.mul hE_cd,
      by rw [norm_mul]; exact (mul_le_mul_of_nonneg_left hE0 (norm_nonneg G0)).trans hscale_f0,
      hf0_mul.1.trans ((mul_le_mul_of_nonneg_left hE1 (norm_nonneg G0)).trans hscale_f0),
      hf0_mul.2.trans ((mul_le_mul_of_nonneg_left hE2 (norm_nonneg G0)).trans hscale_f0)⟩
  -- Part 2: f₁
  let Ap : V n → ℂ := fun u => ((⟪chartSurf ch u - p, normal Ω (chartSurf ch u)⟫ : ℝ) : ℂ)
  have hAp := chart_inner_pt_C2_bound hΩ G hy_b ch hB2 p hR_pos.le hp_hi
  have hf1_eq : f₁ = fun u => (-G0 / (2 * ((s : ℂ) * α'))) * (Ap u * Complex.exp (-q u)) := by
    ext u; dsimp only [f₁, Ap, G0, q]
    rw [cGauss_fderiv_vec_eq hα hs p (chartSurf ch u) (normal Ω (chartSurf ch u))]
    have hcexp : Complex.exp (-((‖chartSurf ch u - p‖ ^ 2 : ℝ) : ℂ) / (4 * ((s : ℂ) * α'))) =
        Complex.exp (-((4 * ((s : ℂ) * α'))⁻¹ * ((‖chartSurf ch u - p‖ ^ 2 : ℝ) : ℂ))) := by
      congr 1; ring
    unfold cGauss; rw [hcexp]; ring
  have hprod := iteratedFDeriv_two_mul_bound hAp.1 hE_cd hKA_nn hKA_nn hKA_nn
    (by positivity) (by positivity) (by positivity)
    (hAp.2.1.trans (le_max_left _ _)) (hAp.2.2.1.trans ((le_max_left _ _).trans (le_max_right _ _)))
    (hAp.2.2.2.trans ((le_max_right _ _).trans (le_max_right _ _))) hE0 hE1 hE2
  have hf1_mul := iteratedFDeriv_two_const_mul_bound (-G0 / (2 * ((s : ℂ) * α'))) (hAp.1.mul hE_cd)
  have hscale_f1 : ‖-G0 / (2 * ((s : ℂ) * α'))‖ * (4 * K_A * (K_e * ρ ^ 2 / t ^ 4 * Real.exp (-(‖y_b - p‖ ^ 2) / (4 * t ^ 2)))) ≤
      C_s * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * t ^ 6 * W := by
    rw [norm_div, norm_neg, h2sα]
    have hK_le : 4 * K_A * K_e ≤ max (max K_e (4 * K_A * K_e)) K_dt := (le_max_right _ _).trans (le_max_left _ _)
    have ht8_le : t ^ 8 ≤ t ^ 6 := pow_le_pow_of_le_one ht_pos.le ht_le1 (by omega)
    have h24 : 2 * K_A * K_e * ρ ^ 3 ≤ 4 * K_A * K_e * ρ ^ 3 := by
      have : 0 ≤ K_A * K_e * ρ ^ 3 := mul_nonneg (mul_nonneg hKA_nn hKe_pos.le) (pow_nonneg hρ_pos.le 3)
      linarith
    calc ‖G0‖ / (2 * t ^ 2 / ρ) * (4 * K_A * (K_e * ρ ^ 2 / t ^ 4 * Real.exp (-(‖y_b - p‖ ^ 2) / (4 * t ^ 2))))
        = (2 * K_A * K_e * ρ ^ 3) / t ^ 6 * (‖G0‖ * Real.exp (-(‖y_b - p‖ ^ 2) / (4 * t ^ 2))) := by
          field_simp [ht_pos.ne', hρ_pos.ne']; ring
      _ ≤ (4 * K_A * K_e * ρ ^ 3) / t ^ 6 * (C_core * ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * t ^ 14 * W) :=
          mul_le_mul (div_le_div_of_nonneg_right h24 (pow_nonneg ht_pos.le 6))
            hcore_exp (by positivity) (by positivity)
      _ = (C_core * (4 * K_A * K_e)) * t ^ 8 * ((ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * ρ ^ 3) * W) := by
          field_simp [ht_pos.ne']
      _ = (C_core * (4 * K_A * K_e)) * t ^ 8 * (ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * W) := by rw [hpow_ρ3]
      _ ≤ C_s * t ^ 6 * (ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * W) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hK_le hCcore_pos.le) ht8_le (by positivity) (by positivity)) (by positivity)
      _ = C_s * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * t ^ 6 * W := by ring
  have hf1_all : ContDiffAt ℝ ∞ f₁ 0 ∧ ‖f₁ 0‖ ≤ C_s * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * t ^ 6 * W ∧
      ‖fderiv ℝ f₁ 0‖ ≤ C_s * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * t ^ 6 * W ∧
      ‖iteratedFDeriv ℝ 2 f₁ 0‖ ≤ C_s * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * t ^ 6 * W := by
    rw [hf1_eq]
    have hZ_nn : 0 ≤ K_e * ρ ^ 2 / t ^ 4 * Real.exp (-(‖y_b - p‖ ^ 2) / (4 * t ^ 2)) := by positivity
    have hKZ_nn : 0 ≤ K_A * (K_e * ρ ^ 2 / t ^ 4 * Real.exp (-(‖y_b - p‖ ^ 2) / (4 * t ^ 2))) :=
      mul_nonneg hKA_nn hZ_nn
    refine ⟨contDiffAt_const.mul (hAp.1.mul hE_cd), ?_, ?_, ?_⟩
    · rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (hprod.1.trans (by linarith)) (norm_nonneg _)).trans hscale_f1
    · exact hf1_mul.1.trans ((mul_le_mul_of_nonneg_left (hprod.2.1.trans (by linarith)) (norm_nonneg _)).trans hscale_f1)
    · exact hf1_mul.2.trans ((mul_le_mul_of_nonneg_left (hprod.2.2.trans (by linarith)) (norm_nonneg _)).trans hscale_f1)
  -- Part 3: Time derivatives at y_b via single_cGauss_far_dt
  have hcG_le : ‖cGauss (n + 1) ((s : ℂ) * α') (y_b - p)‖ ≤ C_core * ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * t ^ 14 * W := by
    have h1 : ‖cGauss (n + 1) ((s : ℂ) * α') (y_b - p)‖ = ‖G0‖ * Real.exp (-(‖y_b - p‖ ^ 2) / (4 * t ^ 2)) := by
      have h0 := norm_cGauss_scaled (n + 1) hα hs (0 : V (n + 1))
      simp only [cGauss, norm_zero, zero_pow two_ne_zero, Complex.ofReal_zero, neg_zero, zero_div,
        Complex.exp_zero, mul_one, Real.exp_zero] at h0
      rw [norm_cGauss_scaled (n + 1) hα hs (y_b - p), h0, ht_sq, mul_assoc 4 s (gaussLen α' ^ 2)]
    rw [h1]; exact hcore_exp
  have hdt := single_cGauss_far_dt hΩ G hCcore_pos hα hL hs hs1 hy_b hp_hi hcG_le
  have hCK_le : C_core * K_dt ≤ C_s := mul_le_mul_of_nonneg_left (le_max_right _ _) hCcore_pos.le
  refine ⟨hf0_all, hf1_all,
    hdt.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCK_le (by positivity)) (by positivity)) (by positivity)) hW_pos.le),
    hdt.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCK_le (by positivity)) (by positivity)) (by positivity)) hW_pos.le)⟩

/-- Helper 2A.3: Uniform `C^2` bounds along `chartSurf ch` for `locBump G (chartSurf ch u - x)` and
its boundary-normal derivative `u ↦ fderiv ℝ (ofReal ∘ locBump G) (chartSurf ch u - x) (normal Ω (chartSurf ch u))`. -/
private theorem locBump_chart_C2_bounds {Ω D : Set (V (n + 1))} (hΩ : Domain Ω) (G : HeatGeom Ω D) :
    ∃ K_χ : ℝ, 1 ≤ K_χ ∧
      ∀ {x y_b : V (n + 1)}, y_b ∈ frontier Ω → ‖y_b - x‖ ≤ G.r₁ / 2 →
      ∀ (ch : BoundaryChart Ω y_b), ‖iteratedFDeriv ℝ 2 ch.φ 0‖ ≤ G.B 2 →
        let χ_u : V n → ℂ := fun u => ((locBump G (chartSurf ch u - x) : ℝ) : ℂ)
        let dχ_ν : V n → ℂ := fun u => fderiv ℝ (fun z => ((locBump G z : ℝ) : ℂ))
          (chartSurf ch u - x) (normal Ω (chartSurf ch u))
        (ContDiffAt ℝ ∞ χ_u 0 ∧ ‖χ_u 0‖ ≤ K_χ ∧ ‖fderiv ℝ χ_u 0‖ ≤ K_χ ∧ ‖iteratedFDeriv ℝ 2 χ_u 0‖ ≤ K_χ) ∧
        (ContDiffAt ℝ ∞ dχ_ν 0 ∧ ‖dχ_ν 0‖ ≤ K_χ ∧ ‖fderiv ℝ dχ_ν 0‖ ≤ K_χ ∧ ‖iteratedFDeriv ℝ 2 dχ_ν 0‖ ≤ K_χ) := by
  have hloc_cd : ContDiff ℝ ∞ (locBump G : V (n + 1) → ℝ) := (locBump G).contDiff
  have hloc_C : ContDiff ℝ ∞ (fun z : V (n + 1) => ((locBump G z : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hloc_cd
  let F_g : V (n + 1) → V (n + 1) := gradient (locBump G : V (n + 1) → ℝ)
  have hFg_cd : ContDiff ℝ ∞ F_g :=
    (InnerProductSpace.toDual ℝ (V (n + 1))).symm.toContinuousLinearEquiv.contDiff.comp
      (hloc_cd.fderiv_right (by simp))
  obtain ⟨L1₀, hL1₀⟩ := (isCompact_closedBall (0 : V (n + 1)) G.r₁).exists_bound_of_continuousOn
    (hloc_C.fderiv_right (m := (0 : ℕ∞ω)) (by simp)).continuous.continuousOn
  obtain ⟨L2₀, hL2₀⟩ := (isCompact_closedBall (0 : V (n + 1)) G.r₁).exists_bound_of_continuousOn
    (hloc_C.iteratedFDeriv_right (m := 0) (i := 2) (by simp)).continuous.continuousOn
  obtain ⟨G0₀, hG0₀⟩ := (isCompact_closedBall (0 : V (n + 1)) G.r₁).exists_bound_of_continuousOn
    hFg_cd.continuous.continuousOn
  obtain ⟨G1₀, hG1₀⟩ := (isCompact_closedBall (0 : V (n + 1)) G.r₁).exists_bound_of_continuousOn
    (hFg_cd.fderiv_right (m := (0 : ℕ∞ω)) (by simp)).continuous.continuousOn
  obtain ⟨G2₀, hG2₀⟩ := (isCompact_closedBall (0 : V (n + 1)) G.r₁).exists_bound_of_continuousOn
    (hFg_cd.iteratedFDeriv_right (m := 0) (i := 2) (by simp)).continuous.continuousOn
  let M_loc : ℝ := max 1 (max (max L1₀ L2₀) (max G0₀ (max G1₀ G2₀)))
  have hMloc_ge1 : 1 ≤ M_loc := le_max_left _ _
  have hMloc_pos : 0 < M_loc := by linarith
  have hB2_nn : 0 ≤ G.B 2 := G.hB_nn 2
  have hCn : 1 ≤ G.C_norm := G.hC_norm
  let K_χ : ℝ := 4 * M_loc * (1 + G.B 2) * (1 + G.C_norm) * (1 + G.B 2)
  have hKχ_ge1 : 1 ≤ K_χ := by
    dsimp only [K_χ]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
        (by linarith))
      (by linarith)
  refine ⟨K_χ, hKχ_ge1, fun {x y_b} hy_b hxy ch hB2 => ?_⟩
  intro χ_u dχ_ν
  obtain ⟨hγ_cd, hγ1, _, hγ2⟩ := chartSurf_C2_props hΩ hy_b ch (G.hB_nn 2) hB2
  obtain ⟨hν_cd, hν0, hν1, hν2⟩ := chart_normal_C2_bound hΩ G hy_b ch hB2
  have hsub_cd : ContDiff ℝ ∞ (fun u => chartSurf ch u - x) := hγ_cd.sub contDiff_const
  have hsub1 : ‖fderiv ℝ (fun u => chartSurf ch u - x) 0‖ ≤ 1 := by
    have : fderiv ℝ (fun u => chartSurf ch u - x) 0 = fderiv ℝ (chartSurf ch) 0 :=
      ((hγ_cd.differentiable (by simp) 0).hasFDerivAt.sub_const x).fderiv
    rwa [this]
  have hsub2 : ‖iteratedFDeriv ℝ 2 (fun u => chartSurf ch u - x) 0‖ ≤ G.B 2 := by
    have heq : fderiv ℝ (fun u => chartSurf ch u - x) = fderiv ℝ (chartSurf ch) :=
      funext fun u => ((hγ_cd.differentiable (by simp) u).hasFDerivAt.sub_const x).fderiv
    have h2r : ‖iteratedFDeriv ℝ 2 (fun u => chartSurf ch u - x) 0‖ =
        ‖fderiv ℝ (fderiv ℝ (fun u => chartSurf ch u - x)) 0‖ := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
    rw [h2r, heq]
    rwa [show ‖fderiv ℝ (fderiv ℝ (chartSurf ch)) 0‖ = ‖iteratedFDeriv ℝ 2 (chartSurf ch) 0‖ by
      rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]]
  have hybx_mem : y_b - x ∈ closedBall (0 : V (n + 1)) G.r₁ := by
    rw [mem_closedBall, dist_zero_right]; linarith [G.hr₁]
  have hloc1_y : ‖fderiv ℝ (fun z : V (n + 1) => ((locBump G z : ℝ) : ℂ)) (y_b - x)‖ ≤ M_loc :=
    (hL1₀ (y_b - x) hybx_mem).trans (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
  have hloc2_y : ‖iteratedFDeriv ℝ 2 (fun z : V (n + 1) => ((locBump G z : ℝ) : ℂ)) (y_b - x)‖ ≤ M_loc :=
    (hL2₀ (y_b - x) hybx_mem).trans (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
  have hFg0_y : ‖F_g (y_b - x)‖ ≤ M_loc :=
    (hG0₀ (y_b - x) hybx_mem).trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hFg1_y : ‖fderiv ℝ F_g (y_b - x)‖ ≤ M_loc :=
    (hG1₀ (y_b - x) hybx_mem).trans ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hFg2_y : ‖iteratedFDeriv ℝ 2 F_g (y_b - x)‖ ≤ M_loc :=
    (hG2₀ (y_b - x) hybx_mem).trans ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hKχ_ge_MlocB : M_loc * (1 + G.B 2) ≤ K_χ := by
    dsimp only [K_χ]
    have h1 : 1 ≤ (1 + G.C_norm) * (1 + G.B 2) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    calc M_loc * (1 + G.B 2) ≤ 4 * M_loc * (1 + G.B 2) := by nlinarith
      _ = (4 * M_loc * (1 + G.B 2)) * 1 := (mul_one _).symm
      _ ≤ (4 * M_loc * (1 + G.B 2)) * ((1 + G.C_norm) * (1 + G.B 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 4 * M_loc * (1 + G.B 2) * (1 + G.C_norm) * (1 + G.B 2) := by ring
  have hχu_comp := iteratedFDeriv_two_comp_bound hloc_C.contDiffAt hsub_cd.contDiffAt
    (M₁ := M_loc) (M₂ := M_loc) (G₁ := 1) (G₂ := G.B 2) hMloc_pos.le hMloc_pos.le zero_le_one hB2_nn
    (by rw [chartSurf_zero]; exact hloc1_y) (by rw [chartSurf_zero]; exact hloc2_y) hsub1 hsub2
  have hχu_all : ContDiffAt ℝ ∞ χ_u 0 ∧ ‖χ_u 0‖ ≤ K_χ ∧ ‖fderiv ℝ χ_u 0‖ ≤ K_χ ∧ ‖iteratedFDeriv ℝ 2 χ_u 0‖ ≤ K_χ := by
    refine ⟨(hloc_C.comp hsub_cd).contDiffAt, ?_, ?_, ?_⟩
    · dsimp only [χ_u]; rw [Complex.norm_real, Real.norm_of_nonneg (locBump G).nonneg]
      exact (locBump G).le_one.trans hKχ_ge1
    · have h1 : ‖fderiv ℝ χ_u 0‖ ≤ M_loc := hχu_comp.1.trans_eq (mul_one _)
      exact h1.trans ((le_mul_of_one_le_right hMloc_pos.le (by linarith : 1 ≤ 1 + G.B 2)).trans hKχ_ge_MlocB)
    · have : ‖iteratedFDeriv ℝ 2 χ_u 0‖ ≤ M_loc * 1 ^ 2 + M_loc * G.B 2 := hχu_comp.2
      linarith
  -- Express dχ_ν(u) = Complex.ofRealCLM ⟪F_g (chartSurf ch u - x), normal Ω (chartSurf ch u)⟫!
  have hdχ_eq : dχ_ν = Complex.ofRealCLM ∘ fun u => ⟪F_g (chartSurf ch u - x), normal Ω (chartSurf ch u)⟫ := by
    ext u
    dsimp only [dχ_ν, Function.comp_apply, F_g]
    have hd := Complex.ofRealCLM.hasFDerivAt.comp (chartSurf ch u - x)
      ((hloc_cd.differentiable (by simp) (chartSurf ch u - x)).hasFDerivAt)
    change fderiv ℝ (Complex.ofRealCLM ∘ (locBump G : V (n + 1) → ℝ)) (chartSurf ch u - x) (normal Ω (chartSurf ch u)) = _
    rw [hd.fderiv]
    change ((fderiv ℝ (locBump G : V (n + 1) → ℝ) (chartSurf ch u - x) (normal Ω (chartSurf ch u)) : ℝ) : ℂ) =
      ((⟪gradient (locBump G : V (n + 1) → ℝ) (chartSurf ch u - x), normal Ω (chartSurf ch u)⟫ : ℝ) : ℂ)
    congr 1
    simp [gradient]
  have hFg_comp := iteratedFDeriv_two_comp_bound hFg_cd.contDiffAt hsub_cd.contDiffAt
    (M₁ := M_loc) (M₂ := M_loc) (G₁ := 1) (G₂ := G.B 2) hMloc_pos.le hMloc_pos.le zero_le_one hB2_nn
    (by rw [chartSurf_zero]; exact hFg1_y) (by rw [chartSurf_zero]; exact hFg2_y) hsub1 hsub2
  let Gu : V n → V (n + 1) := fun u => F_g (chartSurf ch u - x)
  have hGu_cd : ContDiffAt ℝ ∞ Gu 0 := (hFg_cd.comp hsub_cd).contDiffAt
  have hGu0 : ‖Gu 0‖ ≤ M_loc := by dsimp only [Gu]; rw [chartSurf_zero]; exact hFg0_y
  have hGu1 : ‖fderiv ℝ Gu 0‖ ≤ M_loc := hFg_comp.1.trans_eq (mul_one _)
  have hGu2 : ‖iteratedFDeriv ℝ 2 Gu 0‖ ≤ M_loc * (1 + G.B 2) := hFg_comp.2.trans_eq (by ring)
  have hinner := iteratedFDeriv_two_inner_bound hGu_cd hν_cd hMloc_pos.le hMloc_pos.le (by positivity)
    zero_le_one (by linarith) (by positivity) hGu0 hGu1 hGu2 (le_of_eq hν0) hν1 hν2
  have hreal_cd : ContDiffAt ℝ ∞ (fun u => ⟪Gu u, (normal Ω ∘ chartSurf ch) u⟫) 0 := hGu_cd.inner ℝ hν_cd
  have hL_norm : ‖Complex.ofRealCLM‖ ≤ 1 := Complex.ofRealCLM.opNorm_le_bound zero_le_one fun r => by simp
  have hcomp := iteratedFDeriv_two_clm_comp_bound Complex.ofRealCLM hreal_cd
  have h1_le_B2 : 1 ≤ 1 + G.B 2 := by linarith
  have h1_le_Cn : 1 ≤ 1 + G.C_norm := by linarith
  have hprod_ge1 : 1 ≤ (1 + G.B 2) * (1 + G.B 2) := one_le_mul_of_one_le_of_one_le h1_le_B2 h1_le_B2
  have hprod2_ge1 : 1 ≤ (1 + G.C_norm) * (1 + G.B 2) := one_le_mul_of_one_le_of_one_le h1_le_Cn h1_le_B2
  have hM_B_le : M_loc * (1 + G.B 2) ≤ M_loc * (1 + G.B 2) * (1 + G.C_norm) * (1 + G.B 2) := by
    calc M_loc * (1 + G.B 2) = (M_loc * (1 + G.B 2)) * 1 := (mul_one _).symm
      _ ≤ (M_loc * (1 + G.B 2)) * ((1 + G.C_norm) * (1 + G.B 2)) := mul_le_mul_of_nonneg_left hprod2_ge1 (by positivity)
      _ = M_loc * (1 + G.B 2) * (1 + G.C_norm) * (1 + G.B 2) := by ring
  have hM_Cn_le : M_loc * G.C_norm ≤ M_loc * (1 + G.B 2) * (1 + G.C_norm) * (1 + G.B 2) := by
    calc M_loc * G.C_norm ≤ M_loc * (1 + G.C_norm) := mul_le_mul_of_nonneg_left (by linarith) hMloc_pos.le
      _ = (M_loc * (1 + G.C_norm)) * 1 := (mul_one _).symm
      _ ≤ (M_loc * (1 + G.C_norm)) * ((1 + G.B 2) * (1 + G.B 2)) := mul_le_mul_of_nonneg_left hprod_ge1 (by positivity)
      _ = M_loc * (1 + G.B 2) * (1 + G.C_norm) * (1 + G.B 2) := by ring
  have hM_CnB_le : M_loc * (G.C_norm * (1 + G.B 2)) ≤ M_loc * (1 + G.B 2) * (1 + G.C_norm) * (1 + G.B 2) := by
    have h1 : M_loc * G.C_norm ≤ M_loc * (1 + G.C_norm) := mul_le_mul_of_nonneg_left (by linarith) hMloc_pos.le
    calc M_loc * (G.C_norm * (1 + G.B 2)) = (M_loc * G.C_norm) * (1 + G.B 2) := by ring
      _ ≤ (M_loc * (1 + G.C_norm)) * (1 + G.B 2) := mul_le_mul_of_nonneg_right h1 (by linarith)
      _ = (M_loc * (1 + G.C_norm) * (1 + G.B 2)) * 1 := (mul_one _).symm
      _ ≤ (M_loc * (1 + G.C_norm) * (1 + G.B 2)) * (1 + G.B 2) := mul_le_mul_of_nonneg_left h1_le_B2 (by positivity)
      _ = M_loc * (1 + G.B 2) * (1 + G.C_norm) * (1 + G.B 2) := by ring
  rw [hdχ_eq]
  refine ⟨hχu_all, Complex.ofRealCLM.contDiff.contDiffAt.comp 0 hreal_cd, ?_, ?_, ?_⟩
  · change ‖((⟪Gu 0, (normal Ω ∘ chartSurf ch) 0⟫ : ℝ) : ℂ)‖ ≤ K_χ
    rw [Complex.norm_real, Real.norm_eq_abs]
    have h1 : M_loc * 1 ≤ M_loc * (1 + G.B 2) := mul_le_mul_of_nonneg_left h1_le_B2 hMloc_pos.le
    exact hinner.1.trans (h1.trans hKχ_ge_MlocB)
  · have h1 := hcomp.1.trans ((mul_le_mul hL_norm hinner.2.1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    have hM_le : M_loc ≤ M_loc * (1 + G.B 2) := le_mul_of_one_le_right hMloc_pos.le h1_le_B2
    have hsum : M_loc * 1 + M_loc * G.C_norm ≤ K_χ := by
      dsimp only [K_χ]
      have hpos : 0 ≤ M_loc * (1 + G.B 2) * (1 + G.C_norm) * (1 + G.B 2) := by positivity
      linarith [hM_le.trans hM_B_le, hM_Cn_le]
    exact h1.trans hsum
  · have h2 := hcomp.2.trans ((mul_le_mul hL_norm hinner.2.2 (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    have hsum : M_loc * (1 + G.B 2) * 1 + 2 * M_loc * G.C_norm + M_loc * (G.C_norm * (1 + G.B 2)) ≤ K_χ := by
      dsimp only [K_χ]
      linarith [hM_B_le, hM_Cn_le, hM_CnB_le]
    exact h2.trans hsum

/-- **Subcase 2A (Far / Annulus Trace Bounds)**: when `x ∈ Ω`, `y_b ∈ frontier Ω`,
`‖y_b - x‖ ≤ G.r₁ / 2`, and (`G.r₁ / 4 ≤ sd Ω x` or `G.r₁ / 4 ≤ ‖y_b - x‖`),
the boundary trace `g_y(u) = partTraceVal Ω D (heatParamBase G α' s x) (chartSurf ch u)`
has `C^2` norms `≤ C_far * ρ^{d/2 + 3} * t^6 * collarWeight Ω L x`, and
`‖partTraceVal Ω D (heatParamBaseDt G α' s x) y_b‖ ≤ C_far * ρ^{d/2 + 3} * s⁻¹ * t^6 * collarWeight Ω L x`! -/
theorem exists_trace_far_bound {Ω D : Set (V (n + 1))} (hΩ : Domain Ω) (G : HeatGeom Ω D) :
    ∃ C_far : ℝ, 0 < C_far ∧
      ∀ {α' : ℂ}, 0 < α'.re → gaussLen α' ≤ G.r₁ / 8 →
      ∀ {s : ℝ}, 0 < s → s ≤ 1 →
      ∀ {x y_b : V (n + 1)}, x ∈ Ω → y_b ∈ frontier Ω → ‖y_b - x‖ ≤ G.r₁ / 2 →
      (G.r₁ / 4 ≤ sd Ω x ∨ G.r₁ / 4 ≤ ‖y_b - x‖) →
      ∀ (ch : BoundaryChart Ω y_b), ‖iteratedFDeriv ℝ 2 ch.φ 0‖ ≤ G.B 2 →
        let ρ : ℝ := ‖α'‖ / α'.re
        let t : ℝ := Real.sqrt s * gaussLen α'
        let W : ℝ := collarWeight Ω (gaussLen α') x
        let g_y : V n → ℂ := fun u => partTraceVal Ω D (heatParamBase G α' s x) (chartSurf ch u)
        ‖g_y 0‖ ≤ C_far * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * t ^ 6 * W ∧
        ‖fderiv ℝ g_y 0‖ ≤ C_far * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * t ^ 6 * W ∧
        ‖iteratedFDeriv ℝ 2 g_y 0‖ ≤ C_far * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * t ^ 6 * W ∧
        ‖partTraceVal Ω D (heatParamBaseDt G α' s x) y_b‖ ≤
          C_far * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * s⁻¹ * t ^ 6 * W := by
  obtain ⟨C_s, hCs_pos, hsingle⟩ := single_cGauss_far_bounds hΩ G
  obtain ⟨K_χ, hKχ_ge1, hloc_ch⟩ := locBump_chart_C2_bounds hΩ G
  have hKχ_pos : 0 < K_χ := by linarith
  let C_far : ℝ := 16 * K_χ * C_s
  refine ⟨C_far, by positivity, fun {α'} hα hL {s} hs hs1 {x y_b} hx hy_b hxy hfar ch hB2 => ?_⟩
  intro ρ t W g_y
  have hα0 : α' ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hα; linarith
  have hρ_ge1 : 1 ≤ ρ := by dsimp only [ρ]; rw [one_le_div hα]; exact Complex.re_le_norm α'
  have hL_pos : 0 < gaussLen α' := gaussLen_pos hα
  have ht_pos : 0 < t := mul_pos (Real.sqrt_pos.mpr hs) hL_pos
  have hW_pos : 0 < W := collarWeight_pos _ _ _
  have hsd_pos : 0 < sd Ω x := (sd_positive hΩ.2.2.1 (Collar.exterior_nonempty hΩ)).mpr hx
  have hsd_le_xy : sd Ω x ≤ ‖y_b - x‖ := by
    have hyc : y_b ∈ Ωᶜ := fun h => hy_b.2 (by rwa [hΩ.2.2.1.interior_eq])
    rw [sd_inside hx, ← dist_eq_norm, dist_comm]; exact infDist_le_dist_of_mem hyc
  have hsd_le_half : sd Ω x ≤ G.r₁ / 2 := hsd_le_xy.trans hxy
  have hsd_abs : |sd Ω x| ≤ G.r₁ / 2 := by rw [abs_of_pos hsd_pos]; exact hsd_le_half
  have hsd_rc : |sd Ω x| ≤ G.r_c := hsd_abs.trans (by linarith [G.hr₁_rc, G.hr₁])
  have hybx_lo : G.r₁ / 32 ≤ ‖y_b - x‖ := by rcases hfar with h1 | h2 <;> linarith [G.hr₁]
  have href_lo : G.r₁ / 32 ≤ ‖y_b - reflectPt Ω x‖ := by
    rcases hfar with h1 | h2
    · exact (by linarith [G.hr₁] : G.r₁ / 32 ≤ sd Ω x / 2).trans
        (reflectPt_dist_ge_half_sd hΩ G hx hsd_le_half (frontier_subset_closure hy_b) hxy)
    · exact reflectPt_dist_ge_r1_div_32 hΩ G hx hsd_le_half (frontier_subset_closure hy_b) h2 hxy
  have href_hi : ‖y_b - reflectPt Ω x‖ ≤ G.r₁ + 1 := by
    have hsub : y_b - reflectPt Ω x = (y_b - x) - (2 * sd Ω x) • normal Ω x := by unfold reflectPt; module
    rw [hsub]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, (G.hcol x hsd_rc).2.1, mul_one, Real.norm_of_nonneg (by positivity)]
    linarith [G.hr₁_one]
  have hb1 := hsingle hα hL hs hs1 hsd_abs hy_b ch hB2 hybx_lo (by linarith [G.hr₁])
  have hb2 := hsingle hα hL hs hs1 hsd_abs hy_b ch hB2 href_lo href_hi
  obtain ⟨hχu_all, hdχ_all⟩ := hloc_ch hy_b hxy ch hB2
  let c₂ : ℂ := ((colBump G (sd Ω x) * partSign D (retract Ω x) : ℝ) : ℂ)
  have hc2_le : ‖c₂‖ ≤ 1 := by
    dsimp only [c₂]; rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have ha : |colBump G (sd Ω x)| ≤ 1 := by rw [abs_of_nonneg (colBump G).nonneg]; exact (colBump G).le_one
    have hb : |partSign D (retract Ω x)| ≤ 1 := by unfold partSign; split_ifs <;> norm_num
    exact (mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have hρ_pow_le : ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 2) ≤ ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) :=
    Real.rpow_le_rpow_of_exponent_le hρ_ge1 (by linarith)
  let B_val : ℝ := C_s * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * t ^ 6 * W
  have hBval_nn : 0 ≤ B_val := by dsimp only [B_val]; positivity
  have hB12 : C_s * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 2) * t ^ 6 * W ≤ B_val :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ_pow_le hCs_pos.le) (by positivity)) hW_pos.le
  -- Combined g₀ = G₁ + c₂ G₂ and g₁ = ∂_ν G₁ + c₂ ∂_ν G₂
  let g₀ : V n → ℂ := fun u => cGauss (n + 1) ((s : ℂ) * α') (chartSurf ch u - x) +
    c₂ * cGauss (n + 1) ((s : ℂ) * α') (chartSurf ch u - reflectPt Ω x)
  let g₁ : V n → ℂ := fun u => fderiv ℝ (fun z => cGauss (n + 1) ((s : ℂ) * α') (z - x)) (chartSurf ch u) (normal Ω (chartSurf ch u)) +
    c₂ * fderiv ℝ (fun z => cGauss (n + 1) ((s : ℂ) * α') (z - reflectPt Ω x)) (chartSurf ch u) (normal Ω (chartSurf ch u))
  have hg₀_cd : ContDiffAt ℝ ∞ g₀ 0 := hb1.1.1.add ((contDiffAt_const (c := c₂)).mul hb2.1.1)
  have hg₁_cd : ContDiffAt ℝ ∞ g₁ 0 := hb1.2.1.1.add ((contDiffAt_const (c := c₂)).mul hb2.2.1.1)
  have hg₀_0 : ‖g₀ 0‖ ≤ 2 * B_val := by
    refine (norm_add_le _ _).trans ?_; rw [norm_mul c₂]
    have h2' := (mul_le_mul hc2_le (hb2.1.2.1.trans hB12) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    linarith [hb1.1.2.1.trans hB12]
  have hg₀_1 : ‖fderiv ℝ g₀ 0‖ ≤ 2 * B_val := by
    have ha := iteratedFDeriv_two_add_bound hb1.1.1 ((contDiffAt_const (c := c₂)).mul hb2.1.1)
    have hm := iteratedFDeriv_two_const_mul_bound c₂ hb2.1.1
    have h2' := hm.1.trans ((mul_le_mul hc2_le (hb2.1.2.2.1.trans hB12) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    linarith [ha.1, hb1.1.2.2.1.trans hB12]
  have hg₀_2 : ‖iteratedFDeriv ℝ 2 g₀ 0‖ ≤ 2 * B_val := by
    have ha := iteratedFDeriv_two_add_bound hb1.1.1 ((contDiffAt_const (c := c₂)).mul hb2.1.1)
    have hm := iteratedFDeriv_two_const_mul_bound c₂ hb2.1.1
    have h2' := hm.2.trans ((mul_le_mul hc2_le (hb2.1.2.2.2.trans hB12) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    linarith [ha.2, hb1.1.2.2.2.trans hB12]
  have hg₁_0 : ‖g₁ 0‖ ≤ 2 * B_val := by
    refine (norm_add_le _ _).trans ?_; rw [norm_mul c₂]
    have h2' := (mul_le_mul hc2_le hb2.2.1.2.1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    linarith [hb1.2.1.2.1]
  have hg₁_1 : ‖fderiv ℝ g₁ 0‖ ≤ 2 * B_val := by
    have ha := iteratedFDeriv_two_add_bound hb1.2.1.1 ((contDiffAt_const (c := c₂)).mul hb2.2.1.1)
    have hm := iteratedFDeriv_two_const_mul_bound c₂ hb2.2.1.1
    have h2' := hm.1.trans ((mul_le_mul hc2_le hb2.2.1.2.2.1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    linarith [ha.1, hb1.2.1.2.2.1]
  have hg₁_2 : ‖iteratedFDeriv ℝ 2 g₁ 0‖ ≤ 2 * B_val := by
    have ha := iteratedFDeriv_two_add_bound hb1.2.1.1 ((contDiffAt_const (c := c₂)).mul hb2.2.1.1)
    have hm := iteratedFDeriv_two_const_mul_bound c₂ hb2.2.1.1
    have h2' := hm.2.trans ((mul_le_mul hc2_le hb2.2.1.2.2.2 (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    linarith [ha.2, hb1.2.1.2.2.2]
  -- Time derivative bound at y_b
  have hloc_C : ContDiff ℝ ∞ (fun z : V (n + 1) => ((locBump G z : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (locBump G).contDiff
  have hdt_split : ‖partTraceVal Ω D (heatParamBaseDt G α' s x) y_b‖ ≤
      C_far * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * s⁻¹ * t ^ 6 * W := by
    let B_dt : ℝ := C_s * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * s⁻¹ * t ^ 6 * W
    have hBdt_nn : 0 ≤ B_dt := by dsimp only [B_dt]; positivity
    have hBdt12 : C_s * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 2) * s⁻¹ * t ^ 6 * W ≤ B_dt :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hρ_pow_le hCs_pos.le) (by positivity)) (by positivity)) hW_pos.le
    have hloc0_le : ‖((locBump G (y_b - x) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (locBump G).nonneg]; exact (locBump G).le_one
    unfold partTraceVal
    split_ifs with hyD
    · unfold heatParamBaseDt
      have hrew : ((locBump G (y_b - x) : ℝ) : ℂ) * (α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (y_b - x)) +
          ((colBump G (sd Ω x) * locBump G (y_b - x) * partSign D (retract Ω x) : ℝ) : ℂ) *
            (α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (y_b - reflectPt Ω x)) =
          ((locBump G (y_b - x) : ℝ) : ℂ) * (α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (y_b - x) +
            c₂ * (α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (y_b - reflectPt Ω x))) := by
        dsimp only [c₂]; push_cast; ring
      rw [hrew, norm_mul]
      have hsum : ‖α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (y_b - x) +
          c₂ * (α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (y_b - reflectPt Ω x))‖ ≤ 2 * B_dt := by
        refine (norm_add_le _ _).trans ?_; rw [norm_mul c₂]
        have h2' := (mul_le_mul hc2_le (hb2.2.2.1.trans hBdt12) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        linarith [hb1.2.2.1.trans hBdt12]
      have h1 : 1 * (2 * B_dt) ≤ C_far * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * s⁻¹ * t ^ 6 * W := by
        dsimp only [C_far, B_dt]; nlinarith
      exact (mul_le_mul hloc0_le hsum (norm_nonneg _) zero_le_one).trans h1
    · let χz : Func (n + 1) := fun z => ((locBump G (z - x) : ℝ) : ℂ)
      let gdt : Func (n + 1) := fun z => α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (z - x) +
        c₂ * (α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (z - reflectPt Ω x))
      have heq_dt : heatParamBaseDt G α' s x = χz * gdt := by
        ext z; unfold heatParamBaseDt; simp only [Pi.mul_apply, χz, gdt, c₂]; push_cast; ring
      rw [heq_dt]
      have hdχ : HasFDerivAt χz (fderiv ℝ (fun z => ((locBump G z : ℝ) : ℂ)) (y_b - x)) y_b := by
        have h1 := (hloc_C.differentiable (by simp) (y_b - x)).hasFDerivAt.comp y_b ((hasFDerivAt_id y_b).sub_const x)
        refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_fderiv ?_
        ext v; simp
      have hlg_cd : ContDiff ℝ ∞ (fun z : V (n + 1) => α' * lap (cGauss (n + 1) ((s : ℂ) * α')) z) :=
        contDiff_const.mul (smooth_lap (cGauss_contDiff (n + 1) ((s : ℂ) * α')))
      have hdg1 := (hlg_cd.comp (contDiff_id.sub (contDiff_const (c := x))) |>.differentiable (by simp) y_b).hasFDerivAt
      have hdg2 := (hlg_cd.comp (contDiff_id.sub (contDiff_const (c := reflectPt Ω x))) |>.differentiable (by simp) y_b).hasFDerivAt
      have hdgdt : HasFDerivAt gdt (fderiv ℝ (fun z => α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (z - x)) y_b +
          c₂ • fderiv ℝ (fun z => α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (z - reflectPt Ω x)) y_b) y_b :=
        hdg1.fun_add (hdg2.const_mul c₂)
      rw [(hdχ.mul hdgdt).fderiv]
      change ‖χz y_b * (fderiv ℝ (fun z => α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (z - x)) y_b (normal Ω y_b) +
          c₂ * fderiv ℝ (fun z => α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (z - reflectPt Ω x)) y_b (normal Ω y_b)) +
        gdt y_b * fderiv ℝ (fun z => ((locBump G z : ℝ) : ℂ)) (y_b - x) (normal Ω y_b)‖ ≤ _
      refine (norm_add_le _ _).trans ?_
      have ht1 : ‖χz y_b * (fderiv ℝ (fun z => α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (z - x)) y_b (normal Ω y_b) +
          c₂ * fderiv ℝ (fun z => α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (z - reflectPt Ω x)) y_b (normal Ω y_b))‖ ≤ 2 * B_dt := by
        rw [norm_mul]
        have hsum : ‖fderiv ℝ (fun z => α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (z - x)) y_b (normal Ω y_b) +
            c₂ * fderiv ℝ (fun z => α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (z - reflectPt Ω x)) y_b (normal Ω y_b)‖ ≤ 2 * B_dt := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul c₂]
          have h2' := (mul_le_mul hc2_le hb2.2.2.2 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
          linarith [hb1.2.2.2]
        exact (mul_le_mul hloc0_le hsum (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      have ht2 : ‖gdt y_b * fderiv ℝ (fun z => ((locBump G z : ℝ) : ℂ)) (y_b - x) (normal Ω y_b)‖ ≤ 2 * K_χ * B_dt := by
        rw [norm_mul]
        have hgdt_le : ‖gdt y_b‖ ≤ 2 * B_dt := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul c₂]
          have h2' := (mul_le_mul hc2_le (hb2.2.2.1.trans hBdt12) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
          linarith [hb1.2.2.1.trans hBdt12]
        have hloc_v : ‖fderiv ℝ (fun z => ((locBump G z : ℝ) : ℂ)) (y_b - x) (normal Ω y_b)‖ ≤ K_χ := by
          have := hdχ_all.2.1; simpa [chartSurf_zero] using this
        calc ‖gdt y_b‖ * ‖fderiv ℝ (fun z => ((locBump G z : ℝ) : ℂ)) (y_b - x) (normal Ω y_b)‖
            ≤ (2 * B_dt) * K_χ := mul_le_mul hgdt_le hloc_v (norm_nonneg _) (by positivity)
          _ = 2 * K_χ * B_dt := by ring
      dsimp only [C_far, B_dt]; nlinarith
  -- Local constancy of chartSurf ch u ∈ D near u = 0!
  obtain ⟨hγ_cd, _, _, _⟩ := chartSurf_C2_props hΩ hy_b ch (G.hB_nn 2) hB2
  have hsep_ev : ∀ᶠ u : V n in 𝓝 (0 : V n),
      chartSurf ch u ∈ frontier Ω ∧ (chartSurf ch u ∈ D ↔ y_b ∈ D) := by
    have hcont : ContinuousAt (chartSurf ch) 0 := hγ_cd.continuous.continuousAt
    have h1 : ∀ᶠ u : V n in 𝓝 (0 : V n), ‖u‖ < ch.r :=
      continuous_norm.continuousAt.eventually (gt_mem_nhds (by simpa using ch.hr_pos))
    have h2 : ∀ᶠ u : V n in 𝓝 (0 : V n), |ch.φ u| < ch.r :=
      ch.hφ_smooth.continuous.abs.continuousAt.eventually (gt_mem_nhds (by simpa [ch.hφ_zero] using ch.hr_pos))
    have h3 : ∀ᶠ u : V n in 𝓝 (0 : V n), ‖chartSurf ch u - y_b‖ < G.δ_sep :=
      (hcont.sub continuousAt_const).norm.eventually (gt_mem_nhds (by simpa [chartSurf_zero] using G.hδ_sep))
    filter_upwards [h1, h2, h3] with u hu1 hu2 hu3
    have hfr : chartSurf ch u ∈ frontier Ω :=
      (ch.hmem_fr u (by rw [mem_ball, dist_zero_right]; exact hu1) (ch.φ u) (abs_lt.mp hu2)).mpr rfl
    refine ⟨hfr, ?_⟩
    constructor
    · intro huD; by_contra hyD; have hge := G.hsep (chartSurf ch u) huD y_b ⟨hy_b, hyD⟩; linarith
    · intro hyD; by_contra huD; have hge := G.hsep y_b hyD (chartSurf ch u) ⟨hfr, huD⟩; rw [norm_sub_rev] at hge; linarith
  let χ_u : V n → ℂ := fun u => ((locBump G (chartSurf ch u - x) : ℝ) : ℂ)
  let dχ_ν : V n → ℂ := fun u => fderiv ℝ (fun z => ((locBump G z : ℝ) : ℂ)) (chartSurf ch u - x) (normal Ω (chartSurf ch u))
  have hCfar_eq : C_far * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * t ^ 6 * W = 16 * K_χ * B_val := by
    dsimp only [C_far, B_val]; ring
  have hKB_nn : 0 ≤ K_χ * B_val := mul_nonneg hKχ_pos.le hBval_nn
  by_cases hyD : y_b ∈ D
  · have hgy_ev : g_y =ᶠ[𝓝 (0 : V n)] fun u => χ_u u * g₀ u := by
      filter_upwards [hsep_ev] with u ⟨_, hiff⟩
      dsimp only [g_y, partTraceVal, χ_u, g₀, c₂]
      simp only [hiff.mpr hyD, ↓reduceIte]
      unfold heatParamBase; push_cast; ring
    have hprod := iteratedFDeriv_two_mul_bound hχu_all.1 hg₀_cd hKχ_pos.le hKχ_pos.le hKχ_pos.le
      (by positivity) (by positivity) (by positivity)
      hχu_all.2.1 hχu_all.2.2.1 hχu_all.2.2.2 hg₀_0 hg₀_1 hg₀_2
    refine ⟨?_, ?_, ?_, hdt_split⟩
    · rw [hgy_ev.eq_of_nhds, hCfar_eq]
      exact hprod.1.trans (by linarith)
    · rw [hgy_ev.fderiv_eq, hCfar_eq]
      exact hprod.2.1.trans (by linarith)
    · rw [(hgy_ev.iteratedFDeriv ℝ 2).eq_of_nhds, hCfar_eq]
      exact hprod.2.2.trans (by linarith)
  · have hgy_ev : g_y =ᶠ[𝓝 (0 : V n)] fun u => χ_u u * g₁ u + dχ_ν u * g₀ u := by
      filter_upwards [hsep_ev] with u ⟨_, hiff⟩
      have huD : chartSurf ch u ∉ D := fun h => hyD (hiff.mp h)
      dsimp only [g_y, partTraceVal]; simp only [huD, ↓reduceIte]
      let χz : Func (n + 1) := fun z => ((locBump G (z - x) : ℝ) : ℂ)
      let gcomb : Func (n + 1) := fun z => cGauss (n + 1) ((s : ℂ) * α') (z - x) +
        c₂ * cGauss (n + 1) ((s : ℂ) * α') (z - reflectPt Ω x)
      have hbase_eq : heatParamBase G α' s x = χz * gcomb := by
        ext z; unfold heatParamBase; simp only [Pi.mul_apply, χz, gcomb, c₂]; push_cast; ring
      rw [hbase_eq]
      have hdχ : HasFDerivAt χz (fderiv ℝ (fun z => ((locBump G z : ℝ) : ℂ)) (chartSurf ch u - x)) (chartSurf ch u) := by
        have h1 := (hloc_C.differentiable (by simp) (chartSurf ch u - x)).hasFDerivAt.comp (chartSurf ch u)
          ((hasFDerivAt_id (chartSurf ch u)).sub_const x)
        refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_fderiv ?_
        ext v; simp
      have hdg1 := (((cGauss_contDiff (n + 1) ((s : ℂ) * α')).comp (contDiff_id.sub (contDiff_const (c := x)))).differentiable (by simp) (chartSurf ch u)).hasFDerivAt
      have hdg2 := (((cGauss_contDiff (n + 1) ((s : ℂ) * α')).comp (contDiff_id.sub (contDiff_const (c := reflectPt Ω x)))).differentiable (by simp) (chartSurf ch u)).hasFDerivAt
      have hdg : HasFDerivAt gcomb
          (fderiv ℝ (fun z => cGauss (n + 1) ((s : ℂ) * α') (z - x)) (chartSurf ch u) +
            c₂ • fderiv ℝ (fun z => cGauss (n + 1) ((s : ℂ) * α') (z - reflectPt Ω x)) (chartSurf ch u))
          (chartSurf ch u) :=
        (hdg1.fun_add (hdg2.const_mul c₂)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      rw [(hdχ.mul hdg).fderiv]
      change χ_u u * g₁ u + g₀ u * dχ_ν u = χ_u u * g₁ u + dχ_ν u * g₀ u; ring
    have hp1 := iteratedFDeriv_two_mul_bound hχu_all.1 hg₁_cd hKχ_pos.le hKχ_pos.le hKχ_pos.le
      (by positivity) (by positivity) (by positivity)
      hχu_all.2.1 hχu_all.2.2.1 hχu_all.2.2.2 hg₁_0 hg₁_1 hg₁_2
    have hp2 := iteratedFDeriv_two_mul_bound hdχ_all.1 hg₀_cd hKχ_pos.le hKχ_pos.le hKχ_pos.le
      (by positivity) (by positivity) (by positivity)
      hdχ_all.2.1 hdχ_all.2.2.1 hdχ_all.2.2.2 hg₀_0 hg₀_1 hg₀_2
    have hadd := iteratedFDeriv_two_add_bound (hχu_all.1.mul hg₁_cd) (hdχ_all.1.mul hg₀_cd)
    refine ⟨?_, ?_, ?_, hdt_split⟩
    · rw [hgy_ev.eq_of_nhds, hCfar_eq]
      exact (norm_add_le _ _).trans ((add_le_add hp1.1 hp2.1).trans (by linarith))
    · rw [hgy_ev.fderiv_eq, hCfar_eq]
      exact hadd.1.trans ((add_le_add hp1.2.1 hp2.2.1).trans (by linarith))
    · rw [(hgy_ev.iteratedFDeriv ℝ 2).eq_of_nhds, hCfar_eq]
      exact hadd.2.trans ((add_le_add hp1.2.2 hp2.2.2).trans (by linarith))

end Weyl.Dyn
