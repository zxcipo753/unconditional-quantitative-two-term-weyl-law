module

public import TwoTermWeylLawLean.R10DynHeatDuhamel

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal BigOperators ComplexConjugate Classical

namespace Weyl.Dyn

open Dirichlet Boundary MeasureId GaussDiv

variable {d n : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d}

/-! ## Section 1: Elementary Gaussian moment, tail, and factorization helpers -/

private theorem r_mul_exp_neg_sq_le {r : ℝ} (_hr : 0 ≤ r) :
    r * Real.exp (-(r ^ 2)) ≤ 1 := by
  have h1 : r ≤ 1 + r ^ 2 := by nlinarith [sq_nonneg (r - 1 / 2)]
  have h2 : 1 + r ^ 2 ≤ Real.exp (r ^ 2) := by linarith [Real.add_one_le_exp (r ^ 2)]
  rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
  exact h1.trans h2

private theorem sq_mul_exp_neg_sq_le {r : ℝ} (_hr : 0 ≤ r) :
    r ^ 2 * Real.exp (-(r ^ 2)) ≤ 1 := by
  have h1 : r ^ 2 ≤ 1 + r ^ 2 := by linarith
  have h2 : 1 + r ^ 2 ≤ Real.exp (r ^ 2) := by linarith [Real.add_one_le_exp (r ^ 2)]
  rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
  exact h1.trans h2

private theorem integrable_real_of_continuous {Ω : Set (V d)} (hΩ : Domain Ω)
    {f : V d → ℝ} (hf : Continuous f) : Integrable f (dx Ω) := by
  have := finite_dx hΩ.2.2.2.1
  obtain ⟨M, hM⟩ := hΩ.2.2.2.1.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  exact (integrable_const M).mono' hf.aestronglyMeasurable
    ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun x hx => hM x (subset_closure hx))

/-- Exact norm formula for `cGauss d (α / 2) z` in terms of `‖α‖` and `gaussLen α`. -/
theorem norm_cGauss_half (d : ℕ) {α : ℂ} (hα : 0 < α.re) (z : V d) :
    ‖cGauss d (α / 2) z‖ =
      (2 * Real.pi * ‖α‖) ^ (-(d : ℝ) / 2) * Real.exp (-(‖z‖ ^ 2) / (2 * gaussLen α ^ 2)) := by
  have hα0 : α ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hα; linarith
  have hαn : 0 < ‖α‖ := norm_pos_iff.mpr hα0
  have hα2 : 0 < (α / 2).re := by simp [hα]
  rw [norm_cGauss d hα2 z]
  have h4n : 4 * Real.pi * ‖α / 2‖ = 2 * Real.pi * ‖α‖ := by
    rw [norm_div, Complex.norm_ofNat]; ring
  have hre : (α / 2).re = α.re / 2 := by simp
  have hnorm2 : ‖α / 2‖ = ‖α‖ / 2 := by rw [norm_div, Complex.norm_ofNat]
  rw [h4n]; congr 2
  rw [hre, hnorm2, gaussLen_sq_eq hα]
  field_simp [hα.ne', hαn.ne']; ring

/-- Gaussian moment bounds `∫ ‖v‖^p exp(-c ‖v‖^2 / L^2) dv ≤ C * L^(d + p)` for `p = 1, 2`. -/
theorem integrable_and_integral_norm_mul_exp_neg_div (d : ℕ) {c L : ℝ} (hc : 0 < c) (hL : 0 < L) :
    Integrable (fun v : V d => ‖v‖ * Real.exp (-c * ‖v‖ ^ 2 / L ^ 2)) volume ∧
    (∫ v : V d, ‖v‖ * Real.exp (-c * ‖v‖ ^ 2 / L ^ 2)) ≤
      (Real.sqrt (2 / c) * (2 * Real.pi / c) ^ ((d : ℝ) / 2)) * L ^ (d + 1) := by
  have hpt : ∀ v : V d, ‖v‖ * Real.exp (-c * ‖v‖ ^ 2 / L ^ 2) ≤
      (Real.sqrt (2 / c) * L) * Real.exp (-(c / 2) * ‖v‖ ^ 2 / L ^ 2) := fun v => by
    let r : ℝ := Real.sqrt (c / 2) * ‖v‖ / L
    have hr_nn : 0 ≤ r := by dsimp only [r]; positivity
    have hr_sq : r ^ 2 = (c / 2) * ‖v‖ ^ 2 / L ^ 2 := by
      dsimp only [r]; rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have hexp_sp : Real.exp (-c * ‖v‖ ^ 2 / L ^ 2) =
        Real.exp (-(r ^ 2)) * Real.exp (-(c / 2) * ‖v‖ ^ 2 / L ^ 2) := by
      rw [← Real.exp_add, hr_sq]; congr 1; ring
    have hv_eq : ‖v‖ = (Real.sqrt (2 / c) * L) * r := by
      dsimp only [r]
      have hprod : Real.sqrt (2 / c) * Real.sqrt (c / 2) = 1 := by
        rw [← Real.sqrt_mul (by positivity), show (2 / c) * (c / 2) = 1 by field_simp [hc.ne'],
          Real.sqrt_one]
      calc ‖v‖ = 1 * ‖v‖ := (one_mul _).symm
        _ = (Real.sqrt (2 / c) * Real.sqrt (c / 2)) * ‖v‖ := by rw [hprod]
        _ = (Real.sqrt (2 / c) * L) * (Real.sqrt (c / 2) * ‖v‖ / L) := by field_simp [hL.ne']
    calc ‖v‖ * Real.exp (-c * ‖v‖ ^ 2 / L ^ 2)
        = (Real.sqrt (2 / c) * L) * r * (Real.exp (-(r ^ 2)) * Real.exp (-(c / 2) * ‖v‖ ^ 2 / L ^ 2)) := by
            rw [hexp_sp]; conv_lhs => arg 1; rw [hv_eq]
      _ = (Real.sqrt (2 / c) * L) * (r * Real.exp (-(r ^ 2))) * Real.exp (-(c / 2) * ‖v‖ ^ 2 / L ^ 2) := by ring
      _ ≤ (Real.sqrt (2 / c) * L) * 1 * Real.exp (-(c / 2) * ‖v‖ ^ 2 / L ^ 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (r_mul_exp_neg_sq_le hr_nn) (by positivity))
            (Real.exp_pos _).le
      _ = (Real.sqrt (2 / c) * L) * Real.exp (-(c / 2) * ‖v‖ ^ 2 / L ^ 2) := by ring
  have hdom : Integrable (fun v : V d => (Real.sqrt (2 / c) * L) * Real.exp (-(c / 2) * ‖v‖ ^ 2 / L ^ 2)) volume :=
    (integrable_exp_neg_norm_sq_div d (by positivity : 0 < c / 2) hL).const_mul _
  have hint : Integrable (fun v : V d => ‖v‖ * Real.exp (-c * ‖v‖ ^ 2 / L ^ 2)) volume :=
    hdom.mono' (by fun_prop : Continuous _).aestronglyMeasurable (Eventually.of_forall fun v => by
      rw [Real.norm_of_nonneg (by positivity)]; exact hpt v)
  refine ⟨hint, ?_⟩
  calc ∫ v : V d, ‖v‖ * Real.exp (-c * ‖v‖ ^ 2 / L ^ 2)
      ≤ ∫ v : V d, (Real.sqrt (2 / c) * L) * Real.exp (-(c / 2) * ‖v‖ ^ 2 / L ^ 2) :=
        integral_mono hint hdom hpt
    _ = (Real.sqrt (2 / c) * L) * ∫ v : V d, Real.exp (-(c / 2) * ‖v‖ ^ 2 / L ^ 2) := integral_const_mul _ _
    _ = (Real.sqrt (2 / c) * L) * ((Real.pi / (c / 2)) ^ ((d : ℝ) / 2) * L ^ d) := by
        rw [integral_exp_neg_norm_sq_div d (by positivity : 0 < c / 2) hL]
    _ = (Real.sqrt (2 / c) * (2 * Real.pi / c) ^ ((d : ℝ) / 2)) * L ^ (d + 1) := by
        rw [show Real.pi / (c / 2) = 2 * Real.pi / c by ring, pow_succ]; ring

theorem integrable_and_integral_norm_sq_mul_exp_neg_div (d : ℕ) {c L : ℝ} (hc : 0 < c) (hL : 0 < L) :
    Integrable (fun v : V d => ‖v‖ ^ 2 * Real.exp (-c * ‖v‖ ^ 2 / L ^ 2)) volume ∧
    (∫ v : V d, ‖v‖ ^ 2 * Real.exp (-c * ‖v‖ ^ 2 / L ^ 2)) ≤
      ((2 / c) * (2 * Real.pi / c) ^ ((d : ℝ) / 2)) * L ^ (d + 2) := by
  have hpt : ∀ v : V d, ‖v‖ ^ 2 * Real.exp (-c * ‖v‖ ^ 2 / L ^ 2) ≤
      ((2 / c) * L ^ 2) * Real.exp (-(c / 2) * ‖v‖ ^ 2 / L ^ 2) := fun v => by
    let r : ℝ := Real.sqrt (c / 2) * ‖v‖ / L
    have hr_nn : 0 ≤ r := by dsimp only [r]; positivity
    have hr_sq : r ^ 2 = (c / 2) * ‖v‖ ^ 2 / L ^ 2 := by
      dsimp only [r]; rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have hexp_sp : Real.exp (-c * ‖v‖ ^ 2 / L ^ 2) =
        Real.exp (-(r ^ 2)) * Real.exp (-(c / 2) * ‖v‖ ^ 2 / L ^ 2) := by
      rw [← Real.exp_add, hr_sq]; congr 1; ring
    have hv_eq : ‖v‖ ^ 2 = ((2 / c) * L ^ 2) * r ^ 2 := by
      rw [hr_sq]; field_simp [hc.ne', hL.ne']
    calc ‖v‖ ^ 2 * Real.exp (-c * ‖v‖ ^ 2 / L ^ 2)
        = ((2 / c) * L ^ 2) * r ^ 2 * (Real.exp (-(r ^ 2)) * Real.exp (-(c / 2) * ‖v‖ ^ 2 / L ^ 2)) := by
            rw [hexp_sp]; conv_lhs => arg 1; rw [hv_eq]
      _ = ((2 / c) * L ^ 2) * (r ^ 2 * Real.exp (-(r ^ 2))) * Real.exp (-(c / 2) * ‖v‖ ^ 2 / L ^ 2) := by ring
      _ ≤ ((2 / c) * L ^ 2) * 1 * Real.exp (-(c / 2) * ‖v‖ ^ 2 / L ^ 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (sq_mul_exp_neg_sq_le hr_nn) (by positivity))
            (Real.exp_pos _).le
      _ = ((2 / c) * L ^ 2) * Real.exp (-(c / 2) * ‖v‖ ^ 2 / L ^ 2) := by ring
  have hdom : Integrable (fun v : V d => ((2 / c) * L ^ 2) * Real.exp (-(c / 2) * ‖v‖ ^ 2 / L ^ 2)) volume :=
    (integrable_exp_neg_norm_sq_div d (by positivity : 0 < c / 2) hL).const_mul _
  have hint : Integrable (fun v : V d => ‖v‖ ^ 2 * Real.exp (-c * ‖v‖ ^ 2 / L ^ 2)) volume :=
    hdom.mono' (by fun_prop : Continuous _).aestronglyMeasurable (Eventually.of_forall fun v => by
      rw [Real.norm_of_nonneg (by positivity)]; exact hpt v)
  refine ⟨hint, ?_⟩
  calc ∫ v : V d, ‖v‖ ^ 2 * Real.exp (-c * ‖v‖ ^ 2 / L ^ 2)
      ≤ ∫ v : V d, ((2 / c) * L ^ 2) * Real.exp (-(c / 2) * ‖v‖ ^ 2 / L ^ 2) :=
        integral_mono hint hdom hpt
    _ = ((2 / c) * L ^ 2) * ∫ v : V d, Real.exp (-(c / 2) * ‖v‖ ^ 2 / L ^ 2) := integral_const_mul _ _
    _ = ((2 / c) * L ^ 2) * ((Real.pi / (c / 2)) ^ ((d : ℝ) / 2) * L ^ d) := by
        rw [integral_exp_neg_norm_sq_div d (by positivity : 0 < c / 2) hL]
    _ = ((2 / c) * (2 * Real.pi / c) ^ ((d : ℝ) / 2)) * L ^ (d + 2) := by
        rw [show Real.pi / (c / 2) = 2 * Real.pi / c by ring, pow_add]; ring

/-- Exact dimensional scaling identity: `‖α‖^{-d} * (gaussLen α)^d = (‖α‖ / α.re)^{d/2} * ‖α‖^{-d/2}`. -/
theorem norm_pow_neg_mul_gaussLen_pow (d : ℕ) {α : ℂ} (hα : 0 < α.re) :
    ‖α‖ ^ (-(d : ℝ)) * gaussLen α ^ d =
      (‖α‖ / α.re) ^ ((d : ℝ) / 2) * ‖α‖ ^ (-(d : ℝ) / 2) := by
  have hα0 : α ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hα; linarith
  have hαn : 0 < ‖α‖ := norm_pos_iff.mpr hα0
  have hL : gaussLen α = (‖α‖ / α.re) ^ (1 / 2 : ℝ) * ‖α‖ ^ (1 / 2 : ℝ) := by
    unfold gaussLen
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity),
      show (‖α‖ / α.re) * ‖α‖ = ‖α‖ ^ 2 / α.re by ring,
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hαn.le]
  rw [hL, mul_pow, ← Real.rpow_natCast ((‖α‖ / α.re) ^ (1 / 2 : ℝ)) d,
    ← Real.rpow_natCast (‖α‖ ^ (1 / 2 : ℝ)) d,
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul hαn.le]
  calc ‖α‖ ^ (-(d : ℝ)) * ((‖α‖ / α.re) ^ ((1 / 2 : ℝ) * (d : ℝ)) * ‖α‖ ^ ((1 / 2 : ℝ) * (d : ℝ)))
      = (‖α‖ / α.re) ^ ((1 / 2 : ℝ) * (d : ℝ)) * (‖α‖ ^ (-(d : ℝ)) * ‖α‖ ^ ((1 / 2 : ℝ) * (d : ℝ))) := by ring
    _ = (‖α‖ / α.re) ^ ((d : ℝ) / 2) * ‖α‖ ^ (-(d : ℝ) / 2) := by
        rw [← Real.rpow_add hαn]
        congr 2 <;> ring

/-- Exact factorization `cGauss (n + 1) (α / 2) (insertV (Fin.last n) u r) = cGauss n (α / 2) u * g1 r`. -/
theorem cGauss_half_split {α : ℂ} (hα : 0 < α.re) (u : V n) (r : ℝ) :
    cGauss (n + 1) (α / 2) (insertV (Fin.last n) u r) =
      cGauss n (α / 2) u *
        ((2 * (Real.pi : ℂ) * α) ^ (-(1 : ℂ) / 2) * Complex.exp (-((r : ℂ) ^ 2) / (2 * α))) := by
  have hα0 : α ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hα; linarith
  have h2pi0 : 2 * (Real.pi : ℂ) * α ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hα0
  have h42 : 4 * (Real.pi : ℂ) * (α / 2) = 2 * (Real.pi : ℂ) * α := by ring
  unfold cGauss
  rw [h42, norm_sq_insertV]
  have hpow : (2 * (Real.pi : ℂ) * α) ^ (-((n + 1 : ℕ) : ℂ) / 2) =
      (2 * (Real.pi : ℂ) * α) ^ (-(n : ℂ) / 2) * (2 * (Real.pi : ℂ) * α) ^ (-(1 : ℂ) / 2) := by
    rw [← Complex.cpow_add _ _ h2pi0]; congr 1; push_cast; ring
  have hexp : Complex.exp (-(((‖u‖ ^ 2 + r ^ 2 : ℝ) : ℂ)) / (4 * (α / 2))) =
      Complex.exp (-((‖u‖ ^ 2 : ℝ) : ℂ) / (4 * (α / 2))) * Complex.exp (-((r : ℂ) ^ 2) / (2 * α)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; field_simp [hα0]; ring
  rw [hpow, hexp]; ring

/-- Exact full-space square integral of `cGauss d (α / 2)`. -/
theorem cGauss_half_sq_integral_full (d : ℕ) {α : ℂ} (hα : 0 < α.re) :
    (∫ v : V d, cGauss d (α / 2) v ^ 2) = (4 * (Real.pi : ℂ) * α) ^ (-(d : ℂ) / 2) := by
  have hα2 : 0 < (α / 2).re := by simp [hα]
  have hconv := cGauss_conv d hα2 hα2 (0 : V d) (0 : V d)
  have hrew : (fun v : V d => cGauss d (α / 2) v ^ 2) =
      fun v : V d => cGauss d (α / 2) (v - 0) * cGauss d (α / 2) (0 - v) := by
    ext v; unfold cGauss; simp [sq]
  rw [hrew, hconv, show α / 2 + α / 2 = α by ring]
  unfold cGauss; simp

/-! ## Section 2: Exact tangent half-space integral & chart-difference bound -/

/-- Exact tangent half-space integral of the reflected `α/2` complex Gaussian squared! -/
theorem halfSpace_reflected_cGauss_sq_integral {α : ℂ} (hα : 0 < α.re)
    (x_b : V (n + 1)) (Q : V (n + 1) ≃ₗᵢ[ℝ] V (n + 1)) (d_x : ℝ) {s : ℝ} (hs : s ^ 2 = 1) :
    let H : Set (V (n + 1)) := {y : V (n + 1) | 0 < (Q (y - x_b)) (Fin.last n)}
    let x : V (n + 1) := x_b + Q.symm (insertV (Fin.last n) 0 d_x)
    let x' : V (n + 1) := x_b + Q.symm (insertV (Fin.last n) 0 (-d_x))
    (∫ y in H, (cGauss (n + 1) (α / 2) (y - x) + (s : ℂ) * cGauss (n + 1) (α / 2) (y - x')) ^ 2) =
      (4 * (Real.pi : ℂ) * α) ^ (-((n + 1 : ℕ) : ℂ) / 2) *
        (1 + (s : ℂ) * Complex.exp (-((d_x : ℂ) ^ 2) / α)) := by
  intro H x x'
  have hα0 : α ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hα; linarith
  have h4pi0 : 4 * (Real.pi : ℂ) * α ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hα0
  have hH_meas : MeasurableSet H :=
    isOpen_lt continuous_const (((EuclideanSpace.proj (Fin.last n)).continuous.comp Q.continuous).comp
      (continuous_id.sub continuous_const)) |>.measurableSet
  let g1 : ℝ → ℂ := fun r => (2 * (Real.pi : ℂ) * α) ^ (-(1 : ℂ) / 2) * Complex.exp (-((r : ℂ) ^ 2) / (2 * α))
  rw [← integral_indicator hH_meas]
  -- Change variables y = x_b + Q.symm z (translation + orthogonal isometry)
  have htr := (integral_add_left_eq_self (μ := volume)
    (fun y : V (n + 1) => H.indicator (fun y =>
      (cGauss (n + 1) (α / 2) (y - x) + (s : ℂ) * cGauss (n + 1) (α / 2) (y - x')) ^ 2) y) x_b).symm
  rw [htr]
  have hmp : MeasurePreserving Q.symm.toHomeomorph.toMeasurableEquiv volume volume := Q.symm.measurePreserving
  rw [← hmp.integral_comp' (g := fun w : V (n + 1) => H.indicator (fun y =>
    (cGauss (n + 1) (α / 2) (y - x) + (s : ℂ) * cGauss (n + 1) (α / 2) (y - x')) ^ 2) (x_b + w))]
  -- Simplify integrand in z coordinates
  let F : V (n + 1) → ℂ := fun z =>
    if 0 < z (Fin.last n) then
      cGauss n (α / 2) (projV (Fin.last n) z) ^ 2 *
        (g1 (z (Fin.last n) - d_x) + (s : ℂ) * g1 (z (Fin.last n) + d_x)) ^ 2
    else 0
  have hrew : (fun z : V (n + 1) => H.indicator (fun y =>
      (cGauss (n + 1) (α / 2) (y - x) + (s : ℂ) * cGauss (n + 1) (α / 2) (y - x')) ^ 2) (x_b + Q.symm z)) = F := by
    ext z; dsimp only [F]
    have hmem : (x_b + Q.symm z ∈ H) ↔ 0 < z (Fin.last n) := by simp [H]
    by_cases hz : 0 < z (Fin.last n)
    · rw [indicator_of_mem (hmem.mpr hz)]; simp only [hz, ↓reduceIte]
      have hd1 : ‖(x_b + Q.symm z) - x‖ = ‖z - insertV (Fin.last n) 0 d_x‖ := by
        dsimp only [x]
        rw [show (x_b + Q.symm z) - (x_b + Q.symm (insertV (Fin.last n) 0 d_x)) =
            Q.symm (z - insertV (Fin.last n) 0 d_x) by rw [map_sub]; abel, Q.symm.norm_map]
      have hd2 : ‖(x_b + Q.symm z) - x'‖ = ‖z - insertV (Fin.last n) 0 (-d_x)‖ := by
        dsimp only [x']
        rw [show (x_b + Q.symm z) - (x_b + Q.symm (insertV (Fin.last n) 0 (-d_x))) =
            Q.symm (z - insertV (Fin.last n) 0 (-d_x)) by rw [map_sub]; abel, Q.symm.norm_map]
      have hcg1 : cGauss (n + 1) (α / 2) ((x_b + Q.symm z) - x) =
          cGauss (n + 1) (α / 2) (insertV (Fin.last n) (projV (Fin.last n) z) (z (Fin.last n) - d_x)) := by
        have hv : z - insertV (Fin.last n) 0 d_x =
            insertV (Fin.last n) (projV (Fin.last n) z) (z (Fin.last n) - d_x) := by
          ext j
          by_cases hj : j = Fin.last n
          · subst hj; simp [insertV_apply_self]
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
            simp only [PiLp.sub_apply, insertV_apply_succAbove, PiLp.zero_apply, sub_zero, projV]
        unfold cGauss; rw [hd1, hv]
      have hcg2 : cGauss (n + 1) (α / 2) ((x_b + Q.symm z) - x') =
          cGauss (n + 1) (α / 2) (insertV (Fin.last n) (projV (Fin.last n) z) (z (Fin.last n) + d_x)) := by
        have hv : z - insertV (Fin.last n) 0 (-d_x) =
            insertV (Fin.last n) (projV (Fin.last n) z) (z (Fin.last n) + d_x) := by
          ext j
          by_cases hj : j = Fin.last n
          · subst hj; simp [insertV_apply_self, sub_neg_eq_add]
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
            simp only [PiLp.sub_apply, insertV_apply_succAbove, PiLp.zero_apply, sub_zero, projV]
        unfold cGauss; rw [hd2, hv]
      rw [hcg1, hcg2, cGauss_half_split hα, cGauss_half_split hα]
      dsimp only [g1]; ring
    · rw [indicator_of_notMem (mt hmem.mp hz)]; simp only [hz, ↓reduceIte]
  change (∫ z : V (n + 1), H.indicator (fun y =>
    (cGauss (n + 1) (α / 2) (y - x) + (s : ℂ) * cGauss (n + 1) (α / 2) (y - x')) ^ 2) (x_b + Q.symm z)) = _
  rw [hrew]
  -- F is integrable on V (n + 1) by norm dominance
  have hF_int : Integrable F volume := by
    let L : ℝ := gaussLen α
    have hL_pos : 0 < L := gaussLen_pos hα
    let C₀ : ℝ := 2 * (2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ))
    have hdom : Integrable (fun z : V (n + 1) =>
        C₀ * (Real.exp (-1 * ‖z - insertV (Fin.last n) 0 d_x‖ ^ 2 / L ^ 2) +
              Real.exp (-1 * ‖z - insertV (Fin.last n) 0 (-d_x)‖ ^ 2 / L ^ 2))) volume :=
      (((integrable_exp_neg_norm_sq_div (n + 1) zero_lt_one hL_pos).comp_sub_right _).add
        ((integrable_exp_neg_norm_sq_div (n + 1) zero_lt_one hL_pos).comp_sub_right _)).const_mul C₀
    have hF_meas : Measurable F := by
      refine Measurable.ite (isOpen_lt continuous_const (EuclideanSpace.proj (Fin.last n)).continuous).measurableSet ?_ measurable_const
      have h1 : Continuous (fun z : V (n + 1) => cGauss n (α / 2) (projV (Fin.last n) z) ^ 2) :=
        ((cGauss_contDiff n (α / 2)).continuous.comp (projLastCLM n).continuous).pow 2
      have hg1_c : Continuous g1 := by unfold g1; fun_prop
      have h2 : Continuous (fun z : V (n + 1) => (g1 (z (Fin.last n) - d_x) + (s : ℂ) * g1 (z (Fin.last n) + d_x)) ^ 2) :=
        ((hg1_c.comp ((EuclideanSpace.proj (Fin.last n)).continuous.sub continuous_const)).add
          (continuous_const.mul (hg1_c.comp ((EuclideanSpace.proj (Fin.last n)).continuous.add continuous_const)))).pow 2
      exact (h1.mul h2).measurable
    refine hdom.mono' hF_meas.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    dsimp only [F]
    split_ifs with hz
    · have h1 : cGauss n (α / 2) (projV (Fin.last n) z) * g1 (z (Fin.last n) - d_x) =
          cGauss (n + 1) (α / 2) (z - insertV (Fin.last n) 0 d_x) := by
        rw [← cGauss_half_split hα]
        congr 1; ext j
        by_cases hj : j = Fin.last n
        · subst hj; simp [insertV_apply_self]
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
          simp only [PiLp.sub_apply, insertV_apply_succAbove, PiLp.zero_apply, sub_zero, projV]
      have h2 : cGauss n (α / 2) (projV (Fin.last n) z) * g1 (z (Fin.last n) + d_x) =
          cGauss (n + 1) (α / 2) (z - insertV (Fin.last n) 0 (-d_x)) := by
        rw [← cGauss_half_split hα]
        congr 1; ext j
        by_cases hj : j = Fin.last n
        · subst hj; simp [insertV_apply_self, sub_neg_eq_add]
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
          simp only [PiLp.sub_apply, insertV_apply_succAbove, PiLp.zero_apply, sub_zero, projV]
      have hfac : cGauss n (α / 2) (projV (Fin.last n) z) ^ 2 *
            (g1 (z (Fin.last n) - d_x) + (s : ℂ) * g1 (z (Fin.last n) + d_x)) ^ 2 =
          (cGauss (n + 1) (α / 2) (z - insertV (Fin.last n) 0 d_x) +
            (s : ℂ) * cGauss (n + 1) (α / 2) (z - insertV (Fin.last n) 0 (-d_x))) ^ 2 := by
        rw [← h1, ← h2]; ring
      rw [hfac, norm_pow]
      have hs1 : ‖(s : ℂ)‖ = 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact (Real.sqrt_sq_eq_abs s).symm.trans (by rw [hs, Real.sqrt_one])
      have hsq_ab : ∀ a b : ℂ, ‖a + (s : ℂ) * b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := fun a b => by
        have htri : ‖a + (s : ℂ) * b‖ ≤ ‖a‖ + ‖b‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul, hs1, one_mul])
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
      refine (hsq_ab _ _).trans ?_
      have hn : ∀ w : V (n + 1), ‖cGauss (n + 1) (α / 2) w‖ ^ 2 =
          (2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ)) * Real.exp (-1 * ‖w‖ ^ 2 / L ^ 2) := fun w => by
        rw [norm_cGauss_half (n + 1) hα w, mul_pow, ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul (by positivity), ← Real.exp_natCast_mul]
        congr 1
        · congr 1; ring
        · congr 1; dsimp only [L]; push_cast; ring
      rw [hn, hn]; dsimp only [C₀]; ring_nf; exact le_rfl
    · rw [norm_zero]; dsimp only [C₀]; positivity
  -- Split integral along Fin.last n!
  rw [integral_split (Fin.last n) F hF_int]
  have hinner : ∀ u : V n, (∫ t : ℝ, F (insertV (Fin.last n) u t)) =
      cGauss n (α / 2) u ^ 2 *
        ((4 * (Real.pi : ℂ) * α) ^ (-(1 : ℂ) / 2) * (1 + (s : ℂ) * Complex.exp (-((d_x : ℂ) ^ 2) / α))) := fun u => by
    have heq : (fun t : ℝ => F (insertV (Fin.last n) u t)) =
        (Ioi (0 : ℝ)).indicator (fun t : ℝ => cGauss n (α / 2) u ^ 2 * (g1 (t - d_x) + (s : ℂ) * g1 (t + d_x)) ^ 2) := by
      ext t; dsimp only [F]
      rw [insertV_apply_self, projV_insertV]
      by_cases ht : 0 < t
      · simp only [ht, ↓reduceIte, indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht)]
      · simp only [ht, ↓reduceIte, indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht)]
    rw [heq, integral_indicator measurableSet_Ioi, integral_const_mul, halfLine_cGauss_sq_integral hα d_x hs]
  simp_rw [hinner, integral_mul_const, cGauss_half_sq_integral_full n hα]
  have hpow : (4 * (Real.pi : ℂ) * α) ^ (-(n : ℂ) / 2) * (4 * (Real.pi : ℂ) * α) ^ (-(1 : ℂ) / 2) =
      (4 * (Real.pi : ℂ) * α) ^ (-((n + 1 : ℕ) : ℂ) / 2) := by
    rw [← Complex.cpow_add _ _ h4pi0]; congr 1; push_cast; ring
  rw [← mul_assoc, hpow]

/-- Exact Gaussian integral over a quadratic boundary-curvature wedge
`{y : |(Q (y - x_b))_n| ≤ (B / 2) ‖projV (Fin.last n) (Q (y - x_b))‖²}`. -/
private theorem integral_parabolic_wedge_gauss (n : ℕ) {B M L : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) (hL : 0 < L)
    (Q : V (n + 1) ≃ₗᵢ[ℝ] V (n + 1)) (x_b : V (n + 1)) :
    let S_sym : Set (V (n + 1)) :=
      {y | |(Q (y - x_b)) (Fin.last n)| ≤ (B / 2) * ‖projV (Fin.last n) (Q (y - x_b))‖ ^ 2}
    let g_dom : V (n + 1) → ℝ :=
      S_sym.indicator fun y => M * Real.exp (-(1 / 2 : ℝ) * ‖projV (Fin.last n) (Q (y - x_b))‖ ^ 2 / L ^ 2)
    Integrable g_dom volume ∧
      (∫ y : V (n + 1), g_dom y) = (M * B) * ∫ u : V n, ‖u‖ ^ 2 * Real.exp (-(1 / 2 : ℝ) * ‖u‖ ^ 2 / L ^ 2) := by
  intro S_sym g_dom
  let g_coord : V (n + 1) → ℝ := fun z =>
    if |z (Fin.last n)| ≤ (B / 2) * ‖projV (Fin.last n) z‖ ^ 2 then
      M * Real.exp (-(1 / 2 : ℝ) * ‖projV (Fin.last n) z‖ ^ 2 / L ^ 2)
    else 0
  have hgc_int : Integrable g_coord volume := by
    have hmp_s := (volume_preserving_split (Fin.last n)).symm (splitMeasEquiv (Fin.last n))
    rw [← hmp_s.integrable_comp_emb (splitMeasEquiv (Fin.last n)).symm.measurableEmbedding]
    have hrew : (fun p : V n × ℝ => g_coord ((splitMeasEquiv (Fin.last n)).symm p)) =
        fun p : V n × ℝ =>
          if |p.2| ≤ (B / 2) * ‖p.1‖ ^ 2 then M * Real.exp (-(1 / 2 : ℝ) * ‖p.1‖ ^ 2 / L ^ 2) else 0 := by
      ext ⟨u, s⟩; dsimp only [g_coord]; rw [splitMeasEquiv_symm_apply, insertV_apply_self, projV_insertV]
    change Integrable (fun p : V n × ℝ => g_coord ((splitMeasEquiv (Fin.last n)).symm p)) (volume.prod volume)
    rw [hrew]
    have hmeas : Measurable (fun p : V n × ℝ =>
        if |p.2| ≤ (B / 2) * ‖p.1‖ ^ 2 then M * Real.exp (-(1 / 2 : ℝ) * ‖p.1‖ ^ 2 / L ^ 2) else 0) :=
      Measurable.ite
        (isClosed_le continuous_snd.abs (continuous_const.mul (continuous_fst.norm.pow 2))).measurableSet
        (by fun_prop : Continuous _).measurable measurable_const
    refine (integrable_prod_iff hmeas.aestronglyMeasurable).mpr ⟨Eventually.of_forall fun u => ?_, ?_⟩
    · let a_u : ℝ := (B / 2) * ‖u‖ ^ 2
      have h1 : (fun s : ℝ => if |s| ≤ a_u then M * Real.exp (-(1 / 2 : ℝ) * ‖u‖ ^ 2 / L ^ 2) else 0) =
          (Icc (-a_u) a_u).indicator fun _ => M * Real.exp (-(1 / 2 : ℝ) * ‖u‖ ^ 2 / L ^ 2) := by
        ext s; by_cases hs : |s| ≤ a_u
        · simp only [hs, ↓reduceIte, indicator_of_mem (show s ∈ Icc (-a_u) a_u from abs_le.mp hs)]
        · simp only [hs, ↓reduceIte, indicator_of_notMem (show s ∉ Icc (-a_u) a_u from fun h => hs (abs_le.mpr h))]
      rw [h1]
      exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    · have hnorm_int : (fun u : V n => ∫ s : ℝ, ‖if |s| ≤ (B / 2) * ‖u‖ ^ 2 then
            M * Real.exp (-(1 / 2 : ℝ) * ‖u‖ ^ 2 / L ^ 2) else 0‖) =
          fun u : V n => (M * B) * (‖u‖ ^ 2 * Real.exp (-(1 / 2 : ℝ) * ‖u‖ ^ 2 / L ^ 2)) := by
        ext u
        let a_u : ℝ := (B / 2) * ‖u‖ ^ 2
        have hau_nn : 0 ≤ a_u := by dsimp only [a_u]; positivity
        have h1 : (fun s : ℝ => ‖if |s| ≤ a_u then M * Real.exp (-(1 / 2 : ℝ) * ‖u‖ ^ 2 / L ^ 2) else 0‖) =
            (Icc (-a_u) a_u).indicator fun _ => M * Real.exp (-(1 / 2 : ℝ) * ‖u‖ ^ 2 / L ^ 2) := by
          ext s; by_cases hs : |s| ≤ a_u
          · simp only [hs, ↓reduceIte, indicator_of_mem (show s ∈ Icc (-a_u) a_u from abs_le.mp hs)]
            exact Real.norm_of_nonneg (by positivity)
          · simp only [hs, ↓reduceIte, indicator_of_notMem (show s ∉ Icc (-a_u) a_u from fun h => hs (abs_le.mpr h)),
              norm_zero]
        rw [h1, integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith),
          smul_eq_mul]
        dsimp only [a_u]; ring
      rw [hnorm_int]
      exact (integrable_and_integral_norm_sq_mul_exp_neg_div n (by norm_num : (0 : ℝ) < 1 / 2) hL).1.const_mul _
  have hg_int : Integrable g_dom volume := by
    have h1 : Integrable (fun w : V (n + 1) => g_coord (Q w)) volume :=
      Q.measurePreserving.integrable_comp_of_integrable hgc_int
    have h2 := h1.comp_sub_right x_b
    refine h2.congr (Eventually.of_forall fun y => ?_)
    dsimp only [g_dom, g_coord]
    by_cases hS : |(Q (y - x_b)) (Fin.last n)| ≤ (B / 2) * ‖projV (Fin.last n) (Q (y - x_b))‖ ^ 2
    · simp only [hS, ↓reduceIte, indicator_of_mem (show y ∈ S_sym from hS)]
    · simp only [hS, ↓reduceIte, indicator_of_notMem (show y ∉ S_sym from hS)]
  refine ⟨hg_int, ?_⟩
  have htr := (integral_add_left_eq_self (μ := volume) g_dom x_b).symm
  have hmpQ : MeasurePreserving Q.symm.toHomeomorph.toMeasurableEquiv volume volume := Q.symm.measurePreserving
  rw [htr, ← hmpQ.integral_comp' (g := fun w => g_dom (x_b + w))]
  change (∫ z : V (n + 1), g_dom (x_b + Q.symm z)) = _
  have heq : (fun z : V (n + 1) => g_dom (x_b + Q.symm z)) = g_coord := by
    ext z; dsimp only [g_dom, g_coord]
    by_cases hS : |z (Fin.last n)| ≤ (B / 2) * ‖projV (Fin.last n) z‖ ^ 2
    · have hmem : x_b + Q.symm z ∈ S_sym := by
        dsimp only [S_sym]; simpa [add_sub_cancel_left] using hS
      simp only [hS, ↓reduceIte, indicator_of_mem hmem, add_sub_cancel_left, LinearIsometryEquiv.apply_symm_apply]
    · have hmem : x_b + Q.symm z ∉ S_sym := by
        dsimp only [S_sym]; simpa [add_sub_cancel_left] using hS
      simp only [hS, ↓reduceIte, indicator_of_notMem hmem]
  rw [heq, integral_split (Fin.last n) g_coord hgc_int]
  have hinner : ∀ u : V n, (∫ s : ℝ, g_coord (insertV (Fin.last n) u s)) =
      (M * B) * (‖u‖ ^ 2 * Real.exp (-(1 / 2 : ℝ) * ‖u‖ ^ 2 / L ^ 2)) := fun u => by
    let a_u : ℝ := (B / 2) * ‖u‖ ^ 2
    have hau_nn : 0 ≤ a_u := by dsimp only [a_u]; positivity
    have h1 : (fun s : ℝ => g_coord (insertV (Fin.last n) u s)) =
        (Icc (-a_u) a_u).indicator fun _ => M * Real.exp (-(1 / 2 : ℝ) * ‖u‖ ^ 2 / L ^ 2) := by
      ext s; dsimp only [g_coord]; rw [insertV_apply_self, projV_insertV]
      by_cases hs : |s| ≤ a_u
      · have hs' : |s| ≤ (B / 2) * ‖u‖ ^ 2 := hs
        simp only [hs', ↓reduceIte, indicator_of_mem (show s ∈ Icc (-a_u) a_u from abs_le.mp hs)]
      · have hs' : ¬ |s| ≤ (B / 2) * ‖u‖ ^ 2 := hs
        simp only [hs', ↓reduceIte, indicator_of_notMem (show s ∉ Icc (-a_u) a_u from fun h => hs (abs_le.mpr h))]
    rw [h1, integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith),
      smul_eq_mul]
    dsimp only [a_u]; ring
  simp_rw [hinner, integral_const_mul]

/-- Outer ball (`‖y - x‖ > G.r₁ / 4`) exponentially small bound for `collar_heatParamBase_sq_diff_bound`. -/
private theorem collar_diff_outer_bound {Ω D : Set (V (n + 1))} (G : HeatGeom Ω D)
    {α : ℂ} (hα : 0 < α.re) {x : V (n + 1)} (hsd_pos : 0 < sd Ω x) (hsd_le : sd Ω x ≤ G.r₁ / 16)
    (hnx : ‖normal Ω x‖ = 1) (H : Set (V (n + 1))) (K₀ : V (n + 1) → ℂ)
    (hK0_sq_bd : ∀ y : V (n + 1), ‖K₀ y ^ 2‖ ≤
      2 * (2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ)) *
        (Real.exp (-1 * ‖y - x‖ ^ 2 / gaussLen α ^ 2) +
          Real.exp (-1 * ‖y - reflectPt Ω x‖ ^ 2 / gaussLen α ^ 2)))
    (hdiff_int : Integrable (fun y =>
      Ω.indicator (fun y => ((locBump G (y - x) : ℝ) : ℂ) ^ 2 * K₀ y ^ 2) y -
        H.indicator (fun y => K₀ y ^ 2) y) volume)
    {C_tail : ℝ}
    (htail : ∀ t : ℝ, 0 < t → Real.exp (-((G.r₁ / 4) ^ 2 / 8) / t ^ 2) ≤ C_tail * t ^ 2) :
    let L : ℝ := gaussLen α
    let K_out : ℝ := 4 * (2 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) * C_tail * (8 * Real.pi) ^ (((n + 1 : ℕ) : ℝ) / 2)
    ‖∫ y in (closedBall x (G.r₁ / 4))ᶜ,
      (Ω.indicator (fun y => ((locBump G (y - x) : ℝ) : ℂ) ^ 2 * K₀ y ^ 2) y -
        H.indicator (fun y => K₀ y ^ 2) y)‖ ≤
      K_out * (‖α‖ / α.re) ^ (((n + 1 : ℕ) : ℝ) / 2) * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) * L ^ 2 := by
  intro L K_out
  have hL_pos : 0 < L := gaussLen_pos hα
  have hα0 : α ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hα; linarith
  have hαn : 0 < ‖α‖ := norm_pos_iff.mpr hα0
  let B_in : Set (V (n + 1)) := closedBall x (G.r₁ / 4)
  have hBin_meas : MeasurableSet B_in := isClosed_closedBall.measurableSet
  let diff : V (n + 1) → ℂ := fun y =>
    Ω.indicator (fun y => ((locBump G (y - x) : ℝ) : ℂ) ^ 2 * K₀ y ^ 2) y -
    H.indicator (fun y => K₀ y ^ 2) y
  let d_x : ℝ := sd Ω x
  let M_out : ℝ := 4 * (2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ)) * Real.exp (-((G.r₁ / 4) ^ 2 / 8) / L ^ 2)
  have hdom_out : Integrable (fun y : V (n + 1) => M_out * Real.exp (-(1 / 8 : ℝ) * ‖y - x‖ ^ 2 / L ^ 2)) volume :=
    ((integrable_exp_neg_norm_sq_div (n + 1) (by norm_num : (0 : ℝ) < 1 / 8) hL_pos).comp_sub_right x).const_mul M_out
  have hpt_out : ∀ y ∈ B_inᶜ, ‖diff y‖ ≤ M_out * Real.exp (-(1 / 8 : ℝ) * ‖y - x‖ ^ 2 / L ^ 2) := fun y hy => by
    have hgt : G.r₁ / 4 < ‖y - x‖ := by
      rw [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le] at hy; exact hy
    have href_ge : ‖y - x‖ / 2 ≤ ‖y - reflectPt Ω x‖ := by
      have hrx : ‖reflectPt Ω x - x‖ = 2 * d_x := by
        rw [show reflectPt Ω x - x = (2 * d_x) • normal Ω x by unfold reflectPt; dsimp only [d_x]; module,
          norm_smul, hnx, mul_one, Real.norm_of_nonneg (by positivity)]
      have hrev : ‖y - x‖ - ‖reflectPt Ω x - x‖ ≤ ‖y - reflectPt Ω x‖ := by
        have h1 := norm_sub_le (y - reflectPt Ω x) (x - reflectPt Ω x)
        rw [show (y - reflectPt Ω x) - (x - reflectPt Ω x) = y - x by abel, norm_sub_rev x] at h1
        linarith
      rw [hrx] at hrev; linarith
    have hexp2 : Real.exp (-1 * ‖y - reflectPt Ω x‖ ^ 2 / L ^ 2) ≤ Real.exp (-(1 / 4 : ℝ) * ‖y - x‖ ^ 2 / L ^ 2) := by
      refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (sq_nonneg L))
      have hsq := pow_le_pow_left₀ (by positivity) href_ge 2
      linarith
    have hexp1 : Real.exp (-1 * ‖y - x‖ ^ 2 / L ^ 2) ≤ Real.exp (-(1 / 4 : ℝ) * ‖y - x‖ ^ 2 / L ^ 2) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ‖y - x‖]) (sq_nonneg L))
    have hK_le : ‖K₀ y ^ 2‖ ≤ M_out * Real.exp (-(1 / 8 : ℝ) * ‖y - x‖ ^ 2 / L ^ 2) := by
      refine (hK0_sq_bd y).trans ?_
      have hsum : Real.exp (-1 * ‖y - x‖ ^ 2 / L ^ 2) + Real.exp (-1 * ‖y - reflectPt Ω x‖ ^ 2 / L ^ 2) ≤
          2 * Real.exp (-(1 / 4 : ℝ) * ‖y - x‖ ^ 2 / L ^ 2) := by linarith
      have hsp : Real.exp (-(1 / 4 : ℝ) * ‖y - x‖ ^ 2 / L ^ 2) ≤
          Real.exp (-((G.r₁ / 4) ^ 2 / 8) / L ^ 2) * Real.exp (-(1 / 8 : ℝ) * ‖y - x‖ ^ 2 / L ^ 2) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        rw [← add_div]
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg L)
        have hsq := pow_le_pow_left₀ (by have := G.hr₁; positivity) hgt.le 2
        linarith
      calc 2 * (2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ)) *
            (Real.exp (-1 * ‖y - x‖ ^ 2 / L ^ 2) + Real.exp (-1 * ‖y - reflectPt Ω x‖ ^ 2 / L ^ 2))
          ≤ 2 * (2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ)) *
              (2 * Real.exp (-(1 / 4 : ℝ) * ‖y - x‖ ^ 2 / L ^ 2)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ ≤ 2 * (2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ)) *
              (2 * (Real.exp (-((G.r₁ / 4) ^ 2 / 8) / L ^ 2) * Real.exp (-(1 / 8 : ℝ) * ‖y - x‖ ^ 2 / L ^ 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsp zero_le_two) (by positivity)
        _ = M_out * Real.exp (-(1 / 8 : ℝ) * ‖y - x‖ ^ 2 / L ^ 2) := by dsimp only [M_out]; ring
    have hdiff_le : ‖diff y‖ ≤ ‖K₀ y ^ 2‖ := by
      dsimp only [diff]
      by_cases hyΩ : y ∈ Ω <;> by_cases hyH : y ∈ H
      · rw [indicator_of_mem hyΩ, indicator_of_mem hyH,
          show ((locBump G (y - x) : ℝ) : ℂ) ^ 2 * K₀ y ^ 2 - K₀ y ^ 2 =
            (((locBump G (y - x) ^ 2 - 1 : ℝ) : ℂ)) * K₀ y ^ 2 by push_cast; ring,
          norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h1 : |locBump G (y - x) ^ 2 - 1| ≤ 1 := by
          rw [abs_le]; constructor <;> nlinarith [(locBump G).nonneg (x := y - x), (locBump G).le_one (x := y - x)]
        exact mul_le_of_le_one_left (norm_nonneg _) h1
      · rw [indicator_of_mem hyΩ, indicator_of_notMem hyH, sub_zero, norm_mul, norm_pow,
          Complex.norm_real, Real.norm_of_nonneg (locBump G).nonneg]
        exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (locBump G).nonneg (locBump G).le_one)
      · rw [indicator_of_notMem hyΩ, indicator_of_mem hyH, zero_sub, norm_neg]
      · rw [indicator_of_notMem hyΩ, indicator_of_notMem hyH, sub_self, norm_zero]; exact norm_nonneg _
    exact hdiff_le.trans hK_le
  calc ‖∫ y in B_inᶜ, diff y‖
      ≤ ∫ y in B_inᶜ, ‖diff y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y in B_inᶜ, M_out * Real.exp (-(1 / 8 : ℝ) * ‖y - x‖ ^ 2 / L ^ 2) :=
        setIntegral_mono_on hdiff_int.integrableOn.norm hdom_out.integrableOn hBin_meas.compl hpt_out
    _ ≤ ∫ y : V (n + 1), M_out * Real.exp (-(1 / 8 : ℝ) * ‖y - x‖ ^ 2 / L ^ 2) :=
        setIntegral_le_integral hdom_out (Eventually.of_forall fun _ => by dsimp only [M_out]; positivity)
    _ = M_out * ((Real.pi / (1 / 8 : ℝ)) ^ (((n + 1 : ℕ) : ℝ) / 2) * L ^ (n + 1)) := by
        rw [integral_const_mul,
          integral_sub_right_eq_self (fun z : V (n + 1) => Real.exp (-(1 / 8 : ℝ) * ‖z‖ ^ 2 / L ^ 2)) x,
          integral_exp_neg_norm_sq_div (n + 1) (by norm_num : (0 : ℝ) < 1 / 8) hL_pos]
    _ ≤ K_out * (‖α‖ / α.re) ^ (((n + 1 : ℕ) : ℝ) / 2) * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) * L ^ 2 := by
        have ht := htail L hL_pos
        have h2pi_sp : (2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ)) =
            (2 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ)) :=
          Real.mul_rpow (by positivity) hαn.le
        have hscale := norm_pow_neg_mul_gaussLen_pow (n + 1) hα
        dsimp only [M_out, K_out]
        rw [h2pi_sp, show Real.pi / (1 / 8 : ℝ) = 8 * Real.pi by ring]
        calc 4 * ((2 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ))) *
              Real.exp (-((G.r₁ / 4) ^ 2 / 8) / L ^ 2) * ((8 * Real.pi) ^ (((n + 1 : ℕ) : ℝ) / 2) * L ^ (n + 1))
            ≤ 4 * ((2 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ))) *
                (C_tail * L ^ 2) * ((8 * Real.pi) ^ (((n + 1 : ℕ) : ℝ) / 2) * L ^ (n + 1)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity)) (by positivity)
          _ = (4 * (2 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) * C_tail * (8 * Real.pi) ^ (((n + 1 : ℕ) : ℝ) / 2)) *
                (‖α‖ ^ (-((n + 1 : ℕ) : ℝ)) * L ^ (n + 1)) * L ^ 2 := by ring
          _ = _ := by rw [show L = gaussLen α from rfl, hscale]; ring

/-- Collar point estimate (`sd Ω x ≤ G.r₁ / 16`): comparing `∫_Ω (heatParamBase G (α/2) 1 x y)² dy`
with the exact tangent half-space integral `(4π α)^{-(n+1)/2} (1 + ε_D(retract Ω x) exp(-sd Ω x² / α))`! -/
theorem collar_heatParamBase_sq_diff_bound {Ω D : Set (V (n + 1))} (hΩ : Domain Ω)
    (G : HeatGeom Ω D) :
    ∃ C_col_d : ℝ, 0 < C_col_d ∧
      ∀ {α : ℂ}, 0 < α.re → gaussLen α ≤ G.r₁ / 8 →
      ∀ {x : V (n + 1)}, x ∈ Ω → sd Ω x ≤ G.r₁ / 16 →
        ‖(∫ y, (heatParamBase G (α / 2) 1 x y) ^ 2 ∂dx Ω) -
          (4 * (Real.pi : ℂ) * α) ^ (-((n + 1 : ℕ) : ℂ) / 2) *
            (1 + ((partSign D (retract Ω x) : ℝ) : ℂ) * Complex.exp (-((sd Ω x : ℂ) ^ 2) / α))‖ ≤
          C_col_d * (‖α‖ / α.re) ^ (((n + 1 : ℕ) : ℝ) / 2) * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) *
            (gaussLen α ^ 2 + gaussLen α * Real.exp (-((sd Ω x) ^ 2) / (2 * gaussLen α ^ 2))) := by
  obtain ⟨C_tail, hCtail_pos, htail⟩ := exp_neg_div_sq_le_pow 2 (c := (G.r₁ / 4) ^ 2 / 8) (by have := G.hr₁; positivity)
  let K_out : ℝ := 4 * (2 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) * C_tail * (8 * Real.pi) ^ (((n + 1 : ℕ) : ℝ) / 2)
  let K_sym : ℝ := 4 * (2 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) * G.B 2 *
    ((2 / (1 / 2 : ℝ)) * (2 * Real.pi / (1 / 2 : ℝ)) ^ ((n : ℝ) / 2))
  let C_col_d : ℝ := max K_out K_sym + 1
  refine ⟨C_col_d, by dsimp only [C_col_d, K_out, K_sym]; have := G.hB_nn 2; positivity,
    fun {α} hα hL {x} hx hsd_le => ?_⟩
  let L : ℝ := gaussLen α
  have hL_pos : 0 < L := gaussLen_pos hα
  have hα0 : α ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hα; linarith
  have hαn : 0 < ‖α‖ := norm_pos_iff.mpr hα0
  have hsd_pos : 0 < sd Ω x := (sd_positive hΩ.2.2.1 (Collar.exterior_nonempty hΩ)).mpr hx
  have hsd_rc : |sd Ω x| ≤ G.r_c := by rw [abs_of_pos hsd_pos]; linarith [G.hr₁_rc, G.hr₁]
  have hret_fr : retract Ω x ∈ frontier Ω := (G.hcol x hsd_rc).2.2
  have hnx : ‖normal Ω x‖ = 1 := (G.hcol x hsd_rc).2.1
  have hnorm_ret : normal Ω (retract Ω x) = normal Ω x := normal_retract_eq_of_collar hΩ G.hcol hsd_rc
  obtain ⟨ch, hchr, hchB⟩ := G.hatlas (retract Ω x) hret_fr
  let x_b : V (n + 1) := retract Ω x
  let d_x : ℝ := sd Ω x
  let ε_x : ℝ := partSign D x_b
  let H : Set (V (n + 1)) := {y : V (n + 1) | 0 < (ch.Q (y - x_b)) (Fin.last n)}
  have hH_meas : MeasurableSet H :=
    isOpen_lt continuous_const (((EuclideanSpace.proj (Fin.last n)).continuous.comp ch.Q.continuous).comp
      (continuous_id.sub continuous_const)) |>.measurableSet
  -- Identify x and reflectPt Ω x in boundary chart ch!
  have hx_chart : x = x_b + ch.Q.symm (insertV (Fin.last n) 0 d_x) := by
    have haxis : ch.Q.symm (insertV (Fin.last n) 0 d_x) = d_x • (-normal Ω x_b) := by
      have h1 : insertV (Fin.last n) (0 : V n) d_x = d_x • axis (Fin.last n) := by
        ext j
        by_cases hj : j = Fin.last n
        · subst hj; simp [insertV_apply_self, axis, EuclideanSpace.single]
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
          rw [insertV_apply_succAbove]; simp [axis, EuclideanSpace.single]
      rw [h1, map_smul, ← ch.hQ_normal, LinearIsometryEquiv.symm_apply_apply]
    rw [haxis, hnorm_ret]; dsimp only [x_b, d_x]; unfold retract; module
  have href_chart : reflectPt Ω x = x_b + ch.Q.symm (insertV (Fin.last n) 0 (-d_x)) := by
    have haxis : ch.Q.symm (insertV (Fin.last n) 0 (-d_x)) = (-d_x) • (-normal Ω x_b) := by
      have h1 : insertV (Fin.last n) (0 : V n) (-d_x) = (-d_x) • axis (Fin.last n) := by
        ext j
        by_cases hj : j = Fin.last n
        · subst hj; simp [insertV_apply_self, axis, EuclideanSpace.single]
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
          rw [insertV_apply_succAbove]; simp [axis, EuclideanSpace.single]
      rw [h1, map_smul, ← ch.hQ_normal, LinearIsometryEquiv.symm_apply_apply]
    rw [haxis, hnorm_ret]; dsimp only [x_b, d_x]; unfold reflectPt retract; module
  -- Note colBump G d_x = 1 since d_x ≤ G.r₁ / 16 ≤ G.r₁ / 4!
  have hcol1 : colBump G d_x = 1 :=
    (colBump G).one_of_mem_closedBall (by
      rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos hsd_pos]; dsimp [colBump]; linarith [G.hr₁])
  let K₀ : V (n + 1) → ℂ := fun y =>
    cGauss (n + 1) (α / 2) (y - x) + (ε_x : ℂ) * cGauss (n + 1) (α / 2) (y - reflectPt Ω x)
  have hH_eval : (∫ y in H, K₀ y ^ 2) =
      (4 * (Real.pi : ℂ) * α) ^ (-((n + 1 : ℕ) : ℂ) / 2) *
        (1 + (ε_x : ℂ) * Complex.exp (-((d_x : ℂ) ^ 2) / α)) := by
    have h := halfSpace_reflected_cGauss_sq_integral hα x_b ch.Q d_x (partSign_sq D x_b)
    dsimp only at h
    rw [← hx_chart, ← href_chart] at h
    exact h
  rw [← hH_eval]
  -- Rewrite both integrals over volume as indicator differences!
  have hΩ_eq : (∫ y, (heatParamBase G (α / 2) 1 x y) ^ 2 ∂dx Ω) =
      ∫ y : V (n + 1), Ω.indicator (fun y => ((locBump G (y - x) : ℝ) : ℂ) ^ 2 * K₀ y ^ 2) y := by
    unfold dx; rw [← integral_indicator hΩ.2.2.1.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ Ω
    · rw [indicator_of_mem hy, indicator_of_mem hy]
      unfold heatParamBase
      simp only [Complex.ofReal_one, one_mul, show sd Ω x = d_x from rfl, hcol1, one_mul]
      dsimp only [K₀, ε_x, x_b]; push_cast; ring
    · rw [indicator_of_notMem hy, indicator_of_notMem hy]
  have hK0_sq_bd : ∀ y : V (n + 1), ‖K₀ y ^ 2‖ ≤
      2 * (2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ)) *
        (Real.exp (-1 * ‖y - x‖ ^ 2 / L ^ 2) + Real.exp (-1 * ‖y - reflectPt Ω x‖ ^ 2 / L ^ 2)) := fun y => by
    rw [norm_pow]
    have hε1 : ‖(ε_x : ℂ)‖ = 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have hsq := partSign_sq D x_b
      exact (Real.sqrt_sq_eq_abs ε_x).symm.trans (by rw [show ε_x ^ 2 = 1 from hsq, Real.sqrt_one])
    have htri : ‖K₀ y‖ ≤ ‖cGauss (n + 1) (α / 2) (y - x)‖ + ‖cGauss (n + 1) (α / 2) (y - reflectPt Ω x)‖ := by
      dsimp only [K₀]
      exact (norm_add_le _ _).trans (by rw [norm_mul, hε1, one_mul])
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have h2 : (‖cGauss (n + 1) (α / 2) (y - x)‖ + ‖cGauss (n + 1) (α / 2) (y - reflectPt Ω x)‖) ^ 2 ≤
        2 * (‖cGauss (n + 1) (α / 2) (y - x)‖ ^ 2 + ‖cGauss (n + 1) (α / 2) (y - reflectPt Ω x)‖ ^ 2) := by
      nlinarith [sq_nonneg (‖cGauss (n + 1) (α / 2) (y - x)‖ - ‖cGauss (n + 1) (α / 2) (y - reflectPt Ω x)‖)]
    have hcg : ∀ w : V (n + 1), ‖cGauss (n + 1) (α / 2) w‖ ^ 2 =
        (2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ)) * Real.exp (-1 * ‖w‖ ^ 2 / L ^ 2) := fun w => by
      rw [norm_cGauss_half (n + 1) hα w, mul_pow, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul (by positivity), ← Real.exp_natCast_mul]
      congr 1; · congr 1; ring
      · congr 1; dsimp only [L]; push_cast; ring
    refine (hsq.trans h2).trans_eq ?_
    rw [hcg, hcg]; ring
  have hK0_int : Integrable (fun y : V (n + 1) => K₀ y ^ 2) volume := by
    have hdom : Integrable (fun y : V (n + 1) =>
        2 * (2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ)) *
          (Real.exp (-1 * ‖y - x‖ ^ 2 / L ^ 2) + Real.exp (-1 * ‖y - reflectPt Ω x‖ ^ 2 / L ^ 2))) volume :=
      (((integrable_exp_neg_norm_sq_div (n + 1) zero_lt_one hL_pos).comp_sub_right _).add
        ((integrable_exp_neg_norm_sq_div (n + 1) zero_lt_one hL_pos).comp_sub_right _)).const_mul _
    have hc : Continuous (fun y : V (n + 1) => K₀ y ^ 2) := by
      dsimp only [K₀]
      exact (((cGauss_contDiff (n + 1) (α / 2)).continuous.comp (continuous_id.sub continuous_const)).add
        (continuous_const.mul ((cGauss_contDiff (n + 1) (α / 2)).continuous.comp
          (continuous_id.sub continuous_const)))).pow 2
    exact hdom.mono' hc.aestronglyMeasurable (Eventually.of_forall hK0_sq_bd)
  have h1_int : Integrable (Ω.indicator (fun y => ((locBump G (y - x) : ℝ) : ℂ) ^ 2 * K₀ y ^ 2)) volume := by
    refine hK0_int.norm.mono' ?_ (Eventually.of_forall fun y => ?_)
    · exact (((Complex.continuous_ofReal.comp ((locBump G).continuous.comp
        (continuous_id.sub continuous_const))).pow 2).aestronglyMeasurable.mul
        hK0_int.aestronglyMeasurable).indicator hΩ.2.2.1.measurableSet
    · by_cases hy : y ∈ Ω
      · rw [indicator_of_mem hy, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (locBump G).nonneg]
        exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (locBump G).nonneg (locBump G).le_one)
      · rw [indicator_of_notMem hy, norm_zero]; exact norm_nonneg _
  have h2_int : Integrable (H.indicator (fun y => K₀ y ^ 2)) volume := hK0_int.indicator hH_meas
  rw [hΩ_eq, ← integral_indicator hH_meas, ← integral_sub h1_int h2_int]
  -- Split the difference into OUTSIDE ball B(x, r₁/4) + INSIDE ball B(x, r₁/4) (Ω △ H)!
  let B_in : Set (V (n + 1)) := closedBall x (G.r₁ / 4)
  have hBin_meas : MeasurableSet B_in := isClosed_closedBall.measurableSet
  let diff : V (n + 1) → ℂ := fun y =>
    Ω.indicator (fun y => ((locBump G (y - x) : ℝ) : ℂ) ^ 2 * K₀ y ^ 2) y -
    H.indicator (fun y => K₀ y ^ 2) y
  have hdiff_int : Integrable diff volume := h1_int.sub h2_int
  have hdiff_split : (∫ y : V (n + 1), diff y) =
      (∫ y in B_inᶜ, diff y) + (∫ y in B_in, diff y) := by
    rw [← integral_add_compl hBin_meas hdiff_int, add_comm]
  rw [hdiff_split]
  -- Bound 1: Outside B_in (‖y - x‖ > G.r₁ / 4) → exponentially small!
  have hout_bd : ‖∫ y in B_inᶜ, diff y‖ ≤
      K_out * (‖α‖ / α.re) ^ (((n + 1 : ℕ) : ℝ) / 2) * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) * L ^ 2 :=
    collar_diff_outer_bound G hα hsd_pos hsd_le hnx H K₀ hK0_sq_bd hdiff_int htail
  -- Bound 2: Inside B_in (‖y - x‖ ≤ G.r₁ / 4), locBump = 1, so diff is supported on Ω △ H ∩ B_in!
  have hin_bd : ‖∫ y in B_in, diff y‖ ≤
      K_sym * (‖α‖ / α.re) ^ (((n + 1 : ℕ) : ℝ) / 2) * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) *
        (L * Real.exp (-(d_x ^ 2) / (2 * L ^ 2))) := by
    -- Bound ‖diff y‖ in chart coordinates (u, s) via |s| ≤ (G.B 2 / 2) * ‖u‖²!
    let S_sym : Set (V (n + 1)) :=
      {y : V (n + 1) | |(ch.Q (y - x_b)) (Fin.last n)| ≤ (G.B 2 / 2) * ‖projV (Fin.last n) (ch.Q (y - x_b))‖ ^ 2}
    have hS_meas : MeasurableSet S_sym :=
      isClosed_le ((EuclideanSpace.proj (Fin.last n)).continuous.comp
        (ch.Q.continuous.comp (continuous_id.sub continuous_const))).abs
        (continuous_const.mul ((((projLastCLM n).continuous.comp
          (ch.Q.continuous.comp (continuous_id.sub continuous_const))).norm).pow 2)) |>.measurableSet
    let M_sym : ℝ := 4 * (2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ)) * Real.exp (-(d_x ^ 2) / (2 * L ^ 2))
    let g_dom : V (n + 1) → ℝ :=
      S_sym.indicator fun y => M_sym * Real.exp (-(1 / 2 : ℝ) * ‖projV (Fin.last n) (ch.Q (y - x_b))‖ ^ 2 / L ^ 2)
    have hg_pt : ∀ y ∈ B_in, ‖diff y‖ ≤ g_dom y := fun y hy => by
      have hy_le : ‖y - x‖ ≤ G.r₁ / 4 := by rwa [mem_closedBall, dist_eq_norm] at hy
      have hloc1 : locBump G (y - x) = 1 :=
        (locBump G).one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right]; exact hy_le)
      have hy_xb : ‖y - x_b‖ ≤ G.r₁ / 2 := by
        have h1 : y - x_b = (y - x) + (-d_x) • normal Ω x := by dsimp only [x_b, d_x]; unfold retract; module
        rw [h1]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, hnx, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos hsd_pos]; linarith
      let q : V (n + 1) := ch.Q (y - x_b)
      let u : V n := projV (Fin.last n) q
      let s : ℝ := q (Fin.last n)
      have hq_norm : ‖q‖ = ‖y - x_b‖ := ch.Q.norm_map _
      have hu_le : ‖u‖ ≤ G.r₁ / 2 := by
        have h1 : ‖u‖ ^ 2 ≤ ‖q‖ ^ 2 := by
          have := norm_sq_insertV (Fin.last n) u s
          rw [insertV_projV] at this
          nlinarith [sq_nonneg s]
        exact (le_of_sq_le_sq h1 (norm_nonneg _)).trans (by rwa [hq_norm])
      have hs_abs_le : |s| ≤ G.r₁ / 2 := by
        have h1 : s ^ 2 ≤ ‖q‖ ^ 2 := by
          have := norm_sq_insertV (Fin.last n) u s
          rw [insertV_projV] at this
          nlinarith [sq_nonneg ‖u‖]
        rw [← Real.sqrt_sq_eq_abs]
        exact (Real.sqrt_le_sqrt h1).trans (by rw [Real.sqrt_sq (norm_nonneg _), hq_norm]; exact hy_xb)
      have hu_ball : u ∈ ball (0 : V n) ch.r := by
        rw [mem_ball_zero_iff, hchr]; linarith [G.hr₁_r0, G.hr₁]
      have hs_ioo : s ∈ Ioo (-ch.r) ch.r := by
        rw [mem_Ioo, hchr]; have := abs_le.mp hs_abs_le; constructor <;> linarith [G.hr₁_r0, G.hr₁]
      have hy_eq : y = x_b + ch.Q.symm (insertV (Fin.last n) u s) := by
        dsimp only [u, s, q]; rw [insertV_projV, LinearIsometryEquiv.symm_apply_apply]; abel
      have hyΩ_iff : y ∈ Ω ↔ ch.φ u < s := by
        conv_lhs => rw [hy_eq]
        exact ch.hmem_Ω u hu_ball s hs_ioo
      have hyH_iff : y ∈ H ↔ 0 < s := Iff.rfl
      -- If y ∈ Ω ↔ y ∈ H, diff y = 0!
      by_cases hsame : (y ∈ Ω) ↔ (y ∈ H)
      · have h0 : diff y = 0 := by
          dsimp only [diff]
          by_cases hyH : y ∈ H
          · rw [indicator_of_mem (hsame.mpr hyH), indicator_of_mem hyH, hloc1]; simp
          · rw [indicator_of_notMem (mt hsame.mp hyH), indicator_of_notMem hyH, sub_self]
        rw [h0, norm_zero]
        dsimp only [g_dom]
        by_cases hS : y ∈ S_sym
        · rw [indicator_of_mem hS]; dsimp only [M_sym]; positivity
        · rw [indicator_of_notMem hS]
      · -- Otherwise y ∈ Ω △ H, so |s| ≤ |ch.φ u| ≤ (G.B 2 / 2) * ‖u‖²!
        have hφ_bd : |ch.φ u| ≤ (G.B 2 / 2) * ‖u‖ ^ 2 := by
          -- Mean value twice via ContDiff ch.φ with ch.φ 0 = 0, fderiv ℝ ch.φ 0 = 0, ‖iteratedFDeriv 2 ch.φ‖ ≤ G.B 2!
          have hf1 : ∀ z : V n, ‖fderiv ℝ ch.φ z‖ ≤ G.B 2 * ‖z‖ := fun z => by
            have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := univ)
              (f := fderiv ℝ ch.φ) (C := G.B 2)
              (fun w _ => (ch.hφ_smooth.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiable one_ne_zero w)
              (fun w _ => by
                have h2 : ‖iteratedFDeriv ℝ 2 ch.φ w‖ = ‖fderiv ℝ (fderiv ℝ ch.φ) w‖ := by
                  rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
                rw [← h2]; exact hchB 2 w)
              convex_univ (mem_univ 0) (mem_univ z)
            simpa [ch.hφ_deriv] using hmv
          have hftc : ch.φ u = ∫ t in (0 : ℝ)..1, fderiv ℝ ch.φ (t • u) u := by
            have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun r : ℝ => ch.φ (r • u)) (fderiv ℝ ch.φ (t • u) u) t := fun t _ =>
              ((ch.hφ_smooth.differentiable (by simp) (t • u)).hasFDerivAt).comp_hasDerivAt t
                (((hasDerivAt_id t).smul_const u).congr_deriv (one_smul ℝ u))
            have hc : Continuous (fun t : ℝ => fderiv ℝ ch.φ (t • u) u) :=
              ((ch.hφ_smooth.continuous_fderiv (by simp)).comp (continuous_id.smul continuous_const)).clm_apply continuous_const
            have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)
            simpa [ch.hφ_zero] using h.symm
          rw [hftc, ← Real.norm_eq_abs]
          calc ‖∫ t in (0 : ℝ)..1, fderiv ℝ ch.φ (t • u) u‖
              ≤ ∫ t in (0 : ℝ)..1, ‖fderiv ℝ ch.φ (t • u) u‖ :=
                intervalIntegral.norm_integral_le_integral_norm zero_le_one
            _ ≤ ∫ t in (0 : ℝ)..1, (G.B 2 * ‖u‖ ^ 2) * t := by
                refine intervalIntegral.integral_mono_on zero_le_one
                  ((((ch.hφ_smooth.continuous_fderiv (by simp)).comp (continuous_id.smul continuous_const)).clm_apply
                    continuous_const).norm.intervalIntegrable 0 1)
                  ((continuous_const.mul continuous_id).intervalIntegrable 0 1) fun t ht => ?_
                calc ‖fderiv ℝ ch.φ (t • u) u‖
                    ≤ ‖fderiv ℝ ch.φ (t • u)‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
                  _ ≤ (G.B 2 * ‖t • u‖) * ‖u‖ := mul_le_mul_of_nonneg_right (hf1 (t • u)) (norm_nonneg _)
                  _ = (G.B 2 * ‖u‖ ^ 2) * t := by
                      rw [norm_smul, Real.norm_of_nonneg ht.1]; ring
            _ = (G.B 2 / 2) * ‖u‖ ^ 2 := by
                rw [intervalIntegral.integral_const_mul, integral_id]; norm_num; ring
        have hs_le_φ : |s| ≤ |ch.φ u| := by
          rw [hyΩ_iff, hyH_iff] at hsame
          by_cases h1 : 0 < s
          · have h2 : ¬ ch.φ u < s := fun h => hsame ⟨fun _ => h1, fun _ => h⟩
            rw [abs_of_pos h1, abs_of_pos (lt_of_lt_of_le h1 (not_lt.mp h2))]; exact not_lt.mp h2
          · have h2 : ch.φ u < s := by
              by_contra hn; exact hsame ⟨fun h => (hn h).elim, fun h => (h1 h).elim⟩
            rw [abs_of_nonpos (not_lt.mp h1), abs_of_neg (lt_of_lt_of_le h2 (not_lt.mp h1))]; linarith
        have hy_S : y ∈ S_sym := hs_le_φ.trans hφ_bd
        dsimp only [g_dom]
        rw [indicator_of_mem hy_S]
        -- Note |s| ≤ (G.B 2 / 2) ‖u‖² ≤ (1/8) ‖u‖, so ‖u‖² + (s ± d_x)² ≥ (1/2) ‖u‖² + (1/2) d_x²!
        have hs_lin : |s| ≤ (1 / 8 : ℝ) * ‖u‖ := by
          have hB2r := G.hr₁_B2
          have h1 : (G.B 2 / 2) * ‖u‖ ^ 2 ≤ (G.B 2 / 2) * (G.r₁ / 2 * ‖u‖) := by
            have := mul_le_mul_of_nonneg_right hu_le (norm_nonneg u)
            nlinarith [G.hB_nn 2]
          nlinarith [norm_nonneg u]
        have hs_sq_le : s ^ 2 ≤ (1 / 64 : ℝ) * ‖u‖ ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg s) hs_lin 2
          rw [sq_abs] at this; linarith
        have hnorm_sub : ‖y - x‖ ^ 2 = ‖u‖ ^ 2 + (s - d_x) ^ 2 := by
          have hdiff1 : y - x = ch.Q.symm (insertV (Fin.last n) u (s - d_x)) := by
            calc y - x = (x_b + ch.Q.symm (insertV (Fin.last n) u s)) - (x_b + ch.Q.symm (insertV (Fin.last n) 0 d_x)) := by
                  rw [← hy_eq, ← hx_chart]
              _ = ch.Q.symm (insertV (Fin.last n) u s - insertV (Fin.last n) 0 d_x) := by
                  rw [add_sub_add_left_eq_sub, ← map_sub]
              _ = ch.Q.symm (insertV (Fin.last n) u (s - d_x)) := by
                  congr 1; ext j
                  by_cases hj : j = Fin.last n
                  · subst hj; simp [insertV_apply_self]
                  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
                    simp only [PiLp.sub_apply, insertV_apply_succAbove, PiLp.zero_apply, sub_zero]
          rw [hdiff1, ch.Q.symm.norm_map, norm_sq_insertV]
        have hnorm_ref : ‖y - reflectPt Ω x‖ ^ 2 = ‖u‖ ^ 2 + (s + d_x) ^ 2 := by
          have hdiff2 : y - reflectPt Ω x = ch.Q.symm (insertV (Fin.last n) u (s + d_x)) := by
            calc y - reflectPt Ω x = (x_b + ch.Q.symm (insertV (Fin.last n) u s)) - (x_b + ch.Q.symm (insertV (Fin.last n) 0 (-d_x))) := by
                  rw [← hy_eq, ← href_chart]
              _ = ch.Q.symm (insertV (Fin.last n) u s - insertV (Fin.last n) 0 (-d_x)) := by
                  rw [add_sub_add_left_eq_sub, ← map_sub]
              _ = ch.Q.symm (insertV (Fin.last n) u (s + d_x)) := by
                  congr 1; ext j
                  by_cases hj : j = Fin.last n
                  · subst hj; simp [insertV_apply_self, sub_neg_eq_add]
                  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
                    simp only [PiLp.sub_apply, insertV_apply_succAbove, PiLp.zero_apply, sub_zero]
          rw [hdiff2, ch.Q.symm.norm_map, norm_sq_insertV]
        have hge1 : (1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * d_x ^ 2 ≤ ‖y - x‖ ^ 2 := by
          rw [hnorm_sub]
          have h1 : 0 ≤ (2 * s - d_x) ^ 2 := sq_nonneg _
          have h2 : (2 * s - d_x) ^ 2 = 2 * s ^ 2 + 2 * (s - d_x) ^ 2 - d_x ^ 2 := by ring
          linarith [hs_sq_le, h1, h2, sq_nonneg ‖u‖]
        have hge2 : (1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * d_x ^ 2 ≤ ‖y - reflectPt Ω x‖ ^ 2 := by
          rw [hnorm_ref]
          have h1 : 0 ≤ (2 * s + d_x) ^ 2 := sq_nonneg _
          have h2 : (2 * s + d_x) ^ 2 = 2 * s ^ 2 + 2 * (s + d_x) ^ 2 - d_x ^ 2 := by ring
          linarith [hs_sq_le, h1, h2, sq_nonneg ‖u‖]
        have hdiff_le : ‖diff y‖ ≤ ‖K₀ y ^ 2‖ := by
          dsimp only [diff]
          by_cases hyΩ : y ∈ Ω <;> by_cases hyH : y ∈ H
          · exact (hsame ⟨fun _ => hyH, fun _ => hyΩ⟩).elim
          · rw [indicator_of_mem hyΩ, indicator_of_notMem hyH, hloc1]; simp
          · rw [indicator_of_notMem hyΩ, indicator_of_mem hyH, zero_sub, norm_neg]
          · exact (hsame ⟨fun h => (hyΩ h).elim, fun h => (hyH h).elim⟩).elim
        refine (hdiff_le.trans (hK0_sq_bd y)).trans ?_
        have he1 : Real.exp (-1 * ‖y - x‖ ^ 2 / L ^ 2) ≤
            Real.exp (-(d_x ^ 2) / (2 * L ^ 2)) * Real.exp (-(1 / 2 : ℝ) * ‖u‖ ^ 2 / L ^ 2) := by
          rw [← Real.exp_add, show -(d_x ^ 2) / (2 * L ^ 2) + -(1 / 2 : ℝ) * ‖u‖ ^ 2 / L ^ 2 =
            -((1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * d_x ^ 2) / L ^ 2 by ring]
          exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) (sq_nonneg L))
        have he2 : Real.exp (-1 * ‖y - reflectPt Ω x‖ ^ 2 / L ^ 2) ≤
            Real.exp (-(d_x ^ 2) / (2 * L ^ 2)) * Real.exp (-(1 / 2 : ℝ) * ‖u‖ ^ 2 / L ^ 2) := by
          rw [← Real.exp_add, show -(d_x ^ 2) / (2 * L ^ 2) + -(1 / 2 : ℝ) * ‖u‖ ^ 2 / L ^ 2 =
            -((1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * d_x ^ 2) / L ^ 2 by ring]
          exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) (sq_nonneg L))
        have hsum := add_le_add he1 he2
        exact (mul_le_mul_of_nonneg_left hsum
          (by positivity : 0 ≤ 2 * (2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ)))).trans_eq
            (by dsimp only [M_sym, u, q]; ring)
    -- Integrate g_dom over V (n + 1) using integral_parabolic_wedge_gauss!
    obtain ⟨hg_int, hg_eval⟩ := integral_parabolic_wedge_gauss n (M := M_sym) (G.hB_nn 2)
      (by dsimp only [M_sym]; positivity) hL_pos ch.Q x_b
    calc ‖∫ y in B_in, diff y‖
        ≤ ∫ y in B_in, ‖diff y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y in B_in, g_dom y := setIntegral_mono_on hdiff_int.integrableOn.norm hg_int.integrableOn hBin_meas hg_pt
      _ ≤ ∫ y : V (n + 1), g_dom y := setIntegral_le_integral hg_int (Eventually.of_forall fun y => by
          dsimp only [g_dom]; by_cases hS : y ∈ S_sym
          · rw [indicator_of_mem hS]; dsimp only [M_sym]; positivity
          · rw [indicator_of_notMem hS]; exact le_rfl)
      _ = (M_sym * G.B 2) * ∫ u : V n, ‖u‖ ^ 2 * Real.exp (-(1 / 2 : ℝ) * ‖u‖ ^ 2 / L ^ 2) := hg_eval
      _ ≤ (M_sym * G.B 2) * (((2 / (1 / 2 : ℝ)) * (2 * Real.pi / (1 / 2 : ℝ)) ^ ((n : ℝ) / 2)) * L ^ (n + 2)) :=
          mul_le_mul_of_nonneg_left
            (integrable_and_integral_norm_sq_mul_exp_neg_div n (by norm_num : (0 : ℝ) < 1 / 2) hL_pos).2
            (by dsimp only [M_sym]; have := G.hB_nn 2; positivity)
      _ = K_sym * (‖α‖ / α.re) ^ (((n + 1 : ℕ) : ℝ) / 2) * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) *
            (L * Real.exp (-(d_x ^ 2) / (2 * L ^ 2))) := by
          have h2pi_sp : (2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ)) =
              (2 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ)) :=
            Real.mul_rpow (by positivity) hαn.le
          have hscale := norm_pow_neg_mul_gaussLen_pow (n + 1) hα
          have hL_sp : L ^ (n + 2) = L ^ (n + 1) * L := by rw [pow_succ]
          dsimp only [M_sym, K_sym]
          rw [h2pi_sp, hL_sp]
          calc 4 * ((2 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ))) *
                Real.exp (-(d_x ^ 2) / (2 * L ^ 2)) * G.B 2 *
                (2 / (1 / 2 : ℝ) * (2 * Real.pi / (1 / 2 : ℝ)) ^ ((n : ℝ) / 2) * (L ^ (n + 1) * L))
              = (4 * (2 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) * G.B 2 *
                  (2 / (1 / 2 : ℝ) * (2 * Real.pi / (1 / 2 : ℝ)) ^ ((n : ℝ) / 2))) *
                  (‖α‖ ^ (-((n + 1 : ℕ) : ℝ)) * L ^ (n + 1)) * (L * Real.exp (-(d_x ^ 2) / (2 * L ^ 2))) := by ring
            _ = _ := by rw [show L = gaussLen α from rfl, hscale]; ring
  -- Combine outside + inside bounds!
  have h1 : K_out ≤ C_col_d := (le_max_left _ _).trans (by dsimp only [C_col_d]; linarith only)
  have h2 : K_sym ≤ C_col_d := (le_max_right _ _).trans (by dsimp only [C_col_d]; linarith only)
  have hfac : 0 ≤ (‖α‖ / α.re) ^ (((n + 1 : ℕ) : ℝ) / 2) * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) := by positivity
  have hA : K_out * (‖α‖ / α.re) ^ (((n + 1 : ℕ) : ℝ) / 2) * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) * L ^ 2 ≤
      C_col_d * (‖α‖ / α.re) ^ (((n + 1 : ℕ) : ℝ) / 2) * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) * L ^ 2 := by
    calc K_out * (‖α‖ / α.re) ^ (((n + 1 : ℕ) : ℝ) / 2) * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) * L ^ 2
        = K_out * (((‖α‖ / α.re) ^ (((n + 1 : ℕ) : ℝ) / 2) * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2)) * L ^ 2) := by ring
      _ ≤ C_col_d * (((‖α‖ / α.re) ^ (((n + 1 : ℕ) : ℝ) / 2) * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2)) * L ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (mul_nonneg hfac (sq_nonneg L))
      _ = _ := by ring
  have hB : K_sym * (‖α‖ / α.re) ^ (((n + 1 : ℕ) : ℝ) / 2) * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) *
        (L * Real.exp (-(d_x ^ 2) / (2 * L ^ 2))) ≤
      C_col_d * (‖α‖ / α.re) ^ (((n + 1 : ℕ) : ℝ) / 2) * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) *
        (L * Real.exp (-(d_x ^ 2) / (2 * L ^ 2))) := by
    calc K_sym * (‖α‖ / α.re) ^ (((n + 1 : ℕ) : ℝ) / 2) * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) *
            (L * Real.exp (-(d_x ^ 2) / (2 * L ^ 2)))
        = K_sym * (((‖α‖ / α.re) ^ (((n + 1 : ℕ) : ℝ) / 2) * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2)) *
            (L * Real.exp (-(d_x ^ 2) / (2 * L ^ 2)))) := by ring
      _ ≤ C_col_d * (((‖α‖ / α.re) ^ (((n + 1 : ℕ) : ℝ) / 2) * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2)) *
            (L * Real.exp (-(d_x ^ 2) / (2 * L ^ 2)))) :=
          mul_le_mul_of_nonneg_right h2 (mul_nonneg hfac (by positivity))
      _ = _ := by ring
  exact (norm_add_le _ _).trans ((add_le_add (hout_bd.trans hA) (hin_bd.trans hB)).trans_eq (by
    dsimp only [L, d_x]; ring))

/-- Interior point estimate (`G.r₁ / 16 < sd Ω x`): `∫_Ω (heatParamBase G (α/2) 1 x y)² dy` equals
`(4π α)^{-(n+1)/2}` up to `O(ρ^{d/2} L² ‖α‖^{-d/2})`! -/
theorem interior_heatParamBase_sq_diff_bound {Ω D : Set (V (n + 1))} (hΩ : Domain Ω)
    (G : HeatGeom Ω D) :
    ∃ C_int : ℝ, 0 < C_int ∧
      ∀ {α : ℂ}, 0 < α.re → gaussLen α ≤ G.r₁ / 8 →
      ∀ {x : V (n + 1)}, x ∈ Ω → G.r₁ / 16 < sd Ω x →
        ‖(∫ y, (heatParamBase G (α / 2) 1 x y) ^ 2 ∂dx Ω) -
          (4 * (Real.pi : ℂ) * α) ^ (-((n + 1 : ℕ) : ℂ) / 2)‖ ≤
          C_int * (‖α‖ / α.re) ^ (((n + 1 : ℕ) : ℝ) / 2) * gaussLen α ^ 2 *
            ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) := by
  have := finite_dx hΩ.2.2.2.1
  let vol : ℝ := (dx Ω).real univ
  have hvol_nn : 0 ≤ vol := ENNReal.toReal_nonneg
  obtain ⟨C_t1, hCt1_pos, ht1⟩ := exp_neg_div_sq_le_pow 2 (c := (G.r₁ / 16) ^ 2 / 2) (by have := G.hr₁; positivity)
  obtain ⟨C_t2, hCt2_pos, ht2⟩ := exp_neg_div_sq_le_pow (2 * (n + 3)) (c := (G.r₁ / 32) ^ 2 / 2) (by have := G.hr₁; positivity)
  let K1 : ℝ := (2 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) * C_t1 * (2 * Real.pi) ^ (((n + 1 : ℕ) : ℝ) / 2)
  let K2 : ℝ := 3 * (2 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) * vol * C_t2
  let C_int : ℝ := K1 + K2 + 1
  refine ⟨C_int, by dsimp only [C_int, K1, K2]; positivity, fun {α} hα hL {x} hx hsd_gt => ?_⟩
  let L : ℝ := gaussLen α
  have hL_pos : 0 < L := gaussLen_pos hα
  have hL_le1 : L ≤ 1 := hL.trans (by linarith [G.hr₁_one, G.hr₁])
  have hα0 : α ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hα; linarith
  have hαn : 0 < ‖α‖ := norm_pos_iff.mpr hα0
  have hscale := norm_pow_neg_mul_gaussLen_pow (n + 1) hα
  have h2pi_sp : (2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ)) =
      (2 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ)) :=
    Real.mul_rpow (by positivity) hαn.le
  -- Split heatParamBase² = χ² g₁² + (χ² c_x² g₂² + 2 χ² c_x ε_x g₁ g₂)
  let g₁ : V (n + 1) → ℂ := fun y => cGauss (n + 1) (α / 2) (y - x)
  let g₂ : V (n + 1) → ℂ := fun y => cGauss (n + 1) (α / 2) (y - reflectPt Ω x)
  let c_x : ℝ := colBump G (sd Ω x)
  let ε_x : ℝ := partSign D (retract Ω x)
  let refTerm : V (n + 1) → ℂ := fun y =>
    ((locBump G (y - x) : ℝ) : ℂ) ^ 2 *
      (((c_x : ℂ) * (ε_x : ℂ) * g₂ y) ^ 2 + 2 * (c_x : ℂ) * (ε_x : ℂ) * g₁ y * g₂ y)
  have hsplit_int : (∫ y, (heatParamBase G (α / 2) 1 x y) ^ 2 ∂dx Ω) =
      (∫ y, ((locBump G (y - x) : ℝ) : ℂ) ^ 2 * g₁ y ^ 2 ∂dx Ω) + ∫ y, refTerm y ∂dx Ω := by
    have hcont1 : Continuous (fun y => ((locBump G (y - x) : ℝ) : ℂ) ^ 2 * g₁ y ^ 2) := by
      dsimp only [g₁]
      exact ((Complex.continuous_ofReal.comp ((locBump G).continuous.comp (continuous_id.sub continuous_const))).pow 2).mul
        (((cGauss_contDiff (n + 1) (α / 2)).continuous.comp (continuous_id.sub continuous_const)).pow 2)
    have hcont2 : Continuous refTerm := by
      dsimp only [refTerm, g₁, g₂]
      have h1 : Continuous (fun y : V (n + 1) => ((locBump G (y - x) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp ((locBump G).continuous.comp (continuous_id.sub (continuous_const (y := x))))
      have hg1 : Continuous (fun y : V (n + 1) => cGauss (n + 1) (α / 2) (y - x)) :=
        (cGauss_contDiff (n + 1) (α / 2)).continuous.comp (continuous_id.sub (continuous_const (y := x)))
      have hg2 : Continuous (fun y : V (n + 1) => cGauss (n + 1) (α / 2) (y - reflectPt Ω x)) :=
        (cGauss_contDiff (n + 1) (α / 2)).continuous.comp (continuous_id.sub (continuous_const (y := reflectPt Ω x)))
      exact (h1.pow 2).mul (((continuous_const.mul hg2).pow 2).add ((continuous_const.mul hg1).mul hg2))
    have hi1 := (bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 hcont1).integrable (by norm_num)
    have hi2 := (bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 hcont2).integrable (by norm_num)
    rw [← integral_add hi1 hi2]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    unfold heatParamBase; dsimp only [refTerm, g₁, g₂, c_x, ε_x]
    simp only [Complex.ofReal_one, one_mul]; push_cast; ring
  -- Part 1: ∫_Ω χ² g₁² - (4π α)^{-d/2}
  have hg1_full : (∫ y : V (n + 1), g₁ y ^ 2) = (4 * (Real.pi : ℂ) * α) ^ (-((n + 1 : ℕ) : ℂ) / 2) := by
    dsimp only [g₁]
    rw [integral_sub_right_eq_self (fun v : V (n + 1) => cGauss (n + 1) (α / 2) v ^ 2) x,
      cGauss_half_sq_integral_full (n + 1) hα]
  have hg1_int_full : Integrable (fun y : V (n + 1) => g₁ y ^ 2) volume := by
    have hdom : Integrable (fun y : V (n + 1) =>
        (2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ)) * Real.exp (-1 * ‖y - x‖ ^ 2 / L ^ 2)) volume :=
      ((integrable_exp_neg_norm_sq_div (n + 1) zero_lt_one hL_pos).comp_sub_right x).const_mul _
    exact hdom.mono' (((cGauss_contDiff (n + 1) (α / 2)).continuous.comp (continuous_id.sub continuous_const)).pow 2).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        dsimp only [g₁]; rw [norm_pow, norm_cGauss_half (n + 1) hα, mul_pow, ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul (by positivity), ← Real.exp_natCast_mul]
        apply le_of_eq; congr 1; · congr 1; ring
        · congr 1; dsimp only [L]; push_cast; ring)
  have hpart1 : ‖(∫ y, ((locBump G (y - x) : ℝ) : ℂ) ^ 2 * g₁ y ^ 2 ∂dx Ω) -
      (4 * (Real.pi : ℂ) * α) ^ (-((n + 1 : ℕ) : ℂ) / 2)‖ ≤
      K1 * (‖α‖ / α.re) ^ (((n + 1 : ℕ) : ℝ) / 2) * L ^ 2 * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) := by
    rw [← hg1_full]; unfold dx; rw [← integral_indicator hΩ.2.2.1.measurableSet]
    have hi_ind : Integrable (Ω.indicator fun y => ((locBump G (y - x) : ℝ) : ℂ) ^ 2 * g₁ y ^ 2) volume :=
      hg1_int_full.norm.mono'
        ((((Complex.continuous_ofReal.comp ((locBump G).continuous.comp (continuous_id.sub continuous_const))).pow 2).aestronglyMeasurable.mul
          hg1_int_full.aestronglyMeasurable).indicator hΩ.2.2.1.measurableSet)
        (Eventually.of_forall fun y => by
          by_cases hy : y ∈ Ω
          · rw [indicator_of_mem hy, norm_mul, norm_pow, Complex.norm_real,
              Real.norm_of_nonneg (locBump G).nonneg]
            exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (locBump G).nonneg (locBump G).le_one)
          · rw [indicator_of_notMem hy, norm_zero]; exact norm_nonneg _)
    rw [← integral_sub hi_ind hg1_int_full]
    let M1 : ℝ := (2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ)) * Real.exp (-((G.r₁ / 16) ^ 2 / 2) / L ^ 2)
    have hdom1 : Integrable (fun y : V (n + 1) => M1 * Real.exp (-(1 / 2 : ℝ) * ‖y - x‖ ^ 2 / L ^ 2)) volume :=
      ((integrable_exp_neg_norm_sq_div (n + 1) (by norm_num : (0 : ℝ) < 1 / 2) hL_pos).comp_sub_right x).const_mul M1
    have hpt1 : ∀ y : V (n + 1), ‖Ω.indicator (fun y => ((locBump G (y - x) : ℝ) : ℂ) ^ 2 * g₁ y ^ 2) y - g₁ y ^ 2‖ ≤
        M1 * Real.exp (-(1 / 2 : ℝ) * ‖y - x‖ ^ 2 / L ^ 2) := fun y => by
      by_cases hnear : ‖y - x‖ ≤ G.r₁ / 16
      · have hyΩ : y ∈ Ω := by
          by_contra hnot
          have hdist : sd Ω x ≤ ‖y - x‖ := by
            rw [sd_inside hx, ← dist_eq_norm, dist_comm]; exact infDist_le_dist_of_mem hnot
          linarith
        have hloc1 : locBump G (y - x) = 1 :=
          (locBump G).one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right]; dsimp [locBump]; linarith [G.hr₁])
        rw [indicator_of_mem hyΩ, hloc1]
        simp only [Complex.ofReal_one, one_pow, one_mul, sub_self, norm_zero]
        dsimp only [M1]; positivity
      · have hgt : G.r₁ / 16 < ‖y - x‖ := not_le.mp hnear
        have hle_g1 : ‖Ω.indicator (fun y => ((locBump G (y - x) : ℝ) : ℂ) ^ 2 * g₁ y ^ 2) y - g₁ y ^ 2‖ ≤ ‖g₁ y ^ 2‖ := by
          by_cases hyΩ : y ∈ Ω
          · rw [indicator_of_mem hyΩ,
              show ((locBump G (y - x) : ℝ) : ℂ) ^ 2 * g₁ y ^ 2 - g₁ y ^ 2 =
                (((locBump G (y - x) ^ 2 - 1 : ℝ) : ℂ)) * g₁ y ^ 2 by push_cast; ring,
              norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have h1 : |locBump G (y - x) ^ 2 - 1| ≤ 1 := by
              rw [abs_le]; constructor <;> nlinarith [(locBump G).nonneg (x := y - x), (locBump G).le_one (x := y - x)]
            exact mul_le_of_le_one_left (norm_nonneg _) h1
          · rw [indicator_of_notMem hyΩ, zero_sub, norm_neg]
        refine hle_g1.trans ?_
        dsimp only [g₁, M1]
        rw [norm_pow, norm_cGauss_half (n + 1) hα, mul_pow, ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul (by positivity),
          show -((n + 1 : ℕ) : ℝ) / 2 * ((2 : ℕ) : ℝ) = -((n + 1 : ℕ) : ℝ) by push_cast; ring,
          ← Real.exp_natCast_mul]
        have hexp_le : Real.exp ((2 : ℕ) * (-(‖y - x‖ ^ 2) / (2 * gaussLen α ^ 2))) ≤
            Real.exp (-((G.r₁ / 16) ^ 2 / 2) / L ^ 2) * Real.exp (-(1 / 2 : ℝ) * ‖y - x‖ ^ 2 / L ^ 2) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hsq := pow_le_pow_left₀ (by have := G.hr₁; positivity) hgt.le 2
          rw [show -((G.r₁ / 16) ^ 2 / 2) / L ^ 2 + -(1 / 2 : ℝ) * ‖y - x‖ ^ 2 / L ^ 2 =
            -(((G.r₁ / 16) ^ 2 + ‖y - x‖ ^ 2) / 2) / L ^ 2 by ring,
            show (2 : ℕ) * (-(‖y - x‖ ^ 2) / (2 * gaussLen α ^ 2)) = -(‖y - x‖ ^ 2) / L ^ 2 by
              dsimp only [L]; push_cast; ring]
          exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg L)
        exact (mul_le_mul_of_nonneg_left hexp_le
          (by positivity : 0 ≤ (2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ)))).trans_eq (by ring)
    calc ‖∫ y : V (n + 1), (Ω.indicator (fun y => ((locBump G (y - x) : ℝ) : ℂ) ^ 2 * g₁ y ^ 2) y - g₁ y ^ 2)‖
        ≤ ∫ y : V (n + 1), ‖Ω.indicator (fun y => ((locBump G (y - x) : ℝ) : ℂ) ^ 2 * g₁ y ^ 2) y - g₁ y ^ 2‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y : V (n + 1), M1 * Real.exp (-(1 / 2 : ℝ) * ‖y - x‖ ^ 2 / L ^ 2) :=
          integral_mono (hi_ind.sub hg1_int_full).norm hdom1 hpt1
      _ = M1 * ((Real.pi / (1 / 2 : ℝ)) ^ (((n + 1 : ℕ) : ℝ) / 2) * L ^ (n + 1)) := by
          rw [integral_const_mul,
            integral_sub_right_eq_self (fun z : V (n + 1) => Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2 / L ^ 2)) x,
            integral_exp_neg_norm_sq_div (n + 1) (by norm_num : (0 : ℝ) < 1 / 2) hL_pos]
      _ ≤ K1 * (‖α‖ / α.re) ^ (((n + 1 : ℕ) : ℝ) / 2) * L ^ 2 * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) := by
          have ht := ht1 L hL_pos
          dsimp only [M1, K1]
          rw [h2pi_sp, show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring]
          calc (2 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ)) *
                Real.exp (-((G.r₁ / 16) ^ 2 / 2) / L ^ 2) * ((2 * Real.pi) ^ (((n + 1 : ℕ) : ℝ) / 2) * L ^ (n + 1))
              ≤ (2 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ)) *
                  (C_t1 * L ^ 2) * ((2 * Real.pi) ^ (((n + 1 : ℕ) : ℝ) / 2) * L ^ (n + 1)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity)) (by positivity)
            _ = (2 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) * C_t1 * (2 * Real.pi) ^ (((n + 1 : ℕ) : ℝ) / 2) *
                  (‖α‖ ^ (-((n + 1 : ℕ) : ℝ)) * L ^ (n + 1)) * L ^ 2 := by ring
            _ = _ := by rw [show L = gaussLen α from rfl, hscale]; ring
  -- Part 2: ∫_Ω refTerm y dy → exponentially small since ‖y - reflectPt Ω x‖ ≥ sd Ω x / 2 > G.r₁ / 32!
  have hpart2 : ‖∫ y, refTerm y ∂dx Ω‖ ≤
      K2 * (‖α‖ / α.re) ^ (((n + 1 : ℕ) : ℝ) / 2) * L ^ 2 * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) := by
    let B_ref : ℝ := 3 * (2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ)) * Real.exp (-((G.r₁ / 32) ^ 2 / 2) / L ^ 2)
    have hpt2 : ∀ y ∈ Ω, ‖refTerm y‖ ≤ B_ref := fun y hy => by
      by_cases hsupp : sd Ω x ≤ G.r₁ / 2 ∧ ‖y - x‖ ≤ G.r₁ / 2
      · have href := reflectPt_dist_ge_half_sd hΩ G hx hsupp.1 (subset_closure hy) hsupp.2
        have hgt32 : G.r₁ / 32 ≤ ‖y - reflectPt Ω x‖ := by linarith
        have hε1 : ‖(ε_x : ℂ)‖ = 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          have hsq := partSign_sq D (retract Ω x)
          exact (Real.sqrt_sq_eq_abs ε_x).symm.trans (by rw [show ε_x ^ 2 = 1 from hsq, Real.sqrt_one])
        have hc1 : ‖(c_x : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_of_nonneg (colBump G).nonneg]; exact (colBump G).le_one
        have hloc1 : ‖((locBump G (y - x) : ℝ) : ℂ) ^ 2‖ ≤ 1 := by
          rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (locBump G).nonneg]
          exact pow_le_one₀ (locBump G).nonneg (locBump G).le_one
        have hg1_bd : ‖g₁ y‖ ≤ (2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) := by
          dsimp only [g₁]; rw [norm_cGauss_half (n + 1) hα]
          exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
        have hg2_bd : ‖g₂ y‖ ≤ (2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
            Real.exp (-((G.r₁ / 32) ^ 2 / 2) / L ^ 2) := by
          dsimp only [g₂]; rw [norm_cGauss_half (n + 1) hα]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          have hsq := pow_le_pow_left₀ (by have := G.hr₁; positivity) hgt32 2
          rw [show -((G.r₁ / 32) ^ 2 / 2) / L ^ 2 = -((G.r₁ / 32) ^ 2) / (2 * L ^ 2) by ring]
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        have hpre_sq : ((2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ) / 2)) ^ 2 =
            (2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; congr 1; ring
        have hexp_le1 : Real.exp (-((G.r₁ / 32) ^ 2 / 2) / L ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg L))
        dsimp only [refTerm]
        rw [norm_mul]
        refine (mul_le_of_le_one_left (norm_nonneg _) hloc1).trans ((norm_add_le _ _).trans ?_)
        have htA : ‖((c_x : ℂ) * (ε_x : ℂ) * g₂ y) ^ 2‖ ≤
            (2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ)) * Real.exp (-((G.r₁ / 32) ^ 2 / 2) / L ^ 2) := by
          rw [norm_pow, norm_mul, norm_mul, hε1, mul_one]
          have h1 : (‖(c_x : ℂ)‖ * ‖g₂ y‖) ^ 2 ≤ ‖g₂ y‖ ^ 2 :=
            pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) hc1) 2
          refine h1.trans ((pow_le_pow_left₀ (norm_nonneg _) hg2_bd 2).trans ?_)
          rw [mul_pow, hpre_sq, sq]
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.exp_pos _).le hexp_le1) (by positivity)
        have htB : ‖2 * (c_x : ℂ) * (ε_x : ℂ) * g₁ y * g₂ y‖ ≤
            2 * (2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ)) * Real.exp (-((G.r₁ / 32) ^ 2 / 2) / L ^ 2) := by
          rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, hε1, mul_one]
          have h1 : 2 * ‖(c_x : ℂ)‖ * ‖g₁ y‖ * ‖g₂ y‖ ≤ 2 * (‖g₁ y‖ * ‖g₂ y‖) := by
            have h2c : 2 * ‖(c_x : ℂ)‖ ≤ 2 := mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 2) hc1
            exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2c (norm_nonneg _)) (norm_nonneg _)).trans_eq (by ring)
          refine h1.trans ?_
          have hm := mul_le_mul hg1_bd hg2_bd (norm_nonneg _) (by positivity)
          have hsq' : (2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
              ((2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) * Real.exp (-((G.r₁ / 32) ^ 2 / 2) / L ^ 2)) =
              (2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ)) * Real.exp (-((G.r₁ / 32) ^ 2 / 2) / L ^ 2) := by
            rw [← mul_assoc, ← sq, hpre_sq]
          nlinarith [hm, hsq']
        dsimp only [B_ref]; linarith
      · have hzero : refTerm y = 0 := by
          dsimp only [refTerm, c_x]
          rw [not_and_or, not_le, not_le] at hsupp
          rcases hsupp with hsd | hyx
          · have hc0 : colBump G (sd Ω x) = 0 :=
              (colBump G).zero_of_le_dist (by rw [Real.dist_eq, sub_zero, abs_of_pos (lt_trans (by have := G.hr₁; positivity) hsd_gt)]; exact hsd.le)
            simp [hc0]
          · have hl0 : locBump G (y - x) = 0 :=
              (locBump G).zero_of_le_dist (by rw [dist_zero_right]; exact hyx.le)
            simp [hl0]
        rw [hzero, norm_zero]; dsimp only [B_ref]; positivity
    have hcont2 : Continuous refTerm := by
      dsimp only [refTerm, g₁, g₂]
      have h1 : Continuous (fun y : V (n + 1) => ((locBump G (y - x) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp ((locBump G).continuous.comp (continuous_id.sub (continuous_const (y := x))))
      have hg1 : Continuous (fun y : V (n + 1) => cGauss (n + 1) (α / 2) (y - x)) :=
        (cGauss_contDiff (n + 1) (α / 2)).continuous.comp (continuous_id.sub (continuous_const (y := x)))
      have hg2 : Continuous (fun y : V (n + 1) => cGauss (n + 1) (α / 2) (y - reflectPt Ω x)) :=
        (cGauss_contDiff (n + 1) (α / 2)).continuous.comp (continuous_id.sub (continuous_const (y := reflectPt Ω x)))
      exact (h1.pow 2).mul (((continuous_const.mul hg2).pow 2).add ((continuous_const.mul hg1).mul hg2))
    have hi2 := (bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 hcont2).integrable (by norm_num)
    calc ‖∫ y, refTerm y ∂dx Ω‖
        ≤ ∫ y, ‖refTerm y‖ ∂dx Ω := norm_integral_le_integral_norm _
      _ ≤ ∫ _y, B_ref ∂dx Ω :=
          integral_mono_ae hi2.norm (integrable_const B_ref) ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono hpt2)
      _ = vol * B_ref := by rw [integral_const, smul_eq_mul]
      _ ≤ K2 * (‖α‖ / α.re) ^ (((n + 1 : ℕ) : ℝ) / 2) * L ^ 2 * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) := by
          have ht := ht2 L hL_pos
          have hpow_le : L ^ (2 * (n + 3)) ≤ L ^ (n + 1) * L ^ 2 := by
            rw [← pow_add]
            exact pow_le_pow_of_le_one hL_pos.le hL_le1 (by omega)
          dsimp only [B_ref, K2]
          rw [h2pi_sp]
          calc vol * (3 * ((2 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ))) *
                Real.exp (-((G.r₁ / 32) ^ 2 / 2) / L ^ 2))
              ≤ vol * (3 * ((2 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ))) *
                  (C_t2 * (L ^ (n + 1) * L ^ 2))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul_of_nonneg_left hpow_le hCt2_pos.le)) (by positivity))
                  hvol_nn
            _ = (3 * (2 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) * vol * C_t2) *
                  (‖α‖ ^ (-((n + 1 : ℕ) : ℝ)) * L ^ (n + 1)) * L ^ 2 := by ring
            _ = _ := by rw [show L = gaussLen α from rfl, hscale]; ring
  rw [hsplit_int, add_sub_right_comm]
  refine (norm_add_le _ _).trans ?_
  dsimp only [C_int]
  have hfac : 0 ≤ (‖α‖ / α.re) ^ (((n + 1 : ℕ) : ℝ) / 2) * L ^ 2 * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) := by positivity
  nlinarith [hpart1, hpart2]

/-! ## Section 3: Freezing `ψ(y) → ψ(x)` & full parametrix trace evaluation -/

/-- Uniform `C^2` Taylor bounds for smooth `ψ : Func (n + 1)` on the bounded domain `Ω`. -/
theorem exists_psi_taylor2_bound {Ω : Set (V (n + 1))} (hΩ : Domain Ω)
    {ψ : Func (n + 1)} (hψ : ContDiff ℝ ∞ ψ) :
    ∃ (M₀ M₁ M₂ : ℝ), 0 ≤ M₀ ∧ 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      ∀ x ∈ Ω, ‖ψ x‖ ≤ M₀ ∧ ‖fderiv ℝ ψ x‖ ≤ M₁ ∧
        (∀ y ∈ closure Ω, ‖ψ y - ψ x‖ ≤ M₁ * ‖y - x‖) ∧
        (∀ y ∈ Ω, ‖ψ y - ψ x - fderiv ℝ ψ x (y - x)‖ ≤ M₂ * ‖y - x‖ ^ 2) := by
  obtain ⟨R₀, hR₀⟩ := hΩ.2.2.2.1.subset_closedBall (0 : V (n + 1))
  let R : ℝ := max R₀ 1
  have hΩ_sub : closure Ω ⊆ closedBall (0 : V (n + 1)) R :=
    closure_minimal (hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))) isClosed_closedBall
  have hcomp : IsCompact (closedBall (0 : V (n + 1)) R) := isCompact_closedBall _ _
  obtain ⟨M₀', hM₀'⟩ := hcomp.exists_bound_of_continuousOn hψ.continuous.continuousOn
  obtain ⟨M₁', hM₁'⟩ := hcomp.exists_bound_of_continuousOn (hψ.continuous_fderiv (by simp)).continuousOn
  obtain ⟨M₂', hM₂'⟩ := hcomp.exists_bound_of_continuousOn
    ((hψ.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).continuous_fderiv one_ne_zero).continuousOn
  let M₀ : ℝ := max M₀' 0
  let M₁ : ℝ := max M₁' 0
  let M₂ : ℝ := max M₂' 0
  refine ⟨M₀, M₁, M₂, le_max_right _ _, le_max_right _ _, le_max_right _ _, fun x hx => ?_⟩
  have hxB : x ∈ closedBall (0 : V (n + 1)) R := hΩ_sub (subset_closure hx)
  refine ⟨(hM₀' x hxB).trans (le_max_left _ _), (hM₁' x hxB).trans (le_max_left _ _), fun y hy => ?_, fun y hy => ?_⟩
  · have hyB : y ∈ closedBall (0 : V (n + 1)) R := hΩ_sub hy
    exact Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := closedBall 0 R)
      (fun w _ => hψ.differentiable (by simp) w)
      (fun w hw => (hM₁' w hw).trans (le_max_left _ _))
      (convex_closedBall 0 R) hxB hyB
  · have hyB : y ∈ closedBall (0 : V (n + 1)) R := hΩ_sub (subset_closure hy)
    -- FTC: ψ y - ψ x - fderiv ℝ ψ x (y - x) = ∫ t in 0..1, (fderiv ℝ ψ (x + t • (y - x)) - fderiv ℝ ψ x) (y - x)
    have hftc : ψ y - ψ x - fderiv ℝ ψ x (y - x) =
        ∫ t in (0 : ℝ)..1, (fderiv ℝ ψ (x + t • (y - x)) - fderiv ℝ ψ x) (y - x) := by
      have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt
          (fun r : ℝ => ψ (x + r • (y - x)) - r • fderiv ℝ ψ x (y - x))
          ((fderiv ℝ ψ (x + t • (y - x)) - fderiv ℝ ψ x) (y - x)) t := fun t _ => by
        have h1 := ((hψ.differentiable (by simp) (x + t • (y - x))).hasFDerivAt).comp_hasDerivAt t
          (((hasDerivAt_id t).smul_const (y - x)).const_add x)
        have h2 := (hasDerivAt_id t).smul_const (fderiv ℝ ψ x (y - x))
        refine (h1.sub h2).congr_deriv ?_
        simp only [one_smul]; rfl
      have hc : Continuous (fun t : ℝ => (fderiv ℝ ψ (x + t • (y - x)) - fderiv ℝ ψ x) (y - x)) :=
        (((hψ.continuous_fderiv (by simp)).comp (continuous_const.add (continuous_id.smul continuous_const))).sub
          continuous_const).clm_apply continuous_const
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)
      have h' : (ψ (x + (1 : ℝ) • (y - x)) - (1 : ℝ) • fderiv ℝ ψ x (y - x)) -
          (ψ (x + (0 : ℝ) • (y - x)) - (0 : ℝ) • fderiv ℝ ψ x (y - x)) =
          ψ y - ψ x - fderiv ℝ ψ x (y - x) := by
        simp only [one_smul, zero_smul, add_zero, add_sub_cancel, sub_zero]; abel
      rw [← h', ← h]
    rw [hftc]
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ closedBall (0 : V (n + 1)) R := fun t ht => by
      have hconv := (convex_closedBall (0 : V (n + 1)) R) hxB hyB (a := 1 - t) (b := t) (by linarith [ht.2]) ht.1 (by ring)
      simpa [show (1 - t) • x + t • y = x + t • (y - x) by module] using hconv
    calc ‖∫ t in (0 : ℝ)..1, (fderiv ℝ ψ (x + t • (y - x)) - fderiv ℝ ψ x) (y - x)‖
        ≤ ∫ t in (0 : ℝ)..1, ‖(fderiv ℝ ψ (x + t • (y - x)) - fderiv ℝ ψ x) (y - x)‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ _t in (0 : ℝ)..1, M₂ * ‖y - x‖ ^ 2 := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (((((hψ.continuous_fderiv (by simp)).comp (continuous_const.add (continuous_id.smul continuous_const))).sub
              continuous_const).clm_apply continuous_const).norm.intervalIntegrable 0 1)
            intervalIntegrable_const fun t ht => ?_
          have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := closedBall 0 R)
            (f := fderiv ℝ ψ) (C := M₂)
            (fun w _ => (hψ.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiable one_ne_zero w)
            (fun w hw => (hM₂' w hw).trans (le_max_left _ _))
            (convex_closedBall 0 R) hxB (hseg t ht)
          have hdt : ‖x + t • (y - x) - x‖ = t * ‖y - x‖ := by
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
          rw [hdt] at hmv
          calc ‖(fderiv ℝ ψ (x + t • (y - x)) - fderiv ℝ ψ x) (y - x)‖
              ≤ ‖fderiv ℝ ψ (x + t • (y - x)) - fderiv ℝ ψ x‖ * ‖y - x‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ (M₂ * (t * ‖y - x‖)) * ‖y - x‖ := mul_le_mul_of_nonneg_right hmv (norm_nonneg _)
            _ = (M₂ * ‖y - x‖ ^ 2) * t := by ring
            _ ≤ M₂ * ‖y - x‖ ^ 2 := mul_le_of_le_one_right (by positivity) ht.2
      _ = M₂ * ‖y - x‖ ^ 2 := by simp

/-- Freezing `ψ(y) → ψ(x)` inside the parametrix square trace integral with `O(ρ^{d/2} L² ‖α‖^{-d/2})` error! -/
theorem exists_heatParamBase_sq_freeze_psi {Ω D : Set (V (n + 1))} (hΩ : Domain Ω)
    (hD : Partition Ω D) (G : HeatGeom Ω D) {ψ : Func (n + 1)} (hψ : ContDiff ℝ ∞ ψ) :
    ∃ C_fr : ℝ, 0 < C_fr ∧
      ∀ {α : ℂ}, 0 < α.re → gaussLen α ≤ G.r₁ / 8 →
        ‖(∫ y, ψ y * (∫ x, (heatParamBase G (α / 2) 1 x y) ^ 2 ∂dx Ω) ∂dx Ω) -
          (∫ x, ψ x * (∫ y, (heatParamBase G (α / 2) 1 x y) ^ 2 ∂dx Ω) ∂dx Ω)‖ ≤
          C_fr * (‖α‖ / α.re) ^ (((n + 1 : ℕ) : ℝ) / 2) * gaussLen α ^ 2 *
            ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) := by
  have := finite_dx hΩ.2.2.2.1
  let vol : ℝ := (dx Ω).real univ
  have hvol_nn : 0 ≤ vol := ENNReal.toReal_nonneg
  obtain ⟨M₀, M₁, M₂, hM₀, hM₁, hM₂, hψ_bd⟩ := exists_psi_taylor2_bound hΩ hψ
  obtain ⟨C_cg0, hCcg0_pos, hcg0⟩ := collar_gauss_integral_bound hΩ 0
  obtain ⟨C_tail, hCtail_pos, htail⟩ := exp_neg_div_sq_le_pow 2 (c := (G.r₁ / 4) ^ 2 / 2) (by have := G.hr₁; positivity)
  let K_sq : ℝ := (2 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) * M₂ * vol *
    ((2 / (1 : ℝ)) * (2 * Real.pi / (1 : ℝ)) ^ (((n + 1 : ℕ) : ℝ) / 2))
  let K_tail : ℝ := (2 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) * M₁ * vol * C_tail *
    (Real.sqrt (2 / (1 / 2 : ℝ)) * (2 * Real.pi / (1 / 2 : ℝ)) ^ (((n + 1 : ℕ) : ℝ) / 2))
  let K_lin : ℝ := (2 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) * M₁ *
    (Real.sqrt (2 / (1 / 2 : ℝ)) * (2 * Real.pi / (1 / 2 : ℝ)) ^ (((n + 1 : ℕ) : ℝ) / 2)) *
    (C_cg0 * Real.sqrt 2)
  let K_ref : ℝ := 7 * (2 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) * M₁ *
    (Real.sqrt (2 / (1 / 2 : ℝ)) * (2 * Real.pi / (1 / 2 : ℝ)) ^ (((n + 1 : ℕ) : ℝ) / 2)) *
    (C_cg0 * Real.sqrt 8)
  let C_fr : ℝ := K_sq + K_tail + K_lin + K_ref + 1
  refine ⟨C_fr, by dsimp only [C_fr, K_sq, K_tail, K_lin, K_ref]; positivity, fun {α} hα hL => ?_⟩
  let L : ℝ := gaussLen α
  have hL_pos : 0 < L := gaussLen_pos hα
  have hL_le1 : L ≤ 1 := hL.trans (by linarith [G.hr₁_one, G.hr₁])
  have hα0 : α ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hα; linarith
  have hαn : 0 < ‖α‖ := norm_pos_iff.mpr hα0
  have hα2 : 0 < (α / 2).re := by simp [hα]
  have hscale := norm_pow_neg_mul_gaussLen_pow (n + 1) hα
  have h2pi_sp : (2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ)) =
      (2 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ)) :=
    Real.mul_rpow (by positivity) hαn.le
  -- Swap the order of integration in the first integral via Fubini on bounded Ω × Ω!
  have hK_cont : Continuous (Function.uncurry (heatParamBase G (α / 2) 1)) :=
    continuous_heatParamBase_uncurry hΩ hD G (α / 2) 1
  let B_K : ℝ := 2 * (4 * Real.pi * ‖α / 2‖) ^ (-((n + 1 : ℕ) : ℝ) / 2)
  have hK_bd : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖heatParamBase G (α / 2) 1 x y‖ ≤ B_K :=
    fun _ hx _ hy => norm_heatParamBase_one_le hΩ G hα2 hx hy
  have hprod_int : Integrable (Function.uncurry fun y x : V (n + 1) =>
      ψ y * (heatParamBase G (α / 2) 1 x y) ^ 2) ((dx Ω).prod (dx Ω)) := by
    have hsm : AEStronglyMeasurable (Function.uncurry fun y x : V (n + 1) =>
        ψ y * (heatParamBase G (α / 2) 1 x y) ^ 2) ((dx Ω).prod (dx Ω)) :=
      ((hψ.continuous.comp continuous_fst).mul ((hK_cont.comp continuous_swap).pow 2)).aestronglyMeasurable
    have hpa : ∀ᵐ p : V (n + 1) × V (n + 1) ∂(dx Ω).prod (dx Ω), p.1 ∈ Ω ∧ p.2 ∈ Ω := by
      have h1 : (dx Ω).prod (dx Ω) = ((volume : Measure (V (n + 1))).prod volume).restrict (Ω ×ˢ Ω) := by
        unfold dx; rw [Measure.prod_restrict]
      rw [h1]; exact ae_restrict_mem (hΩ.2.2.1.measurableSet.prod hΩ.2.2.1.measurableSet)
    refine (integrable_const (M₀ * B_K ^ 2)).mono' hsm (hpa.mono fun p hp => ?_)
    dsimp only [Function.uncurry]
    rw [norm_mul, norm_pow]
    exact mul_le_mul (hψ_bd p.1 hp.1).1 (pow_le_pow_left₀ (norm_nonneg _) (hK_bd p.2 hp.2 p.1 hp.1) 2)
      (sq_nonneg _) hM₀
  have hswap : (∫ y, ψ y * (∫ x, (heatParamBase G (α / 2) 1 x y) ^ 2 ∂dx Ω) ∂dx Ω) =
      ∫ x, (∫ y, ψ y * (heatParamBase G (α / 2) 1 x y) ^ 2 ∂dx Ω) ∂dx Ω := by
    have h1 : (∫ y, ψ y * (∫ x, (heatParamBase G (α / 2) 1 x y) ^ 2 ∂dx Ω) ∂dx Ω) =
        ∫ y, ∫ x, ψ y * (heatParamBase G (α / 2) 1 x y) ^ 2 ∂dx Ω ∂dx Ω :=
      integral_congr_ae (Eventually.of_forall fun y => (integral_const_mul _ _).symm)
    rw [h1, integral_integral_swap hprod_int]
  have hinner_int1 : ∀ x ∈ Ω, Integrable (fun y => ψ y * (heatParamBase G (α / 2) 1 x y) ^ 2) (dx Ω) := fun x hx =>
    (integrable_const (M₀ * B_K ^ 2)).mono'
      ((hψ.continuous.mul ((heatParamBase_contDiff_y G (α / 2) 1 x).continuous.pow 2)).aestronglyMeasurable)
      ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun y hy => by
        rw [norm_mul, norm_pow]
        exact mul_le_mul (hψ_bd y hy).1 (pow_le_pow_left₀ (norm_nonneg _) (hK_bd x hx y hy) 2) (sq_nonneg _) hM₀)
  have hinner_int2 : ∀ x ∈ Ω, Integrable (fun y => ψ x * (heatParamBase G (α / 2) 1 x y) ^ 2) (dx Ω) := fun x hx =>
    (integrable_const (M₀ * B_K ^ 2)).mono'
      ((continuous_const.mul ((heatParamBase_contDiff_y G (α / 2) 1 x).continuous.pow 2)).aestronglyMeasurable)
      ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun y hy => by
        rw [norm_mul, norm_pow]
        exact mul_le_mul (hψ_bd x hx).1 (pow_le_pow_left₀ (norm_nonneg _) (hK_bd x hx y hy) 2) (sq_nonneg _) hM₀)
  have houter1 : Integrable (fun x => ∫ y, ψ y * (heatParamBase G (α / 2) 1 x y) ^ 2 ∂dx Ω) (dx Ω) :=
    hprod_int.integral_prod_right
  have houter2 : Integrable (fun x => ψ x * ∫ y, (heatParamBase G (α / 2) 1 x y) ^ 2 ∂dx Ω) (dx Ω) := by
    have hsm : AEStronglyMeasurable (fun x => ∫ y, (heatParamBase G (α / 2) 1 x y) ^ 2 ∂dx Ω) (dx Ω) :=
      ((hK_cont.pow 2).aestronglyMeasurable (μ := (dx Ω).prod (dx Ω))).integral_prod_right'
    refine (integrable_const (M₀ * (vol * B_K ^ 2))).mono' (hψ.continuous.aestronglyMeasurable.mul hsm)
      ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun x hx => ?_)
    rw [norm_mul]
    have h1 : ‖∫ y, (heatParamBase G (α / 2) 1 x y) ^ 2 ∂dx Ω‖ ≤ vol * B_K ^ 2 := by
      have hi : Integrable (fun y => (heatParamBase G (α / 2) 1 x y) ^ 2) (dx Ω) :=
        ((heatParamBase_contDiff_y G (α / 2) 1 x).continuous.pow 2 |> bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1).integrable (by norm_num)
      calc _ ≤ ∫ y, ‖(heatParamBase G (α / 2) 1 x y) ^ 2‖ ∂dx Ω := norm_integral_le_integral_norm _
        _ ≤ ∫ _y, B_K ^ 2 ∂dx Ω := integral_mono_ae hi.norm (integrable_const _)
            ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun y hy => by
              dsimp only; rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hK_bd x hx y hy) 2)
        _ = vol * B_K ^ 2 := by rw [integral_const, smul_eq_mul]
    exact mul_le_mul (hψ_bd x hx).1 h1 (norm_nonneg _) hM₀
  rw [hswap, ← integral_sub houter1 houter2]
  -- Pointwise bound on each x ∈ Ω!
  let bnd : V (n + 1) → ℝ := fun x =>
    (2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ)) *
      (M₂ * ((2 / (1 : ℝ)) * (2 * Real.pi / (1 : ℝ)) ^ (((n + 1 : ℕ) : ℝ) / 2)) * L ^ (n + 3) +
       M₁ * C_tail * (Real.sqrt (2 / (1 / 2 : ℝ)) * (2 * Real.pi / (1 / 2 : ℝ)) ^ (((n + 1 : ℕ) : ℝ) / 2)) * L ^ (n + 4) +
       M₁ * (Real.sqrt (2 / (1 / 2 : ℝ)) * (2 * Real.pi / (1 / 2 : ℝ)) ^ (((n + 1 : ℕ) : ℝ) / 2)) * L ^ (n + 2) *
         Real.exp (-((sd Ω x) ^ 2) / (2 * L ^ 2)) +
       7 * M₁ * (Real.sqrt (2 / (1 / 2 : ℝ)) * (2 * Real.pi / (1 / 2 : ℝ)) ^ (((n + 1 : ℕ) : ℝ) / 2)) * L ^ (n + 2) *
         Real.exp (-((sd Ω x) ^ 2) / (8 * L ^ 2)))
  have hbnd_int : Integrable bnd (dx Ω) := by
    refine integrable_real_of_continuous hΩ ?_
    dsimp only [bnd]; have hsd := Collar.sd_cont Ω; fun_prop
  have hpt_x : ∀ x ∈ Ω,
      ‖(∫ y, ψ y * (heatParamBase G (α / 2) 1 x y) ^ 2 ∂dx Ω) -
        ψ x * ∫ y, (heatParamBase G (α / 2) 1 x y) ^ 2 ∂dx Ω‖ ≤ bnd x := fun x hx => by
    rw [← integral_const_mul, ← integral_sub (hinner_int1 x hx) (hinner_int2 x hx)]
    let g₁ : V (n + 1) → ℂ := fun y => cGauss (n + 1) (α / 2) (y - x)
    let g₂ : V (n + 1) → ℂ := fun y => cGauss (n + 1) (α / 2) (y - reflectPt Ω x)
    let c_x : ℝ := colBump G (sd Ω x)
    let ε_x : ℝ := partSign D (retract Ω x)
    let refTerm : V (n + 1) → ℂ := fun y =>
      ((locBump G (y - x) : ℝ) : ℂ) ^ 2 *
        (((c_x : ℂ) * (ε_x : ℂ) * g₂ y) ^ 2 + 2 * (c_x : ℂ) * (ε_x : ℂ) * g₁ y * g₂ y)
    let t_quad : V (n + 1) → ℂ := fun y =>
      (ψ y - ψ x - fderiv ℝ ψ x (y - x)) * ((locBump G (y - x) : ℝ) : ℂ) ^ 2 * g₁ y ^ 2
    let t_tail : V (n + 1) → ℂ := fun y =>
      fderiv ℝ ψ x (y - x) * (((locBump G (y - x) : ℝ) : ℂ) ^ 2 - 1) * g₁ y ^ 2
    let t_lin : V (n + 1) → ℂ := fun y => fderiv ℝ ψ x (y - x) * g₁ y ^ 2
    let t_ref : V (n + 1) → ℂ := fun y => (ψ y - ψ x) * refTerm y
    have hloc_c : Continuous (fun y : V (n + 1) => ((locBump G (y - x) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((locBump G).continuous.comp (continuous_id.sub (continuous_const (y := x))))
    have hg1_c : Continuous g₁ :=
      (cGauss_contDiff (n + 1) (α / 2)).continuous.comp (continuous_id.sub (continuous_const (y := x)))
    have hg2_c : Continuous g₂ :=
      (cGauss_contDiff (n + 1) (α / 2)).continuous.comp (continuous_id.sub (continuous_const (y := reflectPt Ω x)))
    have hfd_c : Continuous (fun y : V (n + 1) => fderiv ℝ ψ x (y - x)) :=
      (fderiv ℝ ψ x).continuous.comp (continuous_id.sub (continuous_const (y := x)))
    have hcont_q : Continuous t_quad :=
      (((hψ.continuous.sub continuous_const).sub hfd_c).mul (hloc_c.pow 2)).mul (hg1_c.pow 2)
    have hcont_t : Continuous t_tail :=
      (hfd_c.mul ((hloc_c.pow 2).sub continuous_const)).mul (hg1_c.pow 2)
    have hcont_l : Continuous t_lin := hfd_c.mul (hg1_c.pow 2)
    have hcont_r : Continuous t_ref :=
      (hψ.continuous.sub continuous_const).mul
        ((hloc_c.pow 2).mul (((continuous_const.mul hg2_c).pow 2).add ((continuous_const.mul hg1_c).mul hg2_c)))
    have hiq := (bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 hcont_q).integrable (by norm_num)
    have hit := (bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 hcont_t).integrable (by norm_num)
    have hil := (bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 hcont_l).integrable (by norm_num)
    have hir := (bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 hcont_r).integrable (by norm_num)
    have hi12 : Integrable (fun y => t_quad y + t_tail y) (dx Ω) := hiq.add hit
    have hi34 : Integrable (fun y => t_lin y + t_ref y) (dx Ω) := hil.add hir
    have hsplit_y : (∫ y, (ψ y * (heatParamBase G (α / 2) 1 x y) ^ 2 -
          ψ x * (heatParamBase G (α / 2) 1 x y) ^ 2) ∂dx Ω) =
        ((∫ y, t_quad y ∂dx Ω) + (∫ y, t_tail y ∂dx Ω)) + ((∫ y, t_lin y ∂dx Ω) + (∫ y, t_ref y ∂dx Ω)) := by
      rw [← integral_add hiq hit, ← integral_add hil hir, ← integral_add hi12 hi34]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      unfold heatParamBase; dsimp only [t_quad, t_tail, t_lin, t_ref, refTerm, g₁, g₂, c_x, ε_x]
      simp only [Complex.ofReal_one, one_mul]; push_cast; ring
    rw [hsplit_y]
    have hg_sq_norm : ∀ w : V (n + 1), ‖cGauss (n + 1) (α / 2) w ^ 2‖ =
        (2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ)) * Real.exp (-1 * ‖w‖ ^ 2 / L ^ 2) := fun w => by
      rw [norm_pow, norm_cGauss_half (n + 1) hα w, mul_pow, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul (by positivity), ← Real.exp_natCast_mul]
      congr 1; · congr 1; ring
      · congr 1; dsimp only [L]; push_cast; ring
    -- Bound 1: t_quad
    have hq_bd : ‖∫ y, t_quad y ∂dx Ω‖ ≤
        (2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ)) * M₂ *
          ((2 / (1 : ℝ)) * (2 * Real.pi / (1 : ℝ)) ^ (((n + 1 : ℕ) : ℝ) / 2)) * L ^ (n + 3) := by
      have hdom : Integrable (fun y : V (n + 1) =>
          ((2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ)) * M₂) *
            (‖y - x‖ ^ 2 * Real.exp (-1 * ‖y - x‖ ^ 2 / L ^ 2))) volume :=
        ((integrable_and_integral_norm_sq_mul_exp_neg_div (n + 1) zero_lt_one hL_pos).1.comp_sub_right x).const_mul _
      calc ‖∫ y, t_quad y ∂dx Ω‖
          ≤ ∫ y, ‖t_quad y‖ ∂dx Ω := norm_integral_le_integral_norm _
        _ ≤ ∫ y, ((2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ)) * M₂) *
              (‖y - x‖ ^ 2 * Real.exp (-1 * ‖y - x‖ ^ 2 / L ^ 2)) ∂dx Ω := by
            refine integral_mono_ae hiq.norm hdom.integrableOn ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun y hy => ?_)
            dsimp only [t_quad, g₁]
            rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (locBump G).nonneg, hg_sq_norm]
            have hloc1 : locBump G (y - x) ^ 2 ≤ 1 := pow_le_one₀ (locBump G).nonneg (locBump G).le_one
            have hr2 := (hψ_bd x hx).2.2.2 y hy
            calc ‖ψ y - ψ x - fderiv ℝ ψ x (y - x)‖ * locBump G (y - x) ^ 2 *
                  ((2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ)) * Real.exp (-1 * ‖y - x‖ ^ 2 / L ^ 2))
                ≤ (M₂ * ‖y - x‖ ^ 2 * 1) *
                    ((2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ)) * Real.exp (-1 * ‖y - x‖ ^ 2 / L ^ 2)) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul hr2 hloc1 (sq_nonneg _) (by positivity)) (by positivity)
              _ = _ := by ring
        _ ≤ ∫ y : V (n + 1), ((2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ)) * M₂) *
              (‖y - x‖ ^ 2 * Real.exp (-1 * ‖y - x‖ ^ 2 / L ^ 2)) :=
            setIntegral_le_integral hdom (Eventually.of_forall fun _ => by positivity)
        _ = ((2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ)) * M₂) *
              ∫ v : V (n + 1), ‖v‖ ^ 2 * Real.exp (-1 * ‖v‖ ^ 2 / L ^ 2) := by
            rw [integral_const_mul,
              integral_sub_right_eq_self (fun v : V (n + 1) => ‖v‖ ^ 2 * Real.exp (-1 * ‖v‖ ^ 2 / L ^ 2)) x]
        _ ≤ _ := by
            have := (integrable_and_integral_norm_sq_mul_exp_neg_div (n + 1) zero_lt_one hL_pos).2
            rw [show (n + 1) + 2 = n + 3 by omega] at this
            exact (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq (by ring)
    -- Bound 2: t_tail (zero for ‖y - x‖ ≤ G.r₁ / 4!)
    have ht_bd : ‖∫ y, t_tail y ∂dx Ω‖ ≤
        (2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ)) * M₁ * C_tail *
          (Real.sqrt (2 / (1 / 2 : ℝ)) * (2 * Real.pi / (1 / 2 : ℝ)) ^ (((n + 1 : ℕ) : ℝ) / 2)) * L ^ (n + 4) := by
      let M_t : ℝ := (2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ)) * M₁ * Real.exp (-((G.r₁ / 4) ^ 2 / 2) / L ^ 2)
      have hdom : Integrable (fun y : V (n + 1) => M_t * (‖y - x‖ * Real.exp (-(1 / 2 : ℝ) * ‖y - x‖ ^ 2 / L ^ 2))) volume :=
        ((integrable_and_integral_norm_mul_exp_neg_div (n + 1) (by norm_num : (0 : ℝ) < 1 / 2) hL_pos).1.comp_sub_right x).const_mul M_t
      calc ‖∫ y, t_tail y ∂dx Ω‖
          ≤ ∫ y, ‖t_tail y‖ ∂dx Ω := norm_integral_le_integral_norm _
        _ ≤ ∫ y, M_t * (‖y - x‖ * Real.exp (-(1 / 2 : ℝ) * ‖y - x‖ ^ 2 / L ^ 2)) ∂dx Ω := by
            refine integral_mono_ae hit.norm hdom.integrableOn ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun y _ => ?_)
            by_cases hnear : ‖y - x‖ ≤ G.r₁ / 4
            · have hloc1 : locBump G (y - x) = 1 :=
                (locBump G).one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right]; exact hnear)
              dsimp only [t_tail]; rw [hloc1]; simp; dsimp only [M_t]; positivity
            · have hgt : G.r₁ / 4 < ‖y - x‖ := not_le.mp hnear
              dsimp only [t_tail, g₁]
              rw [norm_mul, norm_mul, hg_sq_norm]
              have hloc_le : ‖((locBump G (y - x) : ℝ) : ℂ) ^ 2 - 1‖ ≤ 1 := by
                rw [show ((locBump G (y - x) : ℝ) : ℂ) ^ 2 - 1 = (((locBump G (y - x) ^ 2 - 1 : ℝ) : ℂ)) by push_cast; ring,
                  Complex.norm_real, Real.norm_eq_abs, abs_le]
                constructor <;> nlinarith [(locBump G).nonneg (x := y - x), (locBump G).le_one (x := y - x)]
              have hdf : ‖fderiv ℝ ψ x (y - x)‖ ≤ M₁ * ‖y - x‖ :=
                (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hψ_bd x hx).2.1 (norm_nonneg _))
              have hexp : Real.exp (-1 * ‖y - x‖ ^ 2 / L ^ 2) ≤
                  Real.exp (-((G.r₁ / 4) ^ 2 / 2) / L ^ 2) * Real.exp (-(1 / 2 : ℝ) * ‖y - x‖ ^ 2 / L ^ 2) := by
                rw [← Real.exp_add]
                refine Real.exp_le_exp.mpr ?_
                have hsq := pow_le_pow_left₀ (by have := G.hr₁; positivity) hgt.le 2
                rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg L)
              calc ‖fderiv ℝ ψ x (y - x)‖ * ‖((locBump G (y - x) : ℝ) : ℂ) ^ 2 - 1‖ *
                    ((2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ)) * Real.exp (-1 * ‖y - x‖ ^ 2 / L ^ 2))
                  ≤ (M₁ * ‖y - x‖ * 1) *
                      ((2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ)) *
                        (Real.exp (-((G.r₁ / 4) ^ 2 / 2) / L ^ 2) * Real.exp (-(1 / 2 : ℝ) * ‖y - x‖ ^ 2 / L ^ 2))) :=
                    mul_le_mul (mul_le_mul hdf hloc_le (norm_nonneg _) (by positivity))
                      (mul_le_mul_of_nonneg_left hexp (by positivity)) (by positivity) (by positivity)
                _ = M_t * (‖y - x‖ * Real.exp (-(1 / 2 : ℝ) * ‖y - x‖ ^ 2 / L ^ 2)) := by dsimp only [M_t]; ring
        _ ≤ ∫ y : V (n + 1), M_t * (‖y - x‖ * Real.exp (-(1 / 2 : ℝ) * ‖y - x‖ ^ 2 / L ^ 2)) :=
            setIntegral_le_integral hdom (Eventually.of_forall fun _ => by dsimp only [M_t]; positivity)
        _ = M_t * ∫ v : V (n + 1), ‖v‖ * Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2 / L ^ 2) := by
            rw [integral_const_mul,
              integral_sub_right_eq_self (fun v : V (n + 1) => ‖v‖ * Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2 / L ^ 2)) x]
        _ ≤ _ := by
            have hm := (integrable_and_integral_norm_mul_exp_neg_div (n + 1) (by norm_num : (0 : ℝ) < 1 / 2) hL_pos).2
            have ht := htail L hL_pos
            rw [show (n + 1) + 1 = n + 2 by omega] at hm
            dsimp only [M_t]
            calc (2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ)) * M₁ * Real.exp (-((G.r₁ / 4) ^ 2 / 2) / L ^ 2) *
                  ∫ v : V (n + 1), ‖v‖ * Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2 / L ^ 2)
                ≤ (2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ)) * M₁ * (C_tail * L ^ 2) *
                    ((Real.sqrt (2 / (1 / 2 : ℝ)) * (2 * Real.pi / (1 / 2 : ℝ)) ^ (((n + 1 : ℕ) : ℝ) / 2)) * L ^ (n + 2)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left ht (by positivity)) hm
                    (integral_nonneg fun _ => by positivity) (by positivity)
              _ = _ := by rw [show n + 4 = 2 + (n + 2) by omega, pow_add]; ring
    -- Bound 3: t_lin via oddness on ℝ^{n+1} → -∫_{Ωᶜ} t_lin!
    have hl_bd : ‖∫ y, t_lin y ∂dx Ω‖ ≤
        (2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ)) * M₁ *
          (Real.sqrt (2 / (1 / 2 : ℝ)) * (2 * Real.pi / (1 / 2 : ℝ)) ^ (((n + 1 : ℕ) : ℝ) / 2)) *
          L ^ (n + 2) * Real.exp (-((sd Ω x) ^ 2) / (2 * L ^ 2)) := by
      have htlin_full_int : Integrable t_lin volume := by
        have hdom : Integrable (fun y : V (n + 1) =>
            ((2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ)) * M₁) *
              (‖y - x‖ * Real.exp (-1 * ‖y - x‖ ^ 2 / L ^ 2))) volume :=
          ((integrable_and_integral_norm_mul_exp_neg_div (n + 1) zero_lt_one hL_pos).1.comp_sub_right x).const_mul _
        refine hdom.mono' hcont_l.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
        dsimp only [t_lin, g₁]; rw [norm_mul, hg_sq_norm]
        have hdf : ‖fderiv ℝ ψ x (y - x)‖ ≤ M₁ * ‖y - x‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hψ_bd x hx).2.1 (norm_nonneg _))
        exact (mul_le_mul_of_nonneg_right hdf (by positivity)).trans_eq (by ring)
      have htlin_full_zero : (∫ y : V (n + 1), t_lin y) = 0 := by
        have htr : (∫ y : V (n + 1), t_lin y) = ∫ v : V (n + 1), fderiv ℝ ψ x v * cGauss (n + 1) (α / 2) v ^ 2 :=
          integral_sub_right_eq_self (fun v : V (n + 1) => fderiv ℝ ψ x v * cGauss (n + 1) (α / 2) v ^ 2) x
        rw [htr]
        have hneg : (∫ v : V (n + 1), fderiv ℝ ψ x v * cGauss (n + 1) (α / 2) v ^ 2) =
            -(∫ v : V (n + 1), fderiv ℝ ψ x v * cGauss (n + 1) (α / 2) v ^ 2) := by
          conv_lhs => rw [← integral_neg_eq_self (μ := volume)
            (fun v : V (n + 1) => fderiv ℝ ψ x v * cGauss (n + 1) (α / 2) v ^ 2)]
          rw [← integral_neg]
          refine integral_congr_ae (Eventually.of_forall fun v => ?_)
          dsimp only
          have hcg : cGauss (n + 1) (α / 2) (-v) = cGauss (n + 1) (α / 2) v := by unfold cGauss; simp
          rw [map_neg, hcg]; ring
        have h2 : (2 : ℂ) * (∫ v : V (n + 1), fderiv ℝ ψ x v * cGauss (n + 1) (α / 2) v ^ 2) = 0 := by
          linear_combination hneg
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      have hΩ_eq_neg : (∫ y, t_lin y ∂dx Ω) = -(∫ y in Ωᶜ, t_lin y) := by
        have hadd := integral_add_compl hΩ.2.2.1.measurableSet htlin_full_int
        rw [htlin_full_zero] at hadd
        unfold dx; linear_combination hadd
      rw [hΩ_eq_neg, norm_neg]
      let M_l : ℝ := (2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ)) * M₁ * Real.exp (-((sd Ω x) ^ 2) / (2 * L ^ 2))
      have hdom : Integrable (fun y : V (n + 1) => M_l * (‖y - x‖ * Real.exp (-(1 / 2 : ℝ) * ‖y - x‖ ^ 2 / L ^ 2))) volume :=
        ((integrable_and_integral_norm_mul_exp_neg_div (n + 1) (by norm_num : (0 : ℝ) < 1 / 2) hL_pos).1.comp_sub_right x).const_mul M_l
      calc ‖∫ y in Ωᶜ, t_lin y‖
          ≤ ∫ y in Ωᶜ, ‖t_lin y‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ y in Ωᶜ, M_l * (‖y - x‖ * Real.exp (-(1 / 2 : ℝ) * ‖y - x‖ ^ 2 / L ^ 2)) := by
            refine setIntegral_mono_on htlin_full_int.integrableOn.norm hdom.integrableOn hΩ.2.2.1.measurableSet.compl fun y hy => ?_
            have hsd_le_y : sd Ω x ≤ ‖y - x‖ := by
              rw [sd_inside hx, ← dist_eq_norm, dist_comm]; exact infDist_le_dist_of_mem hy
            have hsd_pos : 0 < sd Ω x := (sd_positive hΩ.2.2.1 (Collar.exterior_nonempty hΩ)).mpr hx
            dsimp only [t_lin, g₁]; rw [norm_mul, hg_sq_norm]
            have hdf : ‖fderiv ℝ ψ x (y - x)‖ ≤ M₁ * ‖y - x‖ :=
              (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hψ_bd x hx).2.1 (norm_nonneg _))
            have hexp : Real.exp (-1 * ‖y - x‖ ^ 2 / L ^ 2) ≤
                Real.exp (-((sd Ω x) ^ 2) / (2 * L ^ 2)) * Real.exp (-(1 / 2 : ℝ) * ‖y - x‖ ^ 2 / L ^ 2) := by
              rw [← Real.exp_add]
              refine Real.exp_le_exp.mpr ?_
              have hsq := pow_le_pow_left₀ hsd_pos.le hsd_le_y 2
              rw [show -((sd Ω x) ^ 2) / (2 * L ^ 2) + -(1 / 2 : ℝ) * ‖y - x‖ ^ 2 / L ^ 2 =
                -(((sd Ω x) ^ 2 + ‖y - x‖ ^ 2) / 2) / L ^ 2 by ring]
              exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg L)
            calc ‖fderiv ℝ ψ x (y - x)‖ * ((2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ)) * Real.exp (-1 * ‖y - x‖ ^ 2 / L ^ 2))
                ≤ (M₁ * ‖y - x‖) * ((2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ)) *
                    (Real.exp (-((sd Ω x) ^ 2) / (2 * L ^ 2)) * Real.exp (-(1 / 2 : ℝ) * ‖y - x‖ ^ 2 / L ^ 2))) :=
                  mul_le_mul hdf (mul_le_mul_of_nonneg_left hexp (by positivity)) (by positivity) (by positivity)
              _ = M_l * (‖y - x‖ * Real.exp (-(1 / 2 : ℝ) * ‖y - x‖ ^ 2 / L ^ 2)) := by dsimp only [M_l]; ring
        _ ≤ ∫ y : V (n + 1), M_l * (‖y - x‖ * Real.exp (-(1 / 2 : ℝ) * ‖y - x‖ ^ 2 / L ^ 2)) :=
            setIntegral_le_integral hdom (Eventually.of_forall fun _ => by dsimp only [M_l]; positivity)
        _ = M_l * ∫ v : V (n + 1), ‖v‖ * Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2 / L ^ 2) := by
            rw [integral_const_mul,
              integral_sub_right_eq_self (fun v : V (n + 1) => ‖v‖ * Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2 / L ^ 2)) x]
        _ ≤ _ := by
            have hm := (integrable_and_integral_norm_mul_exp_neg_div (n + 1) (by norm_num : (0 : ℝ) < 1 / 2) hL_pos).2
            rw [show (n + 1) + 1 = n + 2 by omega] at hm
            exact (mul_le_mul_of_nonneg_left hm (by dsimp only [M_l]; positivity)).trans_eq (by dsimp only [M_l]; ring)
    -- Bound 4: t_ref via reflectPt_dist_ge_half_sd!
    have hr_bd : ‖∫ y, t_ref y ∂dx Ω‖ ≤
        7 * (2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ)) * M₁ *
          (Real.sqrt (2 / (1 / 2 : ℝ)) * (2 * Real.pi / (1 / 2 : ℝ)) ^ (((n + 1 : ℕ) : ℝ) / 2)) *
          L ^ (n + 2) * Real.exp (-((sd Ω x) ^ 2) / (8 * L ^ 2)) := by
      let M_r : ℝ := (2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ)) * M₁ * Real.exp (-((sd Ω x) ^ 2) / (8 * L ^ 2))
      have hdom : Integrable (fun y : V (n + 1) =>
          M_r * (5 * (‖y - reflectPt Ω x‖ * Real.exp (-(1 / 2 : ℝ) * ‖y - reflectPt Ω x‖ ^ 2 / L ^ 2)) +
                 2 * (‖y - x‖ * Real.exp (-(1 / 2 : ℝ) * ‖y - x‖ ^ 2 / L ^ 2)))) volume :=
        ((((integrable_and_integral_norm_mul_exp_neg_div (n + 1) (by norm_num : (0 : ℝ) < 1 / 2) hL_pos).1.comp_sub_right _).const_mul 5).add
          (((integrable_and_integral_norm_mul_exp_neg_div (n + 1) (by norm_num : (0 : ℝ) < 1 / 2) hL_pos).1.comp_sub_right _).const_mul 2)).const_mul M_r
      calc ‖∫ y, t_ref y ∂dx Ω‖
          ≤ ∫ y, ‖t_ref y‖ ∂dx Ω := norm_integral_le_integral_norm _
        _ ≤ ∫ y, M_r * (5 * (‖y - reflectPt Ω x‖ * Real.exp (-(1 / 2 : ℝ) * ‖y - reflectPt Ω x‖ ^ 2 / L ^ 2)) +
              2 * (‖y - x‖ * Real.exp (-(1 / 2 : ℝ) * ‖y - x‖ ^ 2 / L ^ 2))) ∂dx Ω := by
            refine integral_mono_ae hir.norm hdom.integrableOn ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun y hy => ?_)
            by_cases hsupp : sd Ω x ≤ G.r₁ / 2 ∧ ‖y - x‖ ≤ G.r₁ / 2
            · have href := reflectPt_dist_ge_half_sd hΩ G hx hsupp.1 (subset_closure hy) hsupp.2
              have hsd_pos : 0 < sd Ω x := (sd_positive hΩ.2.2.1 (Collar.exterior_nonempty hΩ)).mpr hx
              have hsd_rc : |sd Ω x| ≤ G.r_c := by rw [abs_of_pos hsd_pos]; linarith [G.hr₁_rc, G.hr₁]
              have hnx : ‖normal Ω x‖ = 1 := (G.hcol x hsd_rc).2.1
              have hyx_le_5ref : ‖y - x‖ ≤ 5 * ‖y - reflectPt Ω x‖ := by
                have h1 : y - x = (y - reflectPt Ω x) + (2 * sd Ω x) • normal Ω x := by unfold reflectPt; module
                rw [h1]
                refine (norm_add_le _ _).trans ?_
                rw [norm_smul, hnx, mul_one, Real.norm_of_nonneg (by positivity)]
                linarith
              have hε1 : ‖(ε_x : ℂ)‖ = 1 := by
                rw [Complex.norm_real, Real.norm_eq_abs]
                have hsq := partSign_sq D (retract Ω x)
                exact (Real.sqrt_sq_eq_abs ε_x).symm.trans (by rw [show ε_x ^ 2 = 1 from hsq, Real.sqrt_one])
              have hc1 : ‖(c_x : ℂ)‖ ≤ 1 := by
                rw [Complex.norm_real, Real.norm_of_nonneg (colBump G).nonneg]; exact (colBump G).le_one
              have hloc1 : ‖((locBump G (y - x) : ℝ) : ℂ) ^ 2‖ ≤ 1 := by
                rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (locBump G).nonneg]
                exact pow_le_one₀ (locBump G).nonneg (locBump G).le_one
              have hlip : ‖ψ y - ψ x‖ ≤ M₁ * ‖y - x‖ := (hψ_bd x hx).2.2.1 y (subset_closure hy)
              have hexp_ref_half : Real.exp (-(‖y - reflectPt Ω x‖ ^ 2) / (2 * L ^ 2)) ≤
                  Real.exp (-((sd Ω x) ^ 2) / (8 * L ^ 2)) := by
                refine Real.exp_le_exp.mpr ?_
                have hsq := pow_le_pow_left₀ (by positivity) href 2
                rw [show -((sd Ω x) ^ 2) / (8 * L ^ 2) = -((sd Ω x / 2) ^ 2) / (2 * L ^ 2) by ring]
                exact div_le_div_of_nonneg_right (by linarith) (by positivity)
              have hexp_ref_full : Real.exp (-1 * ‖y - reflectPt Ω x‖ ^ 2 / L ^ 2) ≤
                  Real.exp (-((sd Ω x) ^ 2) / (8 * L ^ 2)) * Real.exp (-(1 / 2 : ℝ) * ‖y - reflectPt Ω x‖ ^ 2 / L ^ 2) := by
                rw [← Real.exp_add]
                refine Real.exp_le_exp.mpr ?_
                have hsq := pow_le_pow_left₀ (by positivity) href 2
                rw [show -((sd Ω x) ^ 2) / (8 * L ^ 2) + -(1 / 2 : ℝ) * ‖y - reflectPt Ω x‖ ^ 2 / L ^ 2 =
                  -(((sd Ω x) ^ 2 / 8) + (1 / 2 : ℝ) * ‖y - reflectPt Ω x‖ ^ 2) / L ^ 2 by ring]
                exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg L)
              have hpre_sq : ((2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ) / 2)) ^ 2 =
                  (2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ)) := by
                rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; congr 1; ring
              dsimp only [t_ref, refTerm]
              rw [norm_mul, norm_mul]
              have h1 : ‖ψ y - ψ x‖ * (‖((locBump G (y - x) : ℝ) : ℂ) ^ 2‖ *
                  ‖((c_x : ℂ) * (ε_x : ℂ) * g₂ y) ^ 2 + 2 * (c_x : ℂ) * (ε_x : ℂ) * g₁ y * g₂ y‖) ≤
                  M₁ * ‖y - x‖ * (‖g₂ y ^ 2‖ + 2 * (‖g₁ y‖ * ‖g₂ y‖)) := by
                have ha : ‖((c_x : ℂ) * (ε_x : ℂ) * g₂ y) ^ 2‖ ≤ ‖g₂ y ^ 2‖ := by
                  rw [norm_pow, norm_pow, norm_mul, norm_mul, hε1, mul_one]
                  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) hc1) 2
                have hb : ‖2 * (c_x : ℂ) * (ε_x : ℂ) * g₁ y * g₂ y‖ ≤ 2 * (‖g₁ y‖ * ‖g₂ y‖) := by
                  rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, hε1, mul_one]
                  have h2c : 2 * ‖(c_x : ℂ)‖ ≤ 2 := mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 2) hc1
                  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2c (norm_nonneg _)) (norm_nonneg _)).trans_eq (by ring)
                have hsum := (norm_add_le _ _).trans (add_le_add ha hb)
                exact mul_le_mul hlip ((mul_le_of_le_one_left (norm_nonneg _) hloc1).trans hsum) (by positivity) (by positivity)
              refine h1.trans ?_
              have htA : M₁ * ‖y - x‖ * ‖g₂ y ^ 2‖ ≤
                  M_r * (5 * (‖y - reflectPt Ω x‖ * Real.exp (-(1 / 2 : ℝ) * ‖y - reflectPt Ω x‖ ^ 2 / L ^ 2))) := by
                dsimp only [g₂]; rw [hg_sq_norm]
                calc M₁ * ‖y - x‖ * ((2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ)) * Real.exp (-1 * ‖y - reflectPt Ω x‖ ^ 2 / L ^ 2))
                    ≤ M₁ * (5 * ‖y - reflectPt Ω x‖) *
                        ((2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ)) *
                          (Real.exp (-((sd Ω x) ^ 2) / (8 * L ^ 2)) * Real.exp (-(1 / 2 : ℝ) * ‖y - reflectPt Ω x‖ ^ 2 / L ^ 2))) :=
                      mul_le_mul (mul_le_mul_of_nonneg_left hyx_le_5ref hM₁)
                        (mul_le_mul_of_nonneg_left hexp_ref_full (by positivity)) (by positivity) (by positivity)
                  _ = _ := by dsimp only [M_r]; ring
              have htB : M₁ * ‖y - x‖ * (2 * (‖g₁ y‖ * ‖g₂ y‖)) ≤
                  M_r * (2 * (‖y - x‖ * Real.exp (-(1 / 2 : ℝ) * ‖y - x‖ ^ 2 / L ^ 2))) := by
                dsimp only [g₁, g₂]; rw [norm_cGauss_half (n + 1) hα, norm_cGauss_half (n + 1) hα]
                have hprod : ((2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) * Real.exp (-(‖y - x‖ ^ 2) / (2 * L ^ 2))) *
                    ((2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) * Real.exp (-(‖y - reflectPt Ω x‖ ^ 2) / (2 * L ^ 2))) =
                    (2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ)) *
                      (Real.exp (-(1 / 2 : ℝ) * ‖y - x‖ ^ 2 / L ^ 2) * Real.exp (-(‖y - reflectPt Ω x‖ ^ 2) / (2 * L ^ 2))) := by
                  rw [show -(‖y - x‖ ^ 2) / (2 * L ^ 2) = -(1 / 2 : ℝ) * ‖y - x‖ ^ 2 / L ^ 2 by ring, ← hpre_sq]
                  ring
                rw [show gaussLen α = L from rfl, hprod]
                calc M₁ * ‖y - x‖ * (2 * ((2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ)) *
                      (Real.exp (-(1 / 2 : ℝ) * ‖y - x‖ ^ 2 / L ^ 2) * Real.exp (-(‖y - reflectPt Ω x‖ ^ 2) / (2 * L ^ 2)))))
                    ≤ M₁ * ‖y - x‖ * (2 * ((2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ)) *
                        (Real.exp (-(1 / 2 : ℝ) * ‖y - x‖ ^ 2 / L ^ 2) * Real.exp (-((sd Ω x) ^ 2) / (8 * L ^ 2))))) :=
                      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                        (mul_le_mul_of_nonneg_left hexp_ref_half (Real.exp_pos _).le) (by positivity)) zero_le_two) (by positivity)
                  _ = _ := by dsimp only [M_r]; ring
              linarith
            · have hzero : t_ref y = 0 := by
                dsimp only [t_ref, refTerm, c_x]
                rw [not_and_or, not_le, not_le] at hsupp
                rcases hsupp with hsd | hyx
                · have hsd_pos : 0 < sd Ω x := (sd_positive hΩ.2.2.1 (Collar.exterior_nonempty hΩ)).mpr hx
                  have hc0 : colBump G (sd Ω x) = 0 :=
                    (colBump G).zero_of_le_dist (by rw [Real.dist_eq, sub_zero, abs_of_pos hsd_pos]; exact hsd.le)
                  simp [hc0]
                · have hl0 : locBump G (y - x) = 0 :=
                    (locBump G).zero_of_le_dist (by rw [dist_zero_right]; exact hyx.le)
                  simp [hl0]
              dsimp only; rw [hzero, norm_zero]; dsimp only [M_r]; positivity
        _ ≤ ∫ y : V (n + 1), M_r * (5 * (‖y - reflectPt Ω x‖ * Real.exp (-(1 / 2 : ℝ) * ‖y - reflectPt Ω x‖ ^ 2 / L ^ 2)) +
              2 * (‖y - x‖ * Real.exp (-(1 / 2 : ℝ) * ‖y - x‖ ^ 2 / L ^ 2))) :=
            setIntegral_le_integral hdom (Eventually.of_forall fun _ => by dsimp only [M_r]; positivity)
        _ = M_r * (7 * ∫ v : V (n + 1), ‖v‖ * Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2 / L ^ 2)) := by
            have hi_v := (integrable_and_integral_norm_mul_exp_neg_div (n + 1) (by norm_num : (0 : ℝ) < 1 / 2) hL_pos).1
            rw [integral_const_mul, integral_add ((hi_v.comp_sub_right _).const_mul 5) ((hi_v.comp_sub_right _).const_mul 2),
              integral_const_mul, integral_const_mul,
              integral_sub_right_eq_self (fun v : V (n + 1) => ‖v‖ * Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2 / L ^ 2)) (reflectPt Ω x),
              integral_sub_right_eq_self (fun v : V (n + 1) => ‖v‖ * Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2 / L ^ 2)) x]
            ring
        _ ≤ _ := by
            have hm := (integrable_and_integral_norm_mul_exp_neg_div (n + 1) (by norm_num : (0 : ℝ) < 1 / 2) hL_pos).2
            rw [show (n + 1) + 1 = n + 2 by omega] at hm
            exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (by norm_num)) (by dsimp only [M_r]; positivity)).trans_eq
              (by dsimp only [M_r]; ring)
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))).trans
      (by dsimp only [bnd]; linarith [hq_bd, ht_bd, hl_bd, hr_bd])
  -- Integrate bnd x over x ∈ Ω using collar_gauss_integral_bound hΩ 0!
  have hcol2 : (∫ x, Real.exp (-((sd Ω x) ^ 2) / (2 * L ^ 2)) ∂dx Ω) ≤ C_cg0 * Real.sqrt 2 * L := by
    have h1 := hcg0 (Real.sqrt 2 * L) (by positivity)
    have heq : (fun x : V (n + 1) => (sd Ω x) ^ 0 * Real.exp (-((sd Ω x) ^ 2) / (Real.sqrt 2 * L) ^ 2)) =
        fun x => Real.exp (-((sd Ω x) ^ 2) / (2 * L ^ 2)) := by
      ext x; rw [pow_zero, one_mul, mul_pow, Real.sq_sqrt zero_le_two]
    rw [heq, pow_one] at h1; exact h1.trans_eq (by ring)
  have hcol8 : (∫ x, Real.exp (-((sd Ω x) ^ 2) / (8 * L ^ 2)) ∂dx Ω) ≤ C_cg0 * Real.sqrt 8 * L := by
    have h1 := hcg0 (Real.sqrt 8 * L) (by positivity)
    have heq : (fun x : V (n + 1) => (sd Ω x) ^ 0 * Real.exp (-((sd Ω x) ^ 2) / (Real.sqrt 8 * L) ^ 2)) =
        fun x => Real.exp (-((sd Ω x) ^ 2) / (8 * L ^ 2)) := by
      ext x; rw [pow_zero, one_mul, mul_pow, Real.sq_sqrt (by norm_num)]
    rw [heq, pow_one] at h1; exact h1.trans_eq (by ring)
  have hint_bnd : (∫ x, bnd x ∂dx Ω) ≤
      C_fr * (‖α‖ / α.re) ^ (((n + 1 : ℕ) : ℝ) / 2) * L ^ 2 * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) := by
    have hc2 : Integrable (fun x : V (n + 1) => Real.exp (-((sd Ω x) ^ 2) / (2 * L ^ 2))) (dx Ω) :=
      integrable_real_of_continuous hΩ (by have := Collar.sd_cont Ω; fun_prop)
    have hc8 : Integrable (fun x : V (n + 1) => Real.exp (-((sd Ω x) ^ 2) / (8 * L ^ 2))) (dx Ω) :=
      integrable_real_of_continuous hΩ (by have := Collar.sd_cont Ω; fun_prop)
    let c1 : ℝ := M₂ * ((2 / (1 : ℝ)) * (2 * Real.pi / (1 : ℝ)) ^ (((n + 1 : ℕ) : ℝ) / 2)) * L ^ (n + 3)
    let c2 : ℝ := M₁ * C_tail * (Real.sqrt (2 / (1 / 2 : ℝ)) * (2 * Real.pi / (1 / 2 : ℝ)) ^ (((n + 1 : ℕ) : ℝ) / 2)) * L ^ (n + 4)
    let c3 : ℝ := M₁ * (Real.sqrt (2 / (1 / 2 : ℝ)) * (2 * Real.pi / (1 / 2 : ℝ)) ^ (((n + 1 : ℕ) : ℝ) / 2)) * L ^ (n + 2)
    let c4 : ℝ := 7 * M₁ * (Real.sqrt (2 / (1 / 2 : ℝ)) * (2 * Real.pi / (1 / 2 : ℝ)) ^ (((n + 1 : ℕ) : ℝ) / 2)) * L ^ (n + 2)
    have hsplit_bnd : (∫ x, bnd x ∂dx Ω) =
        (2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ)) *
          (vol * c1 + vol * c2 + c3 * (∫ x, Real.exp (-((sd Ω x) ^ 2) / (2 * L ^ 2)) ∂dx Ω) +
            c4 * (∫ x, Real.exp (-((sd Ω x) ^ 2) / (8 * L ^ 2)) ∂dx Ω)) := by
      have hrew_b : bnd = fun x => (2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ)) *
          (((c1 + c2) + c3 * Real.exp (-((sd Ω x) ^ 2) / (2 * L ^ 2))) +
            c4 * Real.exp (-((sd Ω x) ^ 2) / (8 * L ^ 2))) := by
        ext x; dsimp only [bnd, c1, c2, c3, c4]
      rw [hrew_b, integral_const_mul]
      congr 1
      have h12 : Integrable (fun _ : V (n + 1) => c1 + c2) (dx Ω) := integrable_const _
      have h3 : Integrable (fun x : V (n + 1) => c3 * Real.exp (-((sd Ω x) ^ 2) / (2 * L ^ 2))) (dx Ω) := hc2.const_mul c3
      have h4 : Integrable (fun x : V (n + 1) => c4 * Real.exp (-((sd Ω x) ^ 2) / (8 * L ^ 2))) (dx Ω) := hc8.const_mul c4
      have h123 : Integrable (fun x : V (n + 1) => (c1 + c2) + c3 * Real.exp (-((sd Ω x) ^ 2) / (2 * L ^ 2))) (dx Ω) :=
        h12.add h3
      rw [integral_add h123 h4, integral_add h12 h3, integral_const, smul_eq_mul,
        integral_const_mul, integral_const_mul]
      ring
    rw [hsplit_bnd]
    have hL4 : L ^ (n + 4) ≤ L ^ (n + 3) := pow_le_pow_of_le_one hL_pos.le hL_le1 (by omega)
    have hL3_sp : L ^ (n + 3) = L ^ (n + 1) * L ^ 2 := by rw [← pow_add]
    have hL2_sp : L ^ (n + 2) * L = L ^ (n + 1) * L ^ 2 := by rw [← pow_succ, ← pow_add]
    have hcomb : (2 * Real.pi * ‖α‖) ^ (-((n + 1 : ℕ) : ℝ)) *
        (vol * c1 + vol * c2 + c3 * (∫ x, Real.exp (-((sd Ω x) ^ 2) / (2 * L ^ 2)) ∂dx Ω) +
          c4 * (∫ x, Real.exp (-((sd Ω x) ^ 2) / (8 * L ^ 2)) ∂dx Ω)) ≤
        (K_sq + K_tail + K_lin + K_ref) * (‖α‖ ^ (-((n + 1 : ℕ) : ℝ)) * L ^ (n + 1)) * L ^ 2 := by
      rw [h2pi_sp]
      have ha : vol * c1 = vol * M₂ * ((2 / (1 : ℝ)) * (2 * Real.pi / (1 : ℝ)) ^ (((n + 1 : ℕ) : ℝ) / 2)) * (L ^ (n + 1) * L ^ 2) := by
        dsimp only [c1]; rw [hL3_sp]; ring
      have hb : vol * c2 ≤ vol * M₁ * C_tail * (Real.sqrt (2 / (1 / 2 : ℝ)) * (2 * Real.pi / (1 / 2 : ℝ)) ^ (((n + 1 : ℕ) : ℝ) / 2)) * (L ^ (n + 1) * L ^ 2) := by
        dsimp only [c2]; rw [← hL3_sp]
        have := mul_le_mul_of_nonneg_left hL4 (show 0 ≤ vol * (M₁ * C_tail * (Real.sqrt (2 / (1 / 2 : ℝ)) * (2 * Real.pi / (1 / 2 : ℝ)) ^ (((n + 1 : ℕ) : ℝ) / 2))) by positivity)
        linarith
      have hc : c3 * (∫ x, Real.exp (-((sd Ω x) ^ 2) / (2 * L ^ 2)) ∂dx Ω) ≤
          M₁ * (Real.sqrt (2 / (1 / 2 : ℝ)) * (2 * Real.pi / (1 / 2 : ℝ)) ^ (((n + 1 : ℕ) : ℝ) / 2)) *
            (C_cg0 * Real.sqrt 2) * (L ^ (n + 1) * L ^ 2) := by
        have := mul_le_mul_of_nonneg_left hcol2 (show 0 ≤ c3 by dsimp only [c3]; positivity)
        refine this.trans_eq ?_; dsimp only [c3]; rw [← hL2_sp]; ring
      have hd : c4 * (∫ x, Real.exp (-((sd Ω x) ^ 2) / (8 * L ^ 2)) ∂dx Ω) ≤
          7 * M₁ * (Real.sqrt (2 / (1 / 2 : ℝ)) * (2 * Real.pi / (1 / 2 : ℝ)) ^ (((n + 1 : ℕ) : ℝ) / 2)) *
            (C_cg0 * Real.sqrt 8) * (L ^ (n + 1) * L ^ 2) := by
        have := mul_le_mul_of_nonneg_left hcol8 (show 0 ≤ c4 by dsimp only [c4]; positivity)
        refine this.trans_eq ?_; dsimp only [c4]; rw [← hL2_sp]; ring
      have hsum : vol * c1 + vol * c2 + c3 * (∫ x, Real.exp (-((sd Ω x) ^ 2) / (2 * L ^ 2)) ∂dx Ω) +
          c4 * (∫ x, Real.exp (-((sd Ω x) ^ 2) / (8 * L ^ 2)) ∂dx Ω) ≤
          (vol * M₂ * ((2 / (1 : ℝ)) * (2 * Real.pi / (1 : ℝ)) ^ (((n + 1 : ℕ) : ℝ) / 2)) +
           vol * M₁ * C_tail * (Real.sqrt (2 / (1 / 2 : ℝ)) * (2 * Real.pi / (1 / 2 : ℝ)) ^ (((n + 1 : ℕ) : ℝ) / 2)) +
           M₁ * (Real.sqrt (2 / (1 / 2 : ℝ)) * (2 * Real.pi / (1 / 2 : ℝ)) ^ (((n + 1 : ℕ) : ℝ) / 2)) * (C_cg0 * Real.sqrt 2) +
           7 * M₁ * (Real.sqrt (2 / (1 / 2 : ℝ)) * (2 * Real.pi / (1 / 2 : ℝ)) ^ (((n + 1 : ℕ) : ℝ) / 2)) * (C_cg0 * Real.sqrt 8)) *
            (L ^ (n + 1) * L ^ 2) := by linarith
      refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
      dsimp only [K_sq, K_tail, K_lin, K_ref]; ring
    refine hcomb.trans ?_
    rw [show L = gaussLen α from rfl, hscale]
    dsimp only [C_fr]
    have hfac : 0 ≤ (‖α‖ / α.re) ^ (((n + 1 : ℕ) : ℝ) / 2) * L ^ 2 * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) := by positivity
    nlinarith
  calc ‖∫ x, ((∫ y, ψ y * (heatParamBase G (α / 2) 1 x y) ^ 2 ∂dx Ω) -
          ψ x * ∫ y, (heatParamBase G (α / 2) 1 x y) ^ 2 ∂dx Ω) ∂dx Ω‖
      ≤ ∫ x, ‖(∫ y, ψ y * (heatParamBase G (α / 2) 1 x y) ^ 2 ∂dx Ω) -
          ψ x * ∫ y, (heatParamBase G (α / 2) 1 x y) ^ 2 ∂dx Ω‖ ∂dx Ω :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x, bnd x ∂dx Ω :=
        integral_mono_ae (houter1.sub houter2).norm hbnd_int ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono hpt_x)
    _ ≤ _ := hint_bnd

/-- **Full Parametrix Main-Term Trace Evaluation**:
evaluates `∫_Ω ψ(y) (∫_Ω (heatParamBase G (α/2) 1 x y)² dx) dy` to
`(4π α)^{-(n+1)/2} ∫_Ω ψ + (1/4) (4π α)^{-n/2} (∫_{∂Ω\D} ψ - ∫_D ψ)`
with explicit error `O(ρ^{(n+1)/2} L² ‖α‖^{-(n+1)/2})`! -/
theorem exists_heatParamBase_sq_trace_eval {Ω D : Set (V (n + 1))} (hΩ : Domain Ω)
    (hD : Partition Ω D) (G : HeatGeom Ω D) {ψ : Func (n + 1)} (hψ : ContDiff ℝ ∞ ψ) :
    ∃ C_ev : ℝ, 0 < C_ev ∧
      ∀ {α : ℂ}, 0 < α.re → gaussLen α ≤ G.r₁ / 8 →
        ‖(∫ y, ψ y * (∫ x, (heatParamBase G (α / 2) 1 x y) ^ 2 ∂dx Ω) ∂dx Ω) -
          ((4 * (Real.pi : ℂ) * α) ^ (-((n + 1 : ℕ) : ℂ) / 2) * (∫ x, ψ x ∂dx Ω) +
            (1 / 4 : ℂ) * (4 * (Real.pi : ℂ) * α) ^ (-(n : ℂ) / 2) *
              ((∫ y in frontier Ω \ D, ψ y ∂area Ω) - ∫ y in D, ψ y ∂area Ω))‖ ≤
          C_ev * (‖α‖ / α.re) ^ (((n + 1 : ℕ) : ℝ) / 2) * gaussLen α ^ 2 *
            ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) := by
  have := finite_dx hΩ.2.2.2.1
  let vol : ℝ := (dx Ω).real univ
  have hvol_nn : 0 ≤ vol := ENNReal.toReal_nonneg
  obtain ⟨M₀, M₁, _, hM₀, hM₁, _, hψ_bd⟩ := exists_psi_taylor2_bound hΩ hψ
  obtain ⟨C_fr, hCfr_pos, hfr⟩ := exists_heatParamBase_sq_freeze_psi hΩ hD G hψ
  obtain ⟨C_col_d, hCcold_pos, hcol_d⟩ := collar_heatParamBase_sq_diff_bound hΩ G
  obtain ⟨C_int, hCint_pos, hint_d⟩ := interior_heatParamBase_sq_diff_bound hΩ G
  obtain ⟨C_cg0, hCcg0_pos, hcg0⟩ := collar_gauss_integral_bound hΩ 0
  obtain ⟨C_cg1, hCcg1_pos, hcg1⟩ := collar_gauss_integral_bound hΩ 1
  obtain ⟨C_tail, hCtail_pos, htail⟩ := exp_neg_div_sq_le_pow 2 (c := (G.r₁ / 16) ^ 2) (by have := G.hr₁; positivity)
  obtain ⟨C_bdy, hCbdy_pos, hbdy⟩ := collar_boundary_gauss_eval hΩ hD G.hr_c G.hcol hψ
  let C_ev : ℝ := C_fr + M₀ * ((C_col_d + C_int) * vol + C_col_d * (C_cg0 * Real.sqrt 2)) +
    (4 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ) / 2) * (M₁ * C_cg1 + M₀ * vol * C_tail) + C_bdy + 1
  refine ⟨C_ev, by dsimp only [C_ev]; positivity, fun {α} hα hL => ?_⟩
  let L : ℝ := gaussLen α
  have hL_pos : 0 < L := gaussLen_pos hα
  have hα0 : α ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hα; linarith
  have hαn : 0 < ‖α‖ := norm_pos_iff.mpr hα0
  have hρ_ge1 : 1 ≤ ‖α‖ / α.re := by rw [one_le_div hα]; exact Complex.re_le_norm α
  have hρ_pow_ge1 : 1 ≤ (‖α‖ / α.re) ^ (((n + 1 : ℕ) : ℝ) / 2) := Real.one_le_rpow hρ_ge1 (by positivity)
  have hL_rc : L ≤ G.r_c / 8 := hL.trans (by linarith [G.hr₁_rc, G.hr₁])
  have hpre_norm : ‖(4 * (Real.pi : ℂ) * α) ^ (-((n + 1 : ℕ) : ℂ) / 2)‖ =
      (4 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ) / 2) * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) := by
    have h1 := norm_cGauss_prefactor (n + 1) hα zero_lt_one
    simp only [Complex.ofReal_one, one_mul] at h1
    rw [h1, Real.mul_rpow (by positivity) hαn.le]
  have hexp_norm : ∀ r : ℝ, ‖Complex.exp (-((r : ℂ) ^ 2) / α)‖ = Real.exp (-(r ^ 2) / L ^ 2) := fun r => by
    rw [Complex.norm_exp]
    have hre : (-((r : ℂ) ^ 2) / α).re = -(r ^ 2) / L ^ 2 := by
      rw [neg_div, Complex.neg_re, Complex.div_re, ← Complex.ofReal_pow, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, zero_div, add_zero, Complex.normSq_eq_norm_sq, gaussLen_sq_eq hα]
      field_simp [hα.ne', hαn.ne']
    rw [hre]
  -- Define the intermediate collar-indicator boundary integral!
  let S_near : Set (V (n + 1)) := {x : V (n + 1) | sd Ω x ≤ G.r₁ / 16}
  have hSn_meas : MeasurableSet S_near := (isClosed_le (Collar.sd_cont Ω) continuous_const).measurableSet
  let I_frozen : ℂ := ∫ x, ψ x * (∫ y, (heatParamBase G (α / 2) 1 x y) ^ 2 ∂dx Ω) ∂dx Ω
  let I_model : ℂ :=
    (4 * (Real.pi : ℂ) * α) ^ (-((n + 1 : ℕ) : ℂ) / 2) * (∫ x, ψ x ∂dx Ω) +
    (4 * (Real.pi : ℂ) * α) ^ (-((n + 1 : ℕ) : ℂ) / 2) *
      (∫ x, S_near.indicator (fun x => ψ x * ((partSign D (retract Ω x) : ℝ) : ℂ) *
        Complex.exp (-((sd Ω x : ℂ) ^ 2) / α)) x ∂dx Ω)
  let I_bdy_col : ℂ :=
    (4 * (Real.pi : ℂ) * α) ^ (-((n + 1 : ℕ) : ℂ) / 2) *
      (∫ x, ((collarBump G.r_c G.hr_c (sd Ω x) : ℝ) : ℂ) * ψ (retract Ω x) *
        ((partSign D (retract Ω x) : ℝ) : ℂ) * Complex.exp (-((sd Ω x : ℂ) ^ 2) / α) ∂dx Ω)
  -- Step 1: ‖I_raw - I_frozen‖ ≤ C_fr * ...
  have hs1 := hfr hα hL
  -- Step 2: ‖I_frozen - I_model‖
  have hsm_part : Measurable (fun x : V (n + 1) => ((partSign D (retract Ω x) : ℝ) : ℂ)) := by
    have hret_m : Measurable (retract Ω) := by
      unfold retract normal
      have hsd_m : Measurable (sd Ω) := (Collar.sd_cont Ω).measurable
      have hgr_m : Measurable (gradient (sd Ω)) := by
        unfold gradient
        exact (InnerProductSpace.toDual ℝ (V (n + 1))).symm.continuous.measurable.comp
          (measurable_fderiv ℝ (sd Ω))
      exact measurable_id.add (hsd_m.smul hgr_m.neg)
    have hD_m : MeasurableSet D := hD.2.1.measurableSet
    have hps_m : Measurable (partSign D) := by
      unfold partSign; exact Measurable.ite hD_m measurable_const measurable_const
    exact Complex.continuous_ofReal.measurable.comp (hps_m.comp hret_m)
  have hi_near : Integrable (S_near.indicator fun x =>
      ψ x * ((partSign D (retract Ω x) : ℝ) : ℂ) * Complex.exp (-((sd Ω x : ℂ) ^ 2) / α)) (dx Ω) := by
    have hsm : AEStronglyMeasurable (S_near.indicator fun x =>
        ψ x * ((partSign D (retract Ω x) : ℝ) : ℂ) * Complex.exp (-((sd Ω x : ℂ) ^ 2) / α)) (dx Ω) :=
      ((hψ.continuous.aestronglyMeasurable.mul hsm_part.aestronglyMeasurable).mul
        (by have := Collar.sd_cont Ω; fun_prop : Continuous _).aestronglyMeasurable).indicator hSn_meas
    refine (integrable_const M₀).mono' hsm ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun x hx => ?_)
    by_cases hsn : x ∈ S_near
    · rw [indicator_of_mem hsn, norm_mul, norm_mul, hexp_norm]
      have hε1 : ‖((partSign D (retract Ω x) : ℝ) : ℂ)‖ = 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact (Real.sqrt_sq_eq_abs _).symm.trans (by rw [partSign_sq, Real.sqrt_one])
      rw [hε1, mul_one]
      exact (mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg L)))).trans (hψ_bd x hx).1
    · rw [indicator_of_notMem hsn, norm_zero]; exact hM₀
  have hi_ψ : Integrable ψ (dx Ω) := (bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 hψ.continuous).integrable (by norm_num)
  have hi_froz : Integrable (fun x => ψ x * (∫ y, (heatParamBase G (α / 2) 1 x y) ^ 2 ∂dx Ω)) (dx Ω) := by
    have hK_cont := continuous_heatParamBase_uncurry hΩ hD G (α / 2) 1
    have hα2 : 0 < (α / 2).re := by simp [hα]
    let B_K : ℝ := 2 * (4 * Real.pi * ‖α / 2‖) ^ (-((n + 1 : ℕ) : ℝ) / 2)
    have hsm : AEStronglyMeasurable (fun x => ∫ y, (heatParamBase G (α / 2) 1 x y) ^ 2 ∂dx Ω) (dx Ω) :=
      ((hK_cont.pow 2).aestronglyMeasurable (μ := (dx Ω).prod (dx Ω))).integral_prod_right'
    refine (integrable_const (M₀ * (vol * B_K ^ 2))).mono' (hψ.continuous.aestronglyMeasurable.mul hsm)
      ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun x hx => ?_)
    rw [norm_mul]
    have h1 : ‖∫ y, (heatParamBase G (α / 2) 1 x y) ^ 2 ∂dx Ω‖ ≤ vol * B_K ^ 2 := by
      have hi := ((heatParamBase_contDiff_y G (α / 2) 1 x).continuous.pow 2 |>
        bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1).integrable (by norm_num)
      calc _ ≤ ∫ y, ‖(heatParamBase G (α / 2) 1 x y) ^ 2‖ ∂dx Ω := norm_integral_le_integral_norm _
        _ ≤ ∫ _y, B_K ^ 2 ∂dx Ω := integral_mono_ae hi.norm (integrable_const _)
            ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun y hy => by
              dsimp only; rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_heatParamBase_one_le hΩ G hα2 hx hy) 2)
        _ = vol * B_K ^ 2 := by rw [integral_const, smul_eq_mul]
    exact mul_le_mul (hψ_bd x hx).1 h1 (norm_nonneg _) hM₀
  have hs2 : ‖I_frozen - I_model‖ ≤
      M₀ * ((C_col_d + C_int) * vol + C_col_d * (C_cg0 * Real.sqrt 2)) *
        (‖α‖ / α.re) ^ (((n + 1 : ℕ) : ℝ) / 2) * L ^ 2 * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) := by
    have hmod_eq : I_model = ∫ x, ((4 * (Real.pi : ℂ) * α) ^ (-((n + 1 : ℕ) : ℂ) / 2) * ψ x +
        (4 * (Real.pi : ℂ) * α) ^ (-((n + 1 : ℕ) : ℂ) / 2) *
          S_near.indicator (fun x => ψ x * ((partSign D (retract Ω x) : ℝ) : ℂ) *
            Complex.exp (-((sd Ω x : ℂ) ^ 2) / α)) x) ∂dx Ω := by
      dsimp only [I_model]
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hi_ψ.const_mul _) (hi_near.const_mul _)]
    have hi_mod : Integrable (fun x => (4 * (Real.pi : ℂ) * α) ^ (-((n + 1 : ℕ) : ℂ) / 2) * ψ x +
        (4 * (Real.pi : ℂ) * α) ^ (-((n + 1 : ℕ) : ℂ) / 2) *
          S_near.indicator (fun x => ψ x * ((partSign D (retract Ω x) : ℝ) : ℂ) *
            Complex.exp (-((sd Ω x : ℂ) ^ 2) / α)) x) (dx Ω) :=
      (hi_ψ.const_mul _).add (hi_near.const_mul _)
    rw [hmod_eq]; dsimp only [I_frozen]; rw [← integral_sub hi_froz hi_mod]
    let g2 : V (n + 1) → ℝ := fun x =>
      M₀ * (‖α‖ / α.re) ^ (((n + 1 : ℕ) : ℝ) / 2) * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) *
        ((C_col_d + C_int) * L ^ 2 + C_col_d * L * Real.exp (-((sd Ω x) ^ 2) / (2 * L ^ 2)))
    have hg2_int : Integrable g2 (dx Ω) :=
      integrable_real_of_continuous hΩ (by have := Collar.sd_cont Ω; fun_prop)
    have hcol2 : (∫ x, Real.exp (-((sd Ω x) ^ 2) / (2 * L ^ 2)) ∂dx Ω) ≤ C_cg0 * Real.sqrt 2 * L := by
      have h1 := hcg0 (Real.sqrt 2 * L) (by positivity)
      have heq : (fun x : V (n + 1) => (sd Ω x) ^ 0 * Real.exp (-((sd Ω x) ^ 2) / (Real.sqrt 2 * L) ^ 2)) =
          fun x => Real.exp (-((sd Ω x) ^ 2) / (2 * L ^ 2)) := by
        ext x; rw [pow_zero, one_mul, mul_pow, Real.sq_sqrt zero_le_two]
      rw [heq, pow_one] at h1; exact h1.trans_eq (by ring)
    calc ‖∫ x, _ ∂dx Ω‖
        ≤ ∫ x, ‖ψ x * (∫ y, (heatParamBase G (α / 2) 1 x y) ^ 2 ∂dx Ω) -
            ((4 * (Real.pi : ℂ) * α) ^ (-((n + 1 : ℕ) : ℂ) / 2) * ψ x +
             (4 * (Real.pi : ℂ) * α) ^ (-((n + 1 : ℕ) : ℂ) / 2) *
               S_near.indicator (fun x => ψ x * ((partSign D (retract Ω x) : ℝ) : ℂ) *
                 Complex.exp (-((sd Ω x : ℂ) ^ 2) / α)) x)‖ ∂dx Ω :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x, g2 x ∂dx Ω := by
          refine integral_mono_ae (hi_froz.sub hi_mod).norm hg2_int ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun x hx => ?_)
          dsimp only
          by_cases hsn : x ∈ S_near
          · rw [indicator_of_mem hsn]
            have hfac : ψ x * (∫ y, (heatParamBase G (α / 2) 1 x y) ^ 2 ∂dx Ω) -
                ((4 * (Real.pi : ℂ) * α) ^ (-((n + 1 : ℕ) : ℂ) / 2) * ψ x +
                 (4 * (Real.pi : ℂ) * α) ^ (-((n + 1 : ℕ) : ℂ) / 2) *
                   (ψ x * ((partSign D (retract Ω x) : ℝ) : ℂ) * Complex.exp (-((sd Ω x : ℂ) ^ 2) / α))) =
                ψ x * ((∫ y, (heatParamBase G (α / 2) 1 x y) ^ 2 ∂dx Ω) -
                  (4 * (Real.pi : ℂ) * α) ^ (-((n + 1 : ℕ) : ℂ) / 2) *
                    (1 + ((partSign D (retract Ω x) : ℝ) : ℂ) * Complex.exp (-((sd Ω x : ℂ) ^ 2) / α))) := by ring
            rw [hfac, norm_mul]
            have hc := hcol_d hα hL hx hsn
            refine (mul_le_mul (hψ_bd x hx).1 hc (norm_nonneg _) hM₀).trans ?_
            dsimp only [g2, L]
            have : 0 ≤ M₀ * (‖α‖ / α.re) ^ (((n + 1 : ℕ) : ℝ) / 2) * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) *
                (C_int * gaussLen α ^ 2) := by positivity
            linarith
          · rw [indicator_of_notMem hsn, mul_zero, add_zero]
            have hfac : ψ x * (∫ y, (heatParamBase G (α / 2) 1 x y) ^ 2 ∂dx Ω) -
                (4 * (Real.pi : ℂ) * α) ^ (-((n + 1 : ℕ) : ℂ) / 2) * ψ x =
                ψ x * ((∫ y, (heatParamBase G (α / 2) 1 x y) ^ 2 ∂dx Ω) -
                  (4 * (Real.pi : ℂ) * α) ^ (-((n + 1 : ℕ) : ℂ) / 2)) := by ring
            rw [hfac, norm_mul]
            have hi := hint_d hα hL hx (not_le.mp hsn)
            refine (mul_le_mul (hψ_bd x hx).1 hi (norm_nonneg _) hM₀).trans ?_
            dsimp only [g2, L]
            have h1 : 0 ≤ M₀ * (‖α‖ / α.re) ^ (((n + 1 : ℕ) : ℝ) / 2) * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) *
                (C_col_d * gaussLen α ^ 2 + C_col_d * gaussLen α * Real.exp (-((sd Ω x) ^ 2) / (2 * gaussLen α ^ 2))) := by
              positivity
            linarith
      _ ≤ _ := by
          have hc2 : Integrable (fun x : V (n + 1) => Real.exp (-((sd Ω x) ^ 2) / (2 * L ^ 2))) (dx Ω) :=
            integrable_real_of_continuous hΩ (by have := Collar.sd_cont Ω; fun_prop)
          dsimp only [g2]
          rw [integral_const_mul, integral_add (integrable_const _) (hc2.const_mul _),
            integral_const, smul_eq_mul, integral_const_mul]
          have h1 := mul_le_mul_of_nonneg_left hcol2 (show 0 ≤ C_col_d * L by positivity)
          refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl h1) (by positivity)).trans_eq ?_
          ring
  -- Step 3: ‖I_model - ((4π α)^{-d/2} ∫_Ω ψ + I_bdy_col)‖
  have hs3 : ‖(4 * (Real.pi : ℂ) * α) ^ (-((n + 1 : ℕ) : ℂ) / 2) *
        (∫ x, S_near.indicator (fun x => ψ x * ((partSign D (retract Ω x) : ℝ) : ℂ) *
          Complex.exp (-((sd Ω x : ℂ) ^ 2) / α)) x ∂dx Ω) - I_bdy_col‖ ≤
      (4 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ) / 2) * (M₁ * C_cg1 + M₀ * vol * C_tail) *
        (‖α‖ / α.re) ^ (((n + 1 : ℕ) : ℝ) / 2) * L ^ 2 * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) := by
    have hi_col : Integrable (fun x => ((collarBump G.r_c G.hr_c (sd Ω x) : ℝ) : ℂ) * ψ (retract Ω x) *
        ((partSign D (retract Ω x) : ℝ) : ℂ) * Complex.exp (-((sd Ω x : ℂ) ^ 2) / α)) (dx Ω) := by
      have hret_m : Measurable (retract Ω) := by
        unfold retract normal
        have hsd_m : Measurable (sd Ω) := (Collar.sd_cont Ω).measurable
        have hgr_m : Measurable (gradient (sd Ω)) := by
          unfold gradient
          exact (InnerProductSpace.toDual ℝ (V (n + 1))).symm.continuous.measurable.comp (measurable_fderiv ℝ (sd Ω))
        exact measurable_id.add (hsd_m.smul hgr_m.neg)
      have hsm : AEStronglyMeasurable (fun x => ((collarBump G.r_c G.hr_c (sd Ω x) : ℝ) : ℂ) * ψ (retract Ω x) *
          ((partSign D (retract Ω x) : ℝ) : ℂ) * Complex.exp (-((sd Ω x : ℂ) ^ 2) / α)) (dx Ω) :=
        ((((Complex.continuous_ofReal.comp ((collarBump G.r_c G.hr_c).continuous.comp (Collar.sd_cont Ω))).measurable.mul
          (hψ.continuous.measurable.comp hret_m)).mul hsm_part).mul
          (by have := Collar.sd_cont Ω; fun_prop : Continuous _).measurable).aestronglyMeasurable
      -- Bound on Ω: when collarBump ≠ 0, |sd Ω x| ≤ G.r_c / 2 ≤ G.r_c, so retract Ω x ∈ frontier Ω ⊆ closure Ω!
      obtain ⟨M_cl, hMcl⟩ := hΩ.2.2.2.1.isCompact_closure.exists_bound_of_continuousOn hψ.continuous.continuousOn
      refine (integrable_const (max M_cl 0)).mono' hsm ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun x hx => ?_)
      by_cases hcb : |sd Ω x| ≤ G.r_c / 2
      · have hret_cl : retract Ω x ∈ closure Ω := frontier_subset_closure (G.hcol x (hcb.trans (by linarith [G.hr_c]))).2.2
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (collarBump G.r_c G.hr_c).nonneg,
          hexp_norm]
        have hε1 : ‖((partSign D (retract Ω x) : ℝ) : ℂ)‖ = 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact (Real.sqrt_sq_eq_abs _).symm.trans (by rw [partSign_sq, Real.sqrt_one])
        rw [hε1, mul_one]
        have h1 : collarBump G.r_c G.hr_c (sd Ω x) * ‖ψ (retract Ω x)‖ ≤ max M_cl 0 :=
          (mul_le_of_le_one_left (norm_nonneg _) (collarBump G.r_c G.hr_c).le_one).trans
            ((hMcl _ hret_cl).trans (le_max_left _ _))
        exact (mul_le_of_le_one_right (mul_nonneg (collarBump G.r_c G.hr_c).nonneg (norm_nonneg _))
          (Real.exp_le_one_iff.mpr
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg L)))).trans h1
      · have hcb0 : collarBump G.r_c G.hr_c (sd Ω x) = 0 :=
          (collarBump G.r_c G.hr_c).zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact (not_le.mp hcb).le)
        rw [hcb0]; simp
    dsimp only [I_bdy_col]
    rw [← mul_sub, norm_mul, hpre_norm, ← integral_sub hi_near hi_col]
    let g3 : V (n + 1) → ℝ := fun x =>
      M₁ * (sd Ω x * Real.exp (-((sd Ω x) ^ 2) / L ^ 2)) + M₀ * Real.exp (-((G.r₁ / 16) ^ 2) / L ^ 2)
    have hg3_int : Integrable g3 (dx Ω) :=
      integrable_real_of_continuous hΩ (by have := Collar.sd_cont Ω; fun_prop)
    have hpt3 : ∀ x ∈ Ω, ‖S_near.indicator (fun x => ψ x * ((partSign D (retract Ω x) : ℝ) : ℂ) *
          Complex.exp (-((sd Ω x : ℂ) ^ 2) / α)) x -
        ((collarBump G.r_c G.hr_c (sd Ω x) : ℝ) : ℂ) * ψ (retract Ω x) *
          ((partSign D (retract Ω x) : ℝ) : ℂ) * Complex.exp (-((sd Ω x : ℂ) ^ 2) / α)‖ ≤ g3 x := fun x hx => by
      have hsd_pos : 0 < sd Ω x := (sd_positive hΩ.2.2.1 (Collar.exterior_nonempty hΩ)).mpr hx
      have hε1 : ‖((partSign D (retract Ω x) : ℝ) : ℂ)‖ = 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact (Real.sqrt_sq_eq_abs _).symm.trans (by rw [partSign_sq, Real.sqrt_one])
      by_cases hsn : x ∈ S_near
      · have hsn_le : sd Ω x ≤ G.r₁ / 16 := hsn
        have hsd_rc : |sd Ω x| ≤ G.r_c := by rw [abs_of_pos hsd_pos]; linarith [hsn_le, G.hr₁_rc, G.hr₁]
        have hcb1 : collarBump G.r_c G.hr_c (sd Ω x) = 1 :=
          (collarBump G.r_c G.hr_c).one_of_mem_closedBall (by
            rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos hsd_pos]; dsimp [collarBump]; linarith [hsn_le, G.hr₁_rc, G.hr₁])
        rw [indicator_of_mem hsn, hcb1, Complex.ofReal_one, one_mul,
          show ψ x * ((partSign D (retract Ω x) : ℝ) : ℂ) * Complex.exp (-((sd Ω x : ℂ) ^ 2) / α) -
              ψ (retract Ω x) * ((partSign D (retract Ω x) : ℝ) : ℂ) * Complex.exp (-((sd Ω x : ℂ) ^ 2) / α) =
              (ψ x - ψ (retract Ω x)) * ((partSign D (retract Ω x) : ℝ) : ℂ) * Complex.exp (-((sd Ω x : ℂ) ^ 2) / α) by ring,
          norm_mul, norm_mul, hε1, mul_one, hexp_norm]
        have hret_cl : retract Ω x ∈ closure Ω := frontier_subset_closure (G.hcol x hsd_rc).2.2
        have hnx : ‖normal Ω x‖ = 1 := (G.hcol x hsd_rc).2.1
        have hdist : ‖retract Ω x - x‖ = sd Ω x := by
          rw [show retract Ω x - x = sd Ω x • normal Ω x by unfold retract; abel,
            norm_smul, hnx, mul_one, Real.norm_of_nonneg hsd_pos.le]
        have hlip : ‖ψ x - ψ (retract Ω x)‖ ≤ M₁ * sd Ω x := by
          rw [norm_sub_rev, ← hdist]; exact (hψ_bd x hx).2.2.1 _ hret_cl
        dsimp only [g3]
        have h1 := mul_le_mul_of_nonneg_right hlip (Real.exp_pos (-((sd Ω x) ^ 2) / L ^ 2)).le
        have h2 : 0 ≤ M₀ * Real.exp (-((G.r₁ / 16) ^ 2) / L ^ 2) := by positivity
        linarith
      · have hgt : G.r₁ / 16 < sd Ω x := not_le.mp hsn
        rw [indicator_of_notMem hsn, zero_sub, norm_neg, norm_mul, norm_mul, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg (collarBump G.r_c G.hr_c).nonneg, hε1, mul_one, hexp_norm]
        by_cases hcb : |sd Ω x| ≤ G.r_c / 2
        · have hret_cl : retract Ω x ∈ closure Ω := frontier_subset_closure (G.hcol x (hcb.trans (by linarith [G.hr_c]))).2.2
          have hψ_ret : ‖ψ (retract Ω x)‖ ≤ M₀ := by
            -- Obtain via closure of Ω!
            have h1 : ∀ y ∈ closure Ω, ‖ψ y‖ ≤ M₀ := fun y hy => by
              -- Use continuity of ψ on closure Ω and ‖ψ z‖ ≤ M₀ on Ω!
              obtain ⟨u, huΩ, hu_tend⟩ := mem_closure_iff_seq_limit.mp hy
              exact le_of_tendsto (hψ.continuous.norm.continuousAt.tendsto.comp hu_tend)
                (Eventually.of_forall fun k => (hψ_bd (u k) (huΩ k)).1)
            exact h1 _ hret_cl
          have hexp : Real.exp (-((sd Ω x) ^ 2) / L ^ 2) ≤ Real.exp (-((G.r₁ / 16) ^ 2) / L ^ 2) := by
            refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (sq_nonneg L))
            have hsq := pow_le_pow_left₀ (by have := G.hr₁; positivity) hgt.le 2
            linarith
          have h1 : collarBump G.r_c G.hr_c (sd Ω x) * ‖ψ (retract Ω x)‖ * Real.exp (-((sd Ω x) ^ 2) / L ^ 2) ≤
              M₀ * Real.exp (-((G.r₁ / 16) ^ 2) / L ^ 2) :=
            mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) (collarBump G.r_c G.hr_c).le_one).trans hψ_ret)
              hexp (Real.exp_pos _).le hM₀
          dsimp only [g3]
          have h2 : 0 ≤ M₁ * (sd Ω x * Real.exp (-((sd Ω x) ^ 2) / L ^ 2)) := by positivity
          linarith
        · have hcb0 : collarBump G.r_c G.hr_c (sd Ω x) = 0 :=
            (collarBump G.r_c G.hr_c).zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact (not_le.mp hcb).le)
          rw [hcb0, zero_mul, zero_mul]
          dsimp only [g3]; positivity
    have hint3 : ‖∫ x, (S_near.indicator (fun x => ψ x * ((partSign D (retract Ω x) : ℝ) : ℂ) *
            Complex.exp (-((sd Ω x : ℂ) ^ 2) / α)) x -
          ((collarBump G.r_c G.hr_c (sd Ω x) : ℝ) : ℂ) * ψ (retract Ω x) *
            ((partSign D (retract Ω x) : ℝ) : ℂ) * Complex.exp (-((sd Ω x : ℂ) ^ 2) / α)) ∂dx Ω‖ ≤
        (M₁ * C_cg1 + M₀ * vol * C_tail) * L ^ 2 := by
      have hi_sd1 : Integrable (fun x : V (n + 1) => sd Ω x * Real.exp (-((sd Ω x) ^ 2) / L ^ 2)) (dx Ω) :=
        integrable_real_of_continuous hΩ (by have := Collar.sd_cont Ω; fun_prop)
      have hcg1_bd : (∫ x, sd Ω x * Real.exp (-((sd Ω x) ^ 2) / L ^ 2) ∂dx Ω) ≤ C_cg1 * L ^ 2 := by
        simpa [pow_one] using hcg1 L hL_pos
      have ht := htail L hL_pos
      calc ‖∫ x, (S_near.indicator (fun x => ψ x * ((partSign D (retract Ω x) : ℝ) : ℂ) *
                Complex.exp (-((sd Ω x : ℂ) ^ 2) / α)) x -
              ((collarBump G.r_c G.hr_c (sd Ω x) : ℝ) : ℂ) * ψ (retract Ω x) *
                ((partSign D (retract Ω x) : ℝ) : ℂ) * Complex.exp (-((sd Ω x : ℂ) ^ 2) / α)) ∂dx Ω‖
          ≤ ∫ x, ‖S_near.indicator (fun x => ψ x * ((partSign D (retract Ω x) : ℝ) : ℂ) *
                Complex.exp (-((sd Ω x : ℂ) ^ 2) / α)) x -
              ((collarBump G.r_c G.hr_c (sd Ω x) : ℝ) : ℂ) * ψ (retract Ω x) *
                ((partSign D (retract Ω x) : ℝ) : ℂ) * Complex.exp (-((sd Ω x : ℂ) ^ 2) / α)‖ ∂dx Ω :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ x, g3 x ∂dx Ω :=
            integral_mono_ae (hi_near.sub hi_col).norm hg3_int ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono hpt3)
        _ = M₁ * (∫ x, sd Ω x * Real.exp (-((sd Ω x) ^ 2) / L ^ 2) ∂dx Ω) +
              vol * (M₀ * Real.exp (-((G.r₁ / 16) ^ 2) / L ^ 2)) := by
            dsimp only [g3]
            rw [integral_add (hi_sd1.const_mul M₁) (integrable_const _), integral_const_mul, integral_const, smul_eq_mul]
        _ ≤ M₁ * (C_cg1 * L ^ 2) + vol * (M₀ * (C_tail * L ^ 2)) :=
            add_le_add (mul_le_mul_of_nonneg_left hcg1_bd hM₁)
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hM₀) hvol_nn)
        _ = (M₁ * C_cg1 + M₀ * vol * C_tail) * L ^ 2 := by ring
    calc (4 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ) / 2) * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) *
            ‖∫ x, (S_near.indicator (fun x => ψ x * ((partSign D (retract Ω x) : ℝ) : ℂ) *
                Complex.exp (-((sd Ω x : ℂ) ^ 2) / α)) x -
              ((collarBump G.r_c G.hr_c (sd Ω x) : ℝ) : ℂ) * ψ (retract Ω x) *
                ((partSign D (retract Ω x) : ℝ) : ℂ) * Complex.exp (-((sd Ω x : ℂ) ^ 2) / α)) ∂dx Ω‖
        ≤ (4 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ) / 2) * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) *
            ((M₁ * C_cg1 + M₀ * vol * C_tail) * L ^ 2) :=
          mul_le_mul_of_nonneg_left hint3 (by positivity)
      _ = (4 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ) / 2) * (M₁ * C_cg1 + M₀ * vol * C_tail) * 1 * L ^ 2 *
            ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hρ_pow_ge1 (by positivity)) (sq_nonneg L)) (by positivity)
  -- Step 4: ‖I_bdy_col - (1/4) (4π α)^{-n/2} (∫_{∂Ω\D} ψ - ∫_D ψ)‖ ≤ C_bdy * ‖α‖^{-d/2} * L²!
  have hs4 : ‖I_bdy_col - (1 / 4 : ℂ) * (4 * (Real.pi : ℂ) * α) ^ (-(n : ℂ) / 2) *
        ((∫ y in frontier Ω \ D, ψ y ∂area Ω) - ∫ y in D, ψ y ∂area Ω)‖ ≤
      C_bdy * (‖α‖ / α.re) ^ (((n + 1 : ℕ) : ℝ) / 2) * L ^ 2 * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) := by
    have hb := hbdy α hα hL_rc
    refine hb.trans ?_
    calc C_bdy * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) * L ^ 2
        = C_bdy * 1 * L ^ 2 * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hρ_pow_ge1 hCbdy_pos.le) (sq_nonneg L)) (by positivity)
  -- Triangle inequality combining Steps 1–4!
  have htri : (∫ y, ψ y * (∫ x, (heatParamBase G (α / 2) 1 x y) ^ 2 ∂dx Ω) ∂dx Ω) -
      ((4 * (Real.pi : ℂ) * α) ^ (-((n + 1 : ℕ) : ℂ) / 2) * (∫ x, ψ x ∂dx Ω) +
        (1 / 4 : ℂ) * (4 * (Real.pi : ℂ) * α) ^ (-(n : ℂ) / 2) *
          ((∫ y in frontier Ω \ D, ψ y ∂area Ω) - ∫ y in D, ψ y ∂area Ω)) =
      ((∫ y, ψ y * (∫ x, (heatParamBase G (α / 2) 1 x y) ^ 2 ∂dx Ω) ∂dx Ω) - I_frozen) +
      (I_frozen - I_model) +
      ((4 * (Real.pi : ℂ) * α) ^ (-((n + 1 : ℕ) : ℂ) / 2) *
          (∫ x, S_near.indicator (fun x => ψ x * ((partSign D (retract Ω x) : ℝ) : ℂ) *
            Complex.exp (-((sd Ω x : ℂ) ^ 2) / α)) x ∂dx Ω) - I_bdy_col) +
      (I_bdy_col - (1 / 4 : ℂ) * (4 * (Real.pi : ℂ) * α) ^ (-(n : ℂ) / 2) *
        ((∫ y in frontier Ω \ D, ψ y ∂area Ω) - ∫ y in D, ψ y ∂area Ω)) := by
    dsimp only [I_model]; ring
  rw [htri]
  refine ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)).trans ?_
  dsimp only [L] at hs2 hs3 hs4
  have hfac : 0 ≤ (‖α‖ / α.re) ^ (((n + 1 : ℕ) : ℝ) / 2) * gaussLen α ^ 2 * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) := by positivity
  have hsum_le : C_fr * (‖α‖ / α.re) ^ (((n + 1 : ℕ) : ℝ) / 2) * gaussLen α ^ 2 * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) +
      M₀ * ((C_col_d + C_int) * vol + C_col_d * (C_cg0 * Real.sqrt 2)) *
        (‖α‖ / α.re) ^ (((n + 1 : ℕ) : ℝ) / 2) * gaussLen α ^ 2 * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) +
      (4 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ) / 2) * (M₁ * C_cg1 + M₀ * vol * C_tail) *
        (‖α‖ / α.re) ^ (((n + 1 : ℕ) : ℝ) / 2) * gaussLen α ^ 2 * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) +
      C_bdy * (‖α‖ / α.re) ^ (((n + 1 : ℕ) : ℝ) / 2) * gaussLen α ^ 2 * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) ≤
      C_ev * (‖α‖ / α.re) ^ (((n + 1 : ℕ) : ℝ) / 2) * gaussLen α ^ 2 * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) := by
    dsimp only [C_ev]; nlinarith [hfac]
  exact (add_le_add (add_le_add (add_le_add hs1 hs2) hs3) hs4).trans hsum_le

/-! ## Section 4: Flagship Complex Heat Trace Expansion (`exists_complex_heat_trace_expansion`) -/

/-- **General Complex Heat Trace Two-Term Asymptotic Expansion (Arbitrary `α` in right half-plane)**:
for EVERY `Domain Ω`, `Partition Ω D`, `BasisFor Ω D 0 S`, and smooth `ψ : Func (n + 1)`,
there exist `r_max > 0` and `C > 0` such that for ALL `α : ℂ` with `0 < α.re` and `gaussLen α ≤ r_max`:
`‖Tr(ψ e^{-α A}) - (4π α)^{-(n+1)/2} ∫_Ω ψ - (1/4)(4π α)^{-n/2} (∫_{∂Ω\D} ψ - ∫_D ψ)‖`
`  ≤ C * (‖α‖ / α.re)^{n+4} * (gaussLen α)² * ‖α‖^{-(n+1)/2}`! -/
theorem exists_complex_heat_trace_expansion_alpha {Ω D : Set (V (n + 1))} {S : Spectrum (n + 1)}
    (hΩ : Domain Ω) (hD : Partition Ω D) (hS : BasisFor Ω D 0 S)
    {ψ : Func (n + 1)} (hψ : ContDiff ℝ ∞ ψ) :
    ∃ (r_max C : ℝ), 0 < r_max ∧ 0 < C ∧
      ∀ {α : ℂ}, 0 < α.re → gaussLen α ≤ r_max →
        ‖(∑' j, cHeatMul S α j * inner ℂ (modeVec hS j) (mulOp hΩ ψ hψ.continuous (modeVec hS j))) -
          ((4 * (Real.pi : ℂ) * α) ^ (-((n + 1 : ℕ) : ℂ) / 2) * (∫ x, ψ x ∂dx Ω) +
            (1 / 4 : ℂ) * (4 * (Real.pi : ℂ) * α) ^ (-(n : ℂ) / 2) *
              ((∫ y in frontier Ω \ D, ψ y ∂area Ω) - ∫ y in D, ψ y ∂area Ω))‖ ≤
          C * (‖α‖ / α.re) ^ (n + 4) * gaussLen α ^ 2 * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) := by
  obtain ⟨G⟩ := exists_heatGeom hΩ hD
  obtain ⟨M₀, _, _, hM₀, _, _, hψ_bd⟩ := exists_psi_taylor2_bound hΩ hψ
  obtain ⟨C_tr, hCtr_pos, htr⟩ := exists_complex_heat_trace_param_approx hΩ hD hS G
  obtain ⟨C_ev, hCev_pos, hev⟩ := exists_heatParamBase_sq_trace_eval hΩ hD G hψ
  refine ⟨G.r₁ / 8, C_tr * M₀ + C_ev, by have := G.hr₁; positivity, by positivity, fun {α} hα hL => ?_⟩
  have h1 := htr ψ hψ.continuous hM₀ (fun x hx => (hψ_bd x hx).1) hα hL
  have h2 := hev hα hL
  have hρ_ge1 : 1 ≤ ‖α‖ / α.re := by rw [one_le_div hα]; exact Complex.re_le_norm α
  have hρ_le : (‖α‖ / α.re) ^ (((n + 1 : ℕ) : ℝ) / 2) ≤ (‖α‖ / α.re) ^ (n + 4) := by
    rw [← Real.rpow_natCast (‖α‖ / α.re) (n + 4)]
    exact Real.rpow_le_rpow_of_exponent_le hρ_ge1 (by push_cast; linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity])
  have h2' : ‖(∫ y, ψ y * (∫ x, (heatParamBase G (α / 2) 1 x y) ^ 2 ∂dx Ω) ∂dx Ω) -
        ((4 * (Real.pi : ℂ) * α) ^ (-((n + 1 : ℕ) : ℂ) / 2) * (∫ x, ψ x ∂dx Ω) +
          (1 / 4 : ℂ) * (4 * (Real.pi : ℂ) * α) ^ (-(n : ℂ) / 2) *
            ((∫ y in frontier Ω \ D, ψ y ∂area Ω) - ∫ y in D, ψ y ∂area Ω))‖ ≤
      C_ev * (‖α‖ / α.re) ^ (n + 4) * gaussLen α ^ 2 * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) :=
    h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hρ_le hCev_pos.le) (sq_nonneg _)) (by positivity))
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (∑' j, cHeatMul S α j * inner ℂ (modeVec hS j) (mulOp hΩ ψ hψ.continuous (modeVec hS j)))
    (∫ y, ψ y * (∫ x, (heatParamBase G (α / 2) 1 x y) ^ 2 ∂dx Ω) ∂dx Ω)
    ((4 * (Real.pi : ℂ) * α) ^ (-((n + 1 : ℕ) : ℂ) / 2) * (∫ x, ψ x ∂dx Ω) +
      (1 / 4 : ℂ) * (4 * (Real.pi : ℂ) * α) ^ (-(n : ℂ) / 2) *
        ((∫ y in frontier Ω \ D, ψ y ∂area Ω) - ∫ y in D, ψ y ∂area Ω))
  exact htri.trans (by linarith [h1, h2'])

/-- **Flagship Semiclassical Complex Heat Trace Expansion (`α = h² + i t h`, `|t| ≤ h^{1 - ε}`)**:
for EVERY `Domain Ω`, `Partition Ω D`, `BasisFor Ω D 0 S`, smooth `ψ : Func (n + 1)`, and
ANY `ε > 0` with `(n + 6) * ε ≤ 1 / 10`:
there exist `h₀ > 0` and `C > 0` such that for ALL `0 < h ≤ h₀` and ALL `|t| ≤ h ^ (1 - ε)`:
`‖Tr(ψ e^{-(h² + i t h) A}) - (4π(h² + i t h))^{-(n+1)/2} ∫_Ω ψ - (1/4)(4π(h² + i t h))^{-n/2} (∫_{∂Ω\D} ψ - ∫_D ψ)‖`
`  ≤ C * h ^ (19 / 10 - (n + 1))`! -/
theorem exists_complex_heat_trace_expansion {Ω D : Set (V (n + 1))} {S : Spectrum (n + 1)}
    (hΩ : Domain Ω) (hD : Partition Ω D) (hS : BasisFor Ω D 0 S)
    {ψ : Func (n + 1)} (hψ : ContDiff ℝ ∞ ψ)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ((n + 6 : ℕ) : ℝ) * ε ≤ 1 / 10) :
    ∃ (h₀ C : ℝ), 0 < h₀ ∧ 0 < C ∧
      ∀ {h t : ℝ}, 0 < h → h ≤ h₀ → |t| ≤ h ^ (1 - ε) →
        let α : ℂ := ((h ^ 2 : ℝ) : ℂ) + Complex.I * ((t * h : ℝ) : ℂ)
        ‖(∑' j, cHeatMul S α j * inner ℂ (modeVec hS j) (mulOp hΩ ψ hψ.continuous (modeVec hS j))) -
          ((4 * (Real.pi : ℂ) * α) ^ (-((n + 1 : ℕ) : ℂ) / 2) * (∫ x, ψ x ∂dx Ω) +
            (1 / 4 : ℂ) * (4 * (Real.pi : ℂ) * α) ^ (-(n : ℂ) / 2) *
              ((∫ y in frontier Ω \ D, ψ y ∂area Ω) - ∫ y in D, ψ y ∂area Ω))‖ ≤
          C * h ^ ((19 / 10 : ℝ) - ((n + 1 : ℕ) : ℝ)) := by
  obtain ⟨r_max, C_α, hr_pos, hCα_pos, hexp⟩ := exists_complex_heat_trace_expansion_alpha hΩ hD hS hψ
  let h₀ : ℝ := min (1 / 2) ((r_max / 2) ^ 2)
  let C : ℝ := C_α * (2 : ℝ) ^ (n + 6)
  refine ⟨h₀, C, lt_min (by norm_num) (by positivity), by dsimp only [C]; positivity,
    fun {h t} hh hh₀ ht => ?_⟩
  intro α
  have hh1 : h ≤ 1 := hh₀.trans ((min_le_left _ _).trans (by norm_num))
  have hh_r : Real.sqrt h ≤ r_max / 2 := by
    have h1 : h ≤ (r_max / 2) ^ 2 := hh₀.trans (min_le_right _ _)
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
  have hε_half : ε ≤ 1 / 2 := by
    have hge : (6 : ℝ) ≤ ((n + 6 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 6 n
    nlinarith
  have hα_re : α.re = h ^ 2 := by
    dsimp only [α]; rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im]; ring
  have hα_pos : 0 < α.re := by rw [hα_re]; positivity
  have hα_norm_ge : h ^ 2 ≤ ‖α‖ := by rw [← hα_re]; exact Complex.re_le_norm α
  have hα_norm_le : ‖α‖ ≤ 2 * h ^ (2 - ε) := by
    have h1 : ‖α‖ ≤ h ^ 2 + |t| * h := by
      dsimp only [α]
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg h), norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hh]
    have h2 : |t| * h ≤ h ^ (2 - ε) := by
      calc |t| * h ≤ h ^ (1 - ε) * h := mul_le_mul_of_nonneg_right ht hh.le
        _ = h ^ (1 - ε) * h ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = h ^ (2 - ε) := by rw [← Real.rpow_add hh]; congr 1; ring
    have h3 : h ^ 2 ≤ h ^ (2 - ε) := by
      rw [← Real.rpow_natCast h 2]
      exact Real.rpow_le_rpow_of_exponent_ge hh hh1 (by norm_num; linarith)
    linarith
  have hL_le_2 : gaussLen α ≤ 2 * h ^ (1 - ε) := by
    unfold gaussLen
    rw [hα_re, Real.sqrt_sq hh.le, div_le_iff₀ hh]
    refine hα_norm_le.trans_eq ?_
    rw [show 2 * h ^ (1 - ε) * h = 2 * (h ^ (1 - ε) * h ^ (1 : ℝ)) by rw [Real.rpow_one]; ring,
      ← Real.rpow_add hh]; congr 2; ring
  have hL_rmax : gaussLen α ≤ r_max := by
    have h1 : h ^ (1 - ε) ≤ Real.sqrt h := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_ge hh hh1 (by linarith)
    linarith [hL_le_2, h1, hh_r]
  have hρ_le : ‖α‖ / α.re ≤ 2 * h ^ (-ε) := by
    rw [hα_re, div_le_iff₀ (sq_pos_of_pos hh)]
    refine hα_norm_le.trans_eq ?_
    rw [show 2 * h ^ (-ε) * h ^ 2 = 2 * (h ^ (-ε) * h ^ ((2 : ℕ) : ℝ)) by rw [Real.rpow_natCast]; ring,
      ← Real.rpow_add hh]; congr 2; push_cast; ring
  have hα_rpow : ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) ≤ h ^ (-((n + 1 : ℕ) : ℝ)) := by
    have hle := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hh) hα_norm_ge
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg (n + 1))) zero_le_two)
    refine hle.trans_eq ?_
    rw [← Real.rpow_natCast h 2, ← Real.rpow_mul hh.le]; congr 1; push_cast; ring
  refine (hexp hα_pos hL_rmax).trans ?_
  have hρ_pow : (‖α‖ / α.re) ^ (n + 4) ≤ (2 : ℝ) ^ (n + 4) * h ^ (-(((n + 4 : ℕ) : ℝ) * ε)) := by
    refine (pow_le_pow_left₀ (by positivity) hρ_le (n + 4)).trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast (h ^ (-ε)) (n + 4), ← Real.rpow_mul hh.le]
    congr 2; ring
  have hL_pow : gaussLen α ^ 2 ≤ (2 : ℝ) ^ 2 * h ^ (2 - 2 * ε) := by
    refine (pow_le_pow_left₀ (gaussLen_pos hα_pos).le hL_le_2 2).trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast (h ^ (1 - ε)) 2, ← Real.rpow_mul hh.le]
    congr 2; push_cast; ring
  have hprod : (‖α‖ / α.re) ^ (n + 4) * gaussLen α ^ 2 * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) ≤
      (2 : ℝ) ^ (n + 6) * h ^ ((19 / 10 : ℝ) - ((n + 1 : ℕ) : ℝ)) := by
    calc (‖α‖ / α.re) ^ (n + 4) * gaussLen α ^ 2 * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2)
        ≤ ((2 : ℝ) ^ (n + 4) * h ^ (-(((n + 4 : ℕ) : ℝ) * ε))) *
            ((2 : ℝ) ^ 2 * h ^ (2 - 2 * ε)) * h ^ (-((n + 1 : ℕ) : ℝ)) :=
          mul_le_mul (mul_le_mul hρ_pow hL_pow (sq_nonneg _) (by positivity)) hα_rpow (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (n + 6) * (h ^ (-(((n + 4 : ℕ) : ℝ) * ε)) * h ^ (2 - 2 * ε) * h ^ (-((n + 1 : ℕ) : ℝ))) := by
          rw [show n + 6 = (n + 4) + 2 by omega, pow_add]; ring
      _ = (2 : ℝ) ^ (n + 6) * h ^ (2 - ((n + 6 : ℕ) : ℝ) * ε - ((n + 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_add hh, ← Real.rpow_add hh]; congr 2; push_cast; ring
      _ ≤ (2 : ℝ) ^ (n + 6) * h ^ ((19 / 10 : ℝ) - ((n + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hh hh1 (by linarith)) (by positivity)
  calc C_α * (‖α‖ / α.re) ^ (n + 4) * gaussLen α ^ 2 * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2)
      = C_α * ((‖α‖ / α.re) ^ (n + 4) * gaussLen α ^ 2 * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2)) := by ring
    _ ≤ C_α * ((2 : ℝ) ^ (n + 6) * h ^ ((19 / 10 : ℝ) - ((n + 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hprod hCα_pos.le
    _ = C * h ^ ((19 / 10 : ℝ) - ((n + 1 : ℕ) : ℝ)) := by dsimp only [C]; ring

end Weyl.Dyn
