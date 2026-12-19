module

public import TwoTermWeylLawLean.Upgrade58.ProjectionDifference

public import TwoTermWeylLawLean.Upgrade58.RobinBands

@[expose] public section

noncomputable section

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm

open Set Filter MeasureTheory Asymptotics Metric BigOperators
open scoped Topology ComplexConjugate

/-! ## Part 3: Heat-Trace / Jensen Low-Mode Boundary Mass Bound (Eq. (13.5)) -/

section RoughMassBound

/-- **Section 13.4 Heat-Trace Jensen Domination (lines 2232–2239)**:
If `A_- ≤ A_1 ≤ A_+` with form difference `q_{A_1}(f_j) - q_{A_-}(f_j) ≥ w_j ≥ 0` and
`Z_{A_-}(t) - Z_{A_+}(t) ≤ C_heat * t ^ (1 - d/2)`, then for all `t > 0`:
`t * ∑_j e^{-t ν_j} w_j ≤ C_heat * t ^ (1 - d/2)`. -/
theorem heat_jensen_rough_mass_from_sandwich {N : ℕ} {d : ℕ}
    {ν w : Fin N → ℝ} (_hw : ∀ j, 0 ≤ w j)
    {Z_minus Z_plus : ℝ → ℝ} {C_heat : ℝ}
    (hjensen : ∀ t > 0, ∑ j : Fin N, Real.exp (-t * (ν j - w j)) ≤ Z_minus t)
    (hZ_upper : ∀ t > 0, Z_plus t ≤ ∑ j : Fin N, Real.exp (-t * ν j))
    (hdiff : ∀ t > 0, Z_minus t - Z_plus t ≤ C_heat * t ^ (1 - (d : ℝ) / 2)) :
    ∀ t > 0, t * ∑ j : Fin N, Real.exp (-t * ν j) * w j ≤ C_heat * t ^ (1 - (d : ℝ) / 2) := by
  intro t ht
  have hterm : ∀ j : Fin N,
      Real.exp (-t * ν j) + t * (Real.exp (-t * ν j) * w j) ≤ Real.exp (-t * (ν j - w j)) := by
    intro j
    have h1 : 1 + t * w j ≤ Real.exp (t * w j) := by linarith [Real.add_one_le_exp (t * w j)]
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-t * ν j)).le
    have hexp : Real.exp (-t * ν j) * Real.exp (t * w j) = Real.exp (-t * (ν j - w j)) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith [hmul, hexp]
  have hsum : (∑ j : Fin N, Real.exp (-t * ν j)) +
      t * (∑ j : Fin N, Real.exp (-t * ν j) * w j) ≤
      ∑ j : Fin N, Real.exp (-t * (ν j - w j)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hterm j
  have h1 := hjensen t ht
  have h2 := hZ_upper t ht
  have h3 := hdiff t ht
  linarith

/-- **Section 13.4 Eq. (13.5) (`\label{eq:roughmass}`, lines 2229–2240)**:
Evaluating the heat-trace domination at `t = R⁻²` yields the exact low-mode boundary mass bound:
`∑_{ν_j ≤ R²} w_j ≤ e * C_heat * R^d` (including negative eigenvalues `ν_j < 0`)! -/
theorem rough_boundary_mass_bound {N d : ℕ} {R C_heat : ℝ} (hR : 0 < R)
    {ν w : Fin N → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hheat : ∀ t > 0, t * ∑ j : Fin N, Real.exp (-t * ν j) * w j ≤
      C_heat * t ^ (1 - (d : ℝ) / 2)) :
    ∑ j ∈ Finset.univ.filter (fun j => ν j ≤ R ^ 2), w j ≤
      Real.exp 1 * C_heat * R ^ d := by
  have ht : (0 : ℝ) < R ^ (-2 : ℤ) := by positivity
  have hR2_pos : 0 < R ^ 2 := sq_pos_of_pos hR
  have ht_eq : R ^ (-2 : ℤ) = (R ^ 2)⁻¹ := zpow_neg R 2
  have hlow : ∑ j ∈ Finset.univ.filter (fun j => ν j ≤ R ^ 2), Real.exp (-1) * w j ≤
      ∑ j : Fin N, Real.exp (-(R ^ (-2 : ℤ)) * ν j) * w j := by
    calc ∑ j ∈ Finset.univ.filter (fun j => ν j ≤ R ^ 2), Real.exp (-1) * w j
        ≤ ∑ j ∈ Finset.univ.filter (fun j => ν j ≤ R ^ 2),
            Real.exp (-(R ^ (-2 : ℤ)) * ν j) * w j := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hν : ν j ≤ R ^ 2 := (Finset.mem_filter.mp hj).2
          have hexp_le : -1 ≤ -(R ^ (-2 : ℤ)) * ν j := by
            rw [ht_eq, neg_mul, neg_le_neg_iff]
            calc (R ^ 2)⁻¹ * ν j ≤ (R ^ 2)⁻¹ * R ^ 2 :=
                  mul_le_mul_of_nonneg_left hν (inv_nonneg.mpr hR2_pos.le)
              _ = 1 := inv_mul_cancel₀ hR2_pos.ne'
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp_le) (hw j)
      _ ≤ ∑ j : Fin N, Real.exp (-(R ^ (-2 : ℤ)) * ν j) * w j := by
          refine Finset.sum_le_univ_sum_of_nonneg fun j =>
            mul_nonneg (Real.exp_pos _).le (hw j)
  rw [← Finset.mul_sum] at hlow
  have hbound := hheat (R ^ (-2 : ℤ)) ht
  have hrpow : (R ^ (-2 : ℤ)) ^ (1 - (d : ℝ) / 2) = R ^ ((d : ℝ) - 2) := by
    rw [show (R ^ (-2 : ℤ)) = R ^ (-2 : ℝ) by norm_cast, ← Real.rpow_mul hR.le]
    congr 1; ring
  rw [hrpow] at hbound
  have hmul : R ^ (-2 : ℤ) * (Real.exp (-1) * ∑ j ∈ Finset.univ.filter (fun j => ν j ≤ R ^ 2), w j) ≤
      C_heat * R ^ ((d : ℝ) - 2) :=
    (mul_le_mul_of_nonneg_left hlow ht.le).trans hbound
  -- Multiply both sides by `Real.exp 1 * R^2 > 0`!
  have hscale := mul_le_mul_of_nonneg_left hmul (mul_pos (Real.exp_pos 1) hR2_pos).le
  have hLHS : Real.exp 1 * R ^ 2 * (R ^ (-2 : ℤ) *
      (Real.exp (-1) * ∑ j ∈ Finset.univ.filter (fun j => ν j ≤ R ^ 2), w j)) =
      ∑ j ∈ Finset.univ.filter (fun j => ν j ≤ R ^ 2), w j := by
    rw [ht_eq]
    have he : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    calc Real.exp 1 * R ^ 2 * ((R ^ 2)⁻¹ * (Real.exp (-1) *
            ∑ j ∈ Finset.univ.filter (fun j => ν j ≤ R ^ 2), w j))
        = (Real.exp 1 * Real.exp (-1)) * (R ^ 2 * (R ^ 2)⁻¹) *
            ∑ j ∈ Finset.univ.filter (fun j => ν j ≤ R ^ 2), w j := by ring
      _ = ∑ j ∈ Finset.univ.filter (fun j => ν j ≤ R ^ 2), w j := by
            rw [he, mul_inv_cancel₀ hR2_pos.ne', one_mul, one_mul]
  have hRHS : Real.exp 1 * R ^ 2 * (C_heat * R ^ ((d : ℝ) - 2)) =
      Real.exp 1 * C_heat * R ^ d := by
    have hRpow : R ^ 2 * R ^ ((d : ℝ) - 2) = R ^ d := by
      rw [← Real.rpow_natCast R 2, ← Real.rpow_add hR]
      simp only [Nat.cast_ofNat, add_sub_cancel, Real.rpow_natCast]
    calc Real.exp 1 * R ^ 2 * (C_heat * R ^ ((d : ℝ) - 2))
        = Real.exp 1 * C_heat * (R ^ 2 * R ^ ((d : ℝ) - 2)) := by ring
      _ = Real.exp 1 * C_heat * R ^ d := by rw [hRpow]
  rwa [hLHS, hRHS] at hscale

end RoughMassBound

/-! ## Part 4: Band Laplace Resolution, Near/Far Dyadic Bounds & Eq. (13.4) Assembly -/

section BandResolventAndAssembly

/-- **Section 13.4 Near-Band Dyadic Sum (line 2275)**:
For ANY `u ∈ (0, 1]` and any `K : ℕ`,
`∑_{j < K} √(1 + 2^j u) / (2^j u) ≤ 7 / u` (uniformly in `K`!) -/
theorem near_band_dyadic_sum_bound {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) (K : ℕ) :
    ∑ j ∈ Finset.range K, Real.sqrt (1 + (2 : ℝ) ^ j * u) / ((2 : ℝ) ^ j * u) ≤ 7 / u := by
  -- Use `√(1 + x) ≤ 1 + √x` for `x ≥ 0`:
  -- `√(1 + 2^j u) / (2^j u) ≤ 1 / (2^j u) + 1 / √(2^j u)`!
  have hterm : ∀ j : ℕ,
      Real.sqrt (1 + (2 : ℝ) ^ j * u) / ((2 : ℝ) ^ j * u) ≤
        ((1 / 2 : ℝ) ^ j) * (1 / u) + ((1 / Real.sqrt 2) ^ j) * (1 / Real.sqrt u) := by
    intro j
    have hx_pos : 0 < (2 : ℝ) ^ j * u := by positivity
    have hsqrt_add : Real.sqrt (1 + (2 : ℝ) ^ j * u) ≤ 1 + Real.sqrt ((2 : ℝ) ^ j * u) := by
      have hsq : (Real.sqrt (1 + (2 : ℝ) ^ j * u)) ^ 2 ≤ (1 + Real.sqrt ((2 : ℝ) ^ j * u)) ^ 2 := by
        rw [Real.sq_sqrt (by linarith), add_sq, one_pow, Real.sq_sqrt hx_pos.le]
        nlinarith [Real.sqrt_nonneg ((2 : ℝ) ^ j * u)]
      nlinarith [Real.sqrt_nonneg (1 + (2 : ℝ) ^ j * u), Real.sqrt_nonneg ((2 : ℝ) ^ j * u)]
    have hdiv : Real.sqrt (1 + (2 : ℝ) ^ j * u) / ((2 : ℝ) ^ j * u) ≤
        1 / ((2 : ℝ) ^ j * u) + Real.sqrt ((2 : ℝ) ^ j * u) / ((2 : ℝ) ^ j * u) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right hsqrt_add hx_pos.le
    have h1 : 1 / ((2 : ℝ) ^ j * u) = (1 / 2 : ℝ) ^ j * (1 / u) := by
      rw [one_div_pow]; field_simp [hx_pos.ne']
    have h2 : Real.sqrt ((2 : ℝ) ^ j * u) / ((2 : ℝ) ^ j * u) =
        (1 / Real.sqrt 2) ^ j * (1 / Real.sqrt u) := by
      have hsq2 : (Real.sqrt ((2 : ℝ) ^ j * u)) ^ 2 = (2 : ℝ) ^ j * u := Real.sq_sqrt hx_pos.le
      have hfac : Real.sqrt ((2 : ℝ) ^ j * u) = (Real.sqrt 2) ^ j * Real.sqrt u := by
        rw [Real.sqrt_mul (by positivity), ← Real.sqrt_sq (show 0 ≤ (Real.sqrt 2) ^ j by positivity), ← pow_mul, mul_comm j, pow_mul, Real.sq_sqrt (by norm_num)]
      rw [show Real.sqrt ((2 : ℝ) ^ j * u) / ((2 : ℝ) ^ j * u) =
          1 / Real.sqrt ((2 : ℝ) ^ j * u) from
          (div_eq_div_iff hx_pos.ne' (Real.sqrt_pos.mpr hx_pos).ne').mpr (by rw [one_mul, ← sq, hsq2]),
        hfac, one_div_pow]
      field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne',
        (Real.sqrt_pos.mpr hu).ne']
    linarith [hdiv, h1, h2]
  have hsum1 : ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j ≤ 2 := by
    rw [geom_sum_eq (by norm_num)]
    rw [div_le_iff_of_neg (by norm_num)]
    linarith [show 0 ≤ (1 / 2 : ℝ) ^ K by positivity]
  have hsum2 : ∑ j ∈ Finset.range K, (1 / Real.sqrt 2) ^ j ≤ 4 := by
    have hr_lt : 1 / Real.sqrt 2 < 1 := by
      rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
      have : (1 : ℝ) < 2 := by norm_num
      simpa using Real.sqrt_lt_sqrt zero_le_one this
    have hr_ne : 1 / Real.sqrt 2 ≠ 1 := hr_lt.ne
    rw [geom_sum_eq hr_ne]
    have hnn : 0 ≤ (1 / Real.sqrt 2) ^ K := by positivity
    have hden : 1 / 4 ≤ 1 - 1 / Real.sqrt 2 := by
      have hsq2 : (1.4 : ℝ) < Real.sqrt 2 := by
        have : (1.4 : ℝ) ^ 2 < 2 := by norm_num
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.4)]
        exact Real.sqrt_lt_sqrt (by norm_num) this
      have hinv : 1 / Real.sqrt 2 < 1 / 1.4 :=
        one_div_lt_one_div_of_lt (by norm_num) hsq2
      linarith
    have hrew : ((1 / Real.sqrt 2) ^ K - 1) / (1 / Real.sqrt 2 - 1) =
        (1 - (1 / Real.sqrt 2) ^ K) / (1 - 1 / Real.sqrt 2) := by
      rw [← neg_div_neg_eq, neg_sub, neg_sub]
    rw [hrew, div_le_iff₀ (by linarith)]
    linarith
  have hsqrt_inv : 1 / Real.sqrt u ≤ 1 / u := by
    have hle : u ≤ Real.sqrt u := by
      have hsq : u ^ 2 ≤ u := by nlinarith
      exact Real.le_sqrt_of_sq_le hsq
    exact one_div_le_one_div_of_le hu hle
  calc ∑ j ∈ Finset.range K, Real.sqrt (1 + (2 : ℝ) ^ j * u) / ((2 : ℝ) ^ j * u)
      ≤ ∑ j ∈ Finset.range K,
          ((1 / 2 : ℝ) ^ j * (1 / u) + (1 / Real.sqrt 2) ^ j * (1 / Real.sqrt u)) :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = (∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j) * (1 / u) +
          (∑ j ∈ Finset.range K, (1 / Real.sqrt 2) ^ j) * (1 / Real.sqrt u) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    _ ≤ 2 * (1 / u) + 4 * (1 / u) := add_le_add
        (mul_le_mul_of_nonneg_right hsum1 (by positivity))
        ((mul_le_mul_of_nonneg_right hsum2 (by positivity)).trans
          (mul_le_mul_of_nonneg_left hsqrt_inv (by norm_num)))
    _ ≤ 7 / u := by field_simp; norm_num

/-- **Section 13.4 Far-Band Dyadic Sum (line 2282)**:
For ANY `v₀ ≥ R > 0` and any `K : ℕ`,
`∑_{j < K} (2^j v₀)^(-3/2) ≤ 2 * R^(-3/2)` (uniformly in `K` and dimension `d`!). -/
theorem far_band_dyadic_sum_bound {R v₀ : ℝ} (hR : 0 < R) (hv₀ : R ≤ v₀) (K : ℕ) :
    ∑ j ∈ Finset.range K, ((2 : ℝ) ^ j * v₀) ^ (-(3 : ℝ) / 2) ≤ 2 * R ^ (-(3 : ℝ) / 2) := by
  have hv₀_pos : 0 < v₀ := lt_of_lt_of_le hR hv₀
  have hterm : ∀ j : ℕ,
      ((2 : ℝ) ^ j * v₀) ^ (-(3 : ℝ) / 2) ≤ (1 / 2 : ℝ) ^ j * R ^ (-(3 : ℝ) / 2) := by
    intro j
    rw [Real.mul_rpow (by positivity) hv₀_pos.le]
    have h2 : ((2 : ℝ) ^ j) ^ (-(3 : ℝ) / 2) ≤ (1 / 2 : ℝ) ^ j := by
      rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num)]
      have h12 : (1 / 2 : ℝ) ^ j = (2 : ℝ) ^ (-(j : ℝ)) := by
        rw [one_div, inv_pow, ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_neg (by norm_num)]
      rw [h12]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) j])
    have hv_le : v₀ ^ (-(3 : ℝ) / 2) ≤ R ^ (-(3 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos hR hv₀ (by norm_num)
    exact mul_le_mul h2 hv_le (Real.rpow_nonneg hv₀_pos.le _) (by positivity)
  have hsum : ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j ≤ 2 := by
    rw [geom_sum_eq (by norm_num)]
    rw [div_le_iff_of_neg (by norm_num)]
    linarith [show 0 ≤ (1 / 2 : ℝ) ^ K by positivity]
  calc ∑ j ∈ Finset.range K, ((2 : ℝ) ^ j * v₀) ^ (-(3 : ℝ) / 2)
      ≤ ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j * R ^ (-(3 : ℝ) / 2) :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = (∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j) * R ^ (-(3 : ℝ) / 2) := by rw [← Finset.sum_mul]
    _ ≤ 2 * R ^ (-(3 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg hR.le _)

/-- Elementary bound `(log R)² ≤ 16 * R^(1/2)` for all `R ≥ 1` (used to absorb `R^{d-3/2} log R`
into `R^{d-1} / log R` at line 2283!). -/
lemma log_sq_le_sixteen_sqrt {R : ℝ} (hR : 1 ≤ R) :
    (Real.log R) ^ 2 ≤ 16 * Real.sqrt R := by
  have hRpos : 0 < R := by linarith
  have h4 : Real.log (R ^ (1 / 4 : ℝ)) ≤ R ^ (1 / 4 : ℝ) :=
    (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hRpos _)).trans (by linarith)
  rw [Real.log_rpow hRpos] at h4
  have hlog : Real.log R ≤ 4 * R ^ (1 / 4 : ℝ) := by linarith
  have hlog_nn : 0 ≤ Real.log R := Real.log_nonneg hR
  have hsq : (Real.log R) ^ 2 ≤ (4 * R ^ (1 / 4 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hlog_nn hlog 2
  have hrpow : (R ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt R := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hRpos.le, Real.sqrt_eq_rpow]
    congr 1; norm_num
  rw [mul_pow, hrpow] at hsq
  linarith

/-- **Section 13.4 Main Theorem — Eq. (13.4) (`\label{eq:nuclear}`, lines 2217–2283)**:
Assembling the rank difference `O(R^{d-1} E(R))`, central window `(R, R + 1/log R]` rank
`O(R^{d-1} E(R))`, near-band dyadic Hilbert–Schmidt sum `O(R^{d-3/2} log R)`, and far-band
multiplicative-trace dyadic sum `O(R^{d-3/2})` (with `E(R) ≥ 1 / log R`) proves the full
trace-norm projector comparison:
`‖P₁ - P₀‖_{S_1} ≤ C_tot * R^{d-1} * E(R)`! -/
theorem nonlocal_robin_projector_traceNorm_bound {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {d : ℕ} (hd : 2 ≤ d) {R E : ℝ} (hR : Real.exp 1 ≤ R)
    (hE_low : 1 / Real.log R ≤ E)
    {P₀ P₁ F_mid : H →ₗ[ℂ] H}
    (hP₀ : IsOrthProj P₀) (hP₁ : IsOrthProj P₁)
    {K_near K_far : ℕ} (F_near : Fin K_near → H →ₗ[ℂ] H) (F_far : Fin K_far → H →ₗ[ℂ] H)
    (hdecomp : (LinearMap.id - P₀) ∘ₗ P₁ =
      F_mid ∘ₗ P₁ + (∑ j : Fin K_near, F_near j ∘ₗ P₁) + (∑ j : Fin K_far, F_far j ∘ₗ P₁))
    {C_rk C_mid C_near C_far : ℝ}
    (hC_near : 0 ≤ C_near) (hC_far : 0 ≤ C_far)
    (hrank_diff : |(Module.finrank ℂ (LinearMap.range P₁) : ℝ) -
        (Module.finrank ℂ (LinearMap.range P₀) : ℝ)| ≤ C_rk * R ^ (d - 1) * E)
    (hmid : traceNorm (F_mid ∘ₗ P₁) ≤ C_mid * R ^ (d - 1) * E)
    (hnear_band : ∀ j : Fin K_near,
      traceNorm (F_near j ∘ₗ P₁) ≤
        C_near * Real.sqrt (1 + (2 : ℝ) ^ (j : ℕ) * (1 / Real.log R)) *
          R ^ ((d : ℝ) - 3 / 2) / ((2 : ℝ) ^ (j : ℕ) * (1 / Real.log R)))
    (hfar_band : ∀ j : Fin K_far,
      traceNorm (F_far j ∘ₗ P₁) ≤
        C_far * R ^ (d : ℝ) * ((2 : ℝ) ^ (j : ℕ) * R) ^ (-(3 : ℝ) / 2)) :
    traceNorm (P₁ - P₀) ≤
      (C_rk + 2 * C_mid + 224 * C_near + 4 * C_far) * R ^ (d - 1) * E := by
  have hR_ge1 : 1 ≤ R := (Real.one_le_exp zero_le_one).trans hR
  have hR_pos : 0 < R := by linarith
  have hlog_ge1 : 1 ≤ Real.log R := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hR
  have hlog_pos : 0 < Real.log R := by linarith
  set u : ℝ := 1 / Real.log R
  have hu_pos : 0 < u := one_div_pos.mpr hlog_pos
  have hu_le1 : u ≤ 1 := by rw [div_le_one hlog_pos]; exact hlog_ge1
  -- Step 1: Bound the near-band sum!
  have hnear_sum : traceNorm (∑ j : Fin K_near, F_near j ∘ₗ P₁) ≤
      112 * C_near * R ^ (d - 1) * E := by
    have h1 := traceNorm_finset_sum_le Finset.univ (fun j : Fin K_near => F_near j ∘ₗ P₁)
    have h2 : ∑ j : Fin K_near, traceNorm (F_near j ∘ₗ P₁) ≤
        C_near * R ^ ((d : ℝ) - 3 / 2) *
          ∑ j ∈ Finset.range K_near, Real.sqrt (1 + (2 : ℝ) ^ j * u) / ((2 : ℝ) ^ j * u) := by
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_le_sum fun j _ => ?_
      have hj := hnear_band j
      calc traceNorm (F_near j ∘ₗ P₁)
          ≤ C_near * Real.sqrt (1 + (2 : ℝ) ^ (j : ℕ) * u) *
              R ^ ((d : ℝ) - 3 / 2) / ((2 : ℝ) ^ (j : ℕ) * u) := hj
        _ = C_near * R ^ ((d : ℝ) - 3 / 2) *
              (Real.sqrt (1 + (2 : ℝ) ^ (j : ℕ) * u) / ((2 : ℝ) ^ (j : ℕ) * u)) := by ring
    have h3 := near_band_dyadic_sum_bound hu_pos hu_le1 K_near
    have hRpow : R ^ ((d : ℝ) - 3 / 2) * (Real.log R) ^ 2 ≤ 16 * R ^ (d - 1) := by
      have hlsq := log_sq_le_sixteen_sqrt hR_ge1
      have hsplit : R ^ ((d : ℝ) - 3 / 2) * Real.sqrt R = R ^ (d - 1) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hR_pos,
          show ((d : ℝ) - 3 / 2) + 1 / 2 = ((d - 1 : ℕ) : ℝ) by
            rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring,
          Real.rpow_natCast]
      calc R ^ ((d : ℝ) - 3 / 2) * (Real.log R) ^ 2
          ≤ R ^ ((d : ℝ) - 3 / 2) * (16 * Real.sqrt R) :=
            mul_le_mul_of_nonneg_left hlsq (Real.rpow_nonneg hR_pos.le _)
        _ = 16 * (R ^ ((d : ℝ) - 3 / 2) * Real.sqrt R) := by ring
        _ = 16 * R ^ (d - 1) := by rw [hsplit]
    have hRpow_E : R ^ ((d : ℝ) - 3 / 2) * (7 / u) ≤ 112 * R ^ (d - 1) * E := by
      have hdiv : 7 / u = 7 * Real.log R := by dsimp only [u]; field_simp [hlog_pos.ne']
      rw [hdiv]
      calc R ^ ((d : ℝ) - 3 / 2) * (7 * Real.log R)
          = 7 * (R ^ ((d : ℝ) - 3 / 2) * (Real.log R) ^ 2) * (1 / Real.log R) := by
              field_simp [hlog_pos.ne']
        _ ≤ 7 * (16 * R ^ (d - 1)) * E :=
              mul_le_mul (mul_le_mul_of_nonneg_left hRpow (by norm_num)) hE_low
                (by positivity) (by positivity)
        _ = 112 * R ^ (d - 1) * E := by ring
    calc traceNorm (∑ j : Fin K_near, F_near j ∘ₗ P₁)
        ≤ C_near * R ^ ((d : ℝ) - 3 / 2) * (7 / u) :=
          h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (mul_nonneg hC_near
            (Real.rpow_nonneg hR_pos.le _))))
      _ = C_near * (R ^ ((d : ℝ) - 3 / 2) * (7 / u)) := by ring
      _ ≤ C_near * (112 * R ^ (d - 1) * E) := mul_le_mul_of_nonneg_left hRpow_E hC_near
      _ = 112 * C_near * R ^ (d - 1) * E := by ring
  -- Step 2: Bound the far-band sum!
  have hfar_sum : traceNorm (∑ j : Fin K_far, F_far j ∘ₗ P₁) ≤
      2 * C_far * R ^ (d - 1) * E := by
    have h1 := traceNorm_finset_sum_le Finset.univ (fun j : Fin K_far => F_far j ∘ₗ P₁)
    have h2 : ∑ j : Fin K_far, traceNorm (F_far j ∘ₗ P₁) ≤
        C_far * R ^ (d : ℝ) *
          ∑ j ∈ Finset.range K_far, ((2 : ℝ) ^ j * R) ^ (-(3 : ℝ) / 2) := by
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_le_sum fun j _ => hfar_band j
    have h3 := far_band_dyadic_sum_bound hR_pos le_rfl K_far
    have hRpow : R ^ (d : ℝ) * R ^ (-(3 : ℝ) / 2) ≤ R ^ (d - 1) * E := by
      have hlog_le_sqrt : Real.log R ≤ Real.sqrt R := by
        have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hR_pos)
        have hsqrt_log : Real.log (Real.sqrt R) = (1 / 2) * Real.log R := by
          rw [Real.sqrt_eq_rpow, Real.log_rpow hR_pos]
        have h4 : Real.log R ≤ 2 * (Real.sqrt R - 1) := by linarith
        have he : Real.log (Real.sqrt R / Real.exp 1) ≤ Real.sqrt R / Real.exp 1 - 1 :=
          Real.log_le_sub_one_of_pos (div_pos (Real.sqrt_pos.mpr hR_pos) (Real.exp_pos 1))
        rw [Real.log_div (Real.sqrt_pos.mpr hR_pos).ne' (Real.exp_pos 1).ne', Real.log_exp,
          hsqrt_log] at he
        have he_ge2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hdiv_le : Real.sqrt R / Real.exp 1 ≤ Real.sqrt R / 2 :=
          div_le_div_of_nonneg_left (Real.sqrt_nonneg R) (by norm_num) he_ge2
        linarith
      have hsplit : R ^ (d : ℝ) * R ^ (-(3 : ℝ) / 2) = R ^ (d - 1) * (1 / Real.sqrt R) := by
        rw [← Real.rpow_add hR_pos, Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hR_pos.le,
          ← Real.rpow_natCast R (d - 1), ← Real.rpow_add hR_pos]
        congr 1
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring
      rw [hsplit]
      have hinv : 1 / Real.sqrt R ≤ 1 / Real.log R :=
        one_div_le_one_div_of_le hlog_pos hlog_le_sqrt
      exact mul_le_mul_of_nonneg_left (hinv.trans hE_low) (pow_nonneg hR_pos.le _)
    calc traceNorm (∑ j : Fin K_far, F_far j ∘ₗ P₁)
        ≤ C_far * R ^ (d : ℝ) * (2 * R ^ (-(3 : ℝ) / 2)) :=
          h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (mul_nonneg hC_far
            (Real.rpow_nonneg hR_pos.le _))))
      _ = 2 * C_far * (R ^ (d : ℝ) * R ^ (-(3 : ℝ) / 2)) := by ring
      _ ≤ 2 * C_far * (R ^ (d - 1) * E) := mul_le_mul_of_nonneg_left hRpow (by linarith)
      _ = 2 * C_far * R ^ (d - 1) * E := by ring
  -- Step 3: Combine via `proj_diff_traceNorm_le` and triangle inequality!
  have hcross : traceNorm ((LinearMap.id - P₀) ∘ₗ P₁) ≤
      (C_mid + 112 * C_near + 2 * C_far) * R ^ (d - 1) * E := by
    rw [hdecomp]
    have h1 := traceNorm_add_le (F_mid ∘ₗ P₁ + ∑ j : Fin K_near, F_near j ∘ₗ P₁)
      (∑ j : Fin K_far, F_far j ∘ₗ P₁)
    have h2 := traceNorm_add_le (F_mid ∘ₗ P₁) (∑ j : Fin K_near, F_near j ∘ₗ P₁)
    linarith
  have hproj := proj_diff_traceNorm_le hP₀ hP₁
  linarith

/-- **Section 13.4 Smooth-Weight Transfer (lines 2222–2223)**:
Pairing `P₁ - P₀` with ANY bounded operator `Ψ` (`‖Ψ‖_op ≤ M_ψ`, e.g. multiplication by `ψ ∈ C^∞`)
transfers Eq. (13.4) directly to the weighted trace difference! -/
theorem nonlocal_robin_weighted_trace_transfer {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {P₀ P₁ Ψ : H →ₗ[ℂ] H} {M_ψ C R E : ℝ} {d : ℕ}
    (hM : 0 ≤ M_ψ) (hΨ : ∀ x : H, ‖Ψ x‖ ≤ M_ψ * ‖x‖)
    (hproj : traceNorm (P₁ - P₀) ≤ C * R ^ (d - 1) * E) :
    ‖LinearMap.trace ℂ H (Ψ ∘ₗ P₁) - LinearMap.trace ℂ H (Ψ ∘ₗ P₀)‖ ≤
      M_ψ * C * R ^ (d - 1) * E := by
  have hsub : LinearMap.trace ℂ H (Ψ ∘ₗ P₁) - LinearMap.trace ℂ H (Ψ ∘ₗ P₀) =
      LinearMap.trace ℂ H (Ψ ∘ₗ (P₁ - P₀)) := by
    rw [LinearMap.comp_sub, map_sub]
  rw [hsub]
  calc ‖LinearMap.trace ℂ H (Ψ ∘ₗ (P₁ - P₀))‖
      ≤ M_ψ * traceNorm (P₁ - P₀) := norm_trace_comp_le_op_mul_traceNorm Ψ (P₁ - P₀) hM hΨ
    _ ≤ M_ψ * (C * R ^ (d - 1) * E) := mul_le_mul_of_nonneg_left hproj hM
    _ = M_ψ * C * R ^ (d - 1) * E := by ring

end BandResolventAndAssembly

end Weyl.Upgrade58.NonlocalRobinTraceNorm
