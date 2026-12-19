module

public import TwoTermWeylLawLean.SpecGate
public import TwoTermWeylLawLean.Coefficients

@[expose] public section

/-!
# Higher-Order Boundary Shifts, Hodge Splitting & Model Spectra (§§5, 6, 9)

Self-contained spectral-analytic, algebraic, and special-function engines formalizing Sections 5,
6, and 9 of the two-term Weyl law paper, directly against `Weyl.SpecGate` (`Weyl.clampCoeff`,
`Weyl.freeCoeff`, `Weyl.a`, `Weyl.b`, `Weyl.omega`, `Weyl.diffChoose`, `Weyl.Law`):

1. **§5.2 Clamped Polyharmonic Coefficient & Half-Line Scattering**:
   - `volume_unit_ball_eq_omega`: `volume.real (ball (0 : V n) 1) = omega n` for every `n : ℕ`;
   - `clampCoeff_one_eq_neg_b`: `clampCoeff 1 d = -b d` for every `d : ℕ` (exact match at `m = 1`);
   - `lagrange_weight_vanishing`: for any `m + 1` distinct complex nodes `z_0, ..., z_m` and
     `0 ≤ r < m`, `∑ i, z_i^r / ∏_{j ≠ i} (z_i - z_j) = 0` (exact nullspace of the clamped jet
     matrix, lines 800–802);
   - `clamped_scattering_ratio` & `clamped_scattering_norm_one`: exact outgoing/incoming ratio
     `p'(-k)/p'(k) = -∏ (1 - i k / ρ_j) / (1 + i k / ρ_j)` and unitarity `‖R‖ = 1` under
     conjugation symmetry (lines 805–809).

2. **§5.3 Free Plate Surface-Wave Factor (`freePlate_f_properties`, lines 862 & 879)**:
   For `f(α) = 4 α - 1 - 3 α² + 2 (1 - α) √(2 α² - 2 α + 1)`:
   `f 0 = 1`, `2 α² - 2 α + 1 > 0` for all `α : ℝ`, and `f α > 0` for all `-3 < α < 1`
   (covering the entire elasticity/plate range `-1 / (d - 1) < α < 1` of `SpecGate.Weyl.HigherB`!).

3. **§6.1 Heat-to-Weyl Matching, Hodge Duality & Positive-Mode Splitting**:
   - `a_mul_gamma_eq` & `b_mul_gamma_eq`: exact Gamma identities
     `a j * Γ(1 + j / 2) = (4 π)^(-j / 2)` and `b d * Γ(1 + (d - 1) / 2) = (1/4)(4 π)^(-(d-1)/2)`
     connecting Vassilevich's mixed heat trace to `SpecGate.Weyl.a`, `Weyl.b` (line 984);
   - `hodge_duality_coeff`: `choose d p = choose d (d - p)` and
     `diffChoose (d - 1) p = -diffChoose (d - 1) (d - p)` (exact duality `H_p^+ = H_{d - p}^-`);
   - `hodge_positive_mode_splitting`: orthogonal exact/coexact decomposition
     `u = s⁻¹ d(δ u) + s⁻¹ δ(d u)` and exact norm-preserving isometry `s^(-1/2) d` between
     co-closed `s`-eigenforms and exact `s`-eigenforms (Eq. 6.2, lines 948–961).

4. **§9 Model Spectra — Round Hemisphere Counterexample (`hemisphere_jump_tendsto`,
   `hemisphere_littleO_failure`, lines 1335–1351)**:
   Exact cluster jump `choose (k + d - 1) d - choose (k + d - 2) d = choose (k + d - 2) (d - 1)`
   at `x_k = √(k (k + d - 1))`, asymptotic ratio `→ 1 / (d - 1)! > 0`, proving that NO counting
   function with the round-hemisphere cluster jump can satisfy a little-oh two-term Weyl law!
-/

noncomputable section

namespace Weyl.AuxBridge.HigherOrderAndHodge

open Set Filter MeasureTheory Asymptotics Metric BigOperators Polynomial
open scoped Topology ComplexConjugate

/-! ## Part 1: Section 5.2–5.3 — Clamped Polyharmonic & Free Plate Formulas -/

section ClampedAndPlate

/-- Exact Lebesgue volume of the unit Euclidean ball in `V n` equals `Weyl.omega n`. -/
theorem volume_unit_ball_eq_omega (n : ℕ) :
    volume.real (ball (0 : V n) 1) = omega n := by
  cases n with
  | zero =>
    have hball : ball (0 : V 0) 1 = Set.univ := by
      ext x
      simp [Subsingleton.elim x 0]
    rw [hball, Measure.real]
    have hvol : volume (Set.univ : Set (V 0)) = 1 := by
      have heq := (PiLp.volume_preserving_ofLp (Fin 0)).measure_preimage
        (MeasurableSet.univ.nullMeasurableSet)
      rw [Set.preimage_univ] at heq
      rw [heq]
      have huniv : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) := by
        ext x; simp
      change Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = 1
      rw [huniv, MeasureTheory.Measure.pi_pi]
      simp
    rw [hvol]
    simp [omega, Real.Gamma_one]
  | succ n =>
    rw [Measure.real, EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
    have hpos : 0 ≤ Real.sqrt Real.pi ^ (n + 1) / Real.Gamma (((n + 1 : ℕ) : ℝ) / 2 + 1) := by
      refine div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) ?_
      exact (Real.Gamma_pos_of_pos (by positivity)).le
    rw [ENNReal.toReal_ofReal hpos]
    unfold omega
    congr 1
    · rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_nonneg]
      congr 1
      ring
    · congr 1
      ring

/-- **Section 5.2 Clamped Coefficient at `m = 1` (line 830)**:
For EVERY dimension `d : ℕ`, `Weyl.clampCoeff 1 d = -Weyl.b d`! -/
theorem clampCoeff_one_eq_neg_b (d : ℕ) :
    clampCoeff 1 d = -b d := by
  unfold clampCoeff b a
  have hIco : Finset.Ico 1 1 = ∅ := Finset.Ico_eq_empty (lt_irrefl 1)
  simp only [hIco, Finset.sum_empty, zero_div, sub_zero, setIntegral_const, smul_eq_mul]
  rw [volume_unit_ball_eq_omega (d - 1)]
  ring

/-- **Section 5.2 Clamped Half-Line Jet-Matrix Nullspace (Lagrange Vanishing, lines 800–802)**:
For ANY `m + 1` distinct complex roots `z : Fin (m + 1) → ℂ` and any power `0 ≤ r < m`,
the residues `1 / p'(z_i)` annihilate `z^r`:
**`∑ i : Fin (m + 1), z i ^ r / (∏ j ∈ Finset.univ.erase i, (z i - z j)) = 0`**! -/
theorem lagrange_weight_vanishing {m : ℕ} {z : Fin (m + 1) → ℂ} (hinj : Function.Injective z)
    {r : ℕ} (hr : r < m) :
    (∑ i : Fin (m + 1), z i ^ r / (∏ j ∈ Finset.univ.erase i, (z i - z j))) = 0 := by
  have hinjOn : Set.InjOn z (Finset.univ : Finset (Fin (m + 1))) := fun a _ b _ h => hinj h
  have hdeg : ((Polynomial.X : ℂ[X]) ^ r).degree < ((Finset.univ : Finset (Fin (m + 1))).card : WithBot ℕ) := by
    rw [Polynomial.degree_X_pow, Finset.card_fin]
    exact_mod_cast (by omega : r < m + 1)
  have hinterp : Lagrange.interpolate (Finset.univ : Finset (Fin (m + 1))) z
      (fun i => ((Polynomial.X : ℂ[X]) ^ r).eval (z i)) = (Polynomial.X : ℂ[X]) ^ r :=
    (Lagrange.eq_interpolate hinjOn hdeg).symm
  have hcoeff := congrArg (fun p : ℂ[X] => p.coeff m) hinterp
  simp only [Polynomial.coeff_X_pow, show m ≠ r by omega, ite_false] at hcoeff
  rw [← hcoeff, Lagrange.interpolate_apply, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.coeff_C_mul]
  unfold Lagrange.basis
  have hmonic : (∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (z j))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (z j)
  have hnatDeg : (∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (z j))).natDegree = m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (z j)]
    simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
  have hlead : (∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (z j))).coeff m = 1 := by
    have hlc := hmonic.leadingCoeff
    rw [Polynomial.leadingCoeff, hnatDeg] at hlc
    exact hlc
  have hprod_div : (∏ j ∈ Finset.univ.erase i, Lagrange.basisDivisor (z i) (z j)) =
      Polynomial.C (∏ j ∈ Finset.univ.erase i, (z i - z j)⁻¹) *
        (∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (z j))) := by
    have hbd : ∀ j : Fin (m + 1), Lagrange.basisDivisor (z i) (z j) =
        Polynomial.C (z i - z j)⁻¹ * (Polynomial.X - Polynomial.C (z j)) := by
      intro j
      unfold Lagrange.basisDivisor
      ring
    simp_rw [hbd]
    rw [Finset.prod_mul_distrib, map_prod]
  rw [hprod_div, Polynomial.coeff_C_mul, hlead, mul_one, Finset.prod_inv_distrib, div_eq_mul_inv]

/-- **Section 5.2 Clamped Scattering Ratio & Unitarity (lines 805–809)**:
For `k : ℝ` (`k ≠ 0`) and decaying exponents `ρ : Fin n → ℂ` with `ρ j ≠ 0` and
`k - I * ρ j ≠ 0`:
1. The ratio `((-2 k) * ∏ (-k - I ρ_j)) / ((2 k) * ∏ (k - I ρ_j))` equals
   `-∏ ((1 - I k / ρ_j) / (1 + I k / ρ_j))`;
2. If `ρ` is closed under complex conjugation (`∃ σ : Equiv.Perm (Fin n), ∀ j, ρ (σ j) = conj (ρ j)`),
   then **`‖-∏ j, (1 - I * k / ρ j) / (1 + I * k / ρ j)‖ = 1`**! -/
theorem clamped_scattering_ratio_and_unitary {n : ℕ} {k : ℝ} (hk : k ≠ 0) {ρ : Fin n → ℂ}
    (hρ0 : ∀ j, ρ j ≠ 0) (hρk : ∀ j, (k : ℂ) - Complex.I * ρ j ≠ 0) :
    let R : ℂ := -∏ j : Fin n, (1 - Complex.I * (k : ℂ) / ρ j) / (1 + Complex.I * (k : ℂ) / ρ j)
    ((-2 * (k : ℂ) * ∏ j : Fin n, (-(k : ℂ) - Complex.I * ρ j)) /
      (2 * (k : ℂ) * ∏ j : Fin n, ((k : ℂ) - Complex.I * ρ j)) = R) ∧
    ((∃ σ : Equiv.Perm (Fin n), ∀ j, ρ (σ j) = conj (ρ j)) → ‖R‖ = 1) := by
  intro R
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have h2k : (2 : ℂ) * (k : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hkC
  have hden_ne : ∀ j, 1 + Complex.I * (k : ℂ) / ρ j ≠ 0 := by
    intro j h0
    apply hρk j
    have hmul : (-Complex.I * ρ j) * (1 + Complex.I * (k : ℂ) / ρ j) = (k : ℂ) - Complex.I * ρ j := by
      field_simp [hρ0 j]
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination -(k : ℂ) * hI
    rw [← hmul, h0, mul_zero]
  have hterm : ∀ j, (-(k : ℂ) - Complex.I * ρ j) / ((k : ℂ) - Complex.I * ρ j) =
      (1 - Complex.I * (k : ℂ) / ρ j) / (1 + Complex.I * (k : ℂ) / ρ j) := by
    intro j
    have hnum : (-Complex.I * ρ j) * (1 - Complex.I * (k : ℂ) / ρ j) = -(k : ℂ) - Complex.I * ρ j := by
      field_simp [hρ0 j]
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination (k : ℂ) * hI
    have hden : (-Complex.I * ρ j) * (1 + Complex.I * (k : ℂ) / ρ j) = (k : ℂ) - Complex.I * ρ j := by
      field_simp [hρ0 j]
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination -(k : ℂ) * hI
    have hIρ : -Complex.I * ρ j ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (hρ0 j)
    rw [← hnum, ← hden, mul_div_mul_left _ _ hIρ]
  constructor
  · dsimp only [R]
    have hdiv_prod : (∏ j : Fin n, (-(k : ℂ) - Complex.I * ρ j)) /
        (∏ j : Fin n, ((k : ℂ) - Complex.I * ρ j)) =
        ∏ j : Fin n, (1 - Complex.I * (k : ℂ) / ρ j) / (1 + Complex.I * (k : ℂ) / ρ j) := by
      rw [← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun j _ => hterm j
    calc (-2 * (k : ℂ) * ∏ j, (-(k : ℂ) - Complex.I * ρ j)) /
          (2 * (k : ℂ) * ∏ j, ((k : ℂ) - Complex.I * ρ j))
        = (-(2 * (k : ℂ)) / (2 * (k : ℂ))) *
            ((∏ j, (-(k : ℂ) - Complex.I * ρ j)) / (∏ j, ((k : ℂ) - Complex.I * ρ j))) := by ring
      _ = (-1) * ((∏ j, (-(k : ℂ) - Complex.I * ρ j)) / (∏ j, ((k : ℂ) - Complex.I * ρ j))) := by
            rw [neg_div, div_self h2k]
      _ = -∏ j, (1 - Complex.I * (k : ℂ) / ρ j) / (1 + Complex.I * (k : ℂ) / ρ j) := by
            rw [hdiv_prod]; ring
  · rintro ⟨σ, hσ⟩
    have hnormSq : Complex.normSq R = 1 := by
      -- Compute `R * conj R = 1`!
      have hmul : R * conj R = 1 := by
        dsimp only [R]
        rw [map_neg, map_prod, neg_mul_neg]
        have hreindex : (∏ j : Fin n, (1 - Complex.I * (k : ℂ) / ρ j) / (1 + Complex.I * (k : ℂ) / ρ j)) =
            ∏ j : Fin n, (1 - Complex.I * (k : ℂ) / ρ (σ j)) / (1 + Complex.I * (k : ℂ) / ρ (σ j)) :=
          (Equiv.prod_comp σ _).symm
        rw [hreindex, ← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun j _ => ?_
        rw [hσ j, map_div₀, map_sub, map_add, map_one, map_div₀, map_mul, Complex.conj_I,
          Complex.conj_ofReal]
        have h1 : (1 - -Complex.I * (k : ℂ) / conj (ρ j)) = 1 + Complex.I * (k : ℂ) / conj (ρ j) := by ring
        have h2 : (1 + -Complex.I * (k : ℂ) / conj (ρ j)) = 1 - Complex.I * (k : ℂ) / conj (ρ j) := by ring
        rw [h1, h2]
        have hden1 : 1 + Complex.I * (k : ℂ) / conj (ρ j) ≠ 0 := by
          rw [← hσ j]; exact hden_ne (σ j)
        have hden2 : 1 - Complex.I * (k : ℂ) / conj (ρ j) ≠ 0 := by
          have hconj_ne : conj (1 + Complex.I * (k : ℂ) / ρ j) ≠ 0 := by
            intro h0; exact hden_ne j ((map_eq_zero conj).mp h0)
          rw [map_add, map_one, map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal] at hconj_ne
          simpa [sub_eq_add_neg, neg_mul, neg_div] using hconj_ne
        field_simp [hden1, hden2]
      have hre := congrArg Complex.re hmul
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.one_re] at hre
      exact hre
    have hsq : ‖R‖ ^ 2 = 1 := by rw [Complex.sq_norm, hnormSq]
    nlinarith [norm_nonneg R]

/-- **Section 5.3 Free Plate Surface-Wave Factor Properties (lines 862 & 879)**:
For `f(α) = 4 α - 1 - 3 α² + 2 (1 - α) √(2 α² - 2 α + 1)`:
1. `f 0 = 1`;
2. `2 α² - 2 α + 1 > 0` for all `α : ℝ`;
3. `f α > 0` for ALL `-3 < α < 1` (covering the entire plate range `-1 / (d - 1) < α < 1` for
   `d ≥ 2` in `SpecGate.Weyl.HigherB`)! -/
theorem freePlate_f_properties :
    let f : ℝ → ℝ := fun α => 4 * α - 1 - 3 * α ^ 2 + 2 * (1 - α) * Real.sqrt (2 * α ^ 2 - 2 * α + 1)
    (f 0 = 1) ∧
    (∀ α : ℝ, 0 < 2 * α ^ 2 - 2 * α + 1) ∧
    (∀ α : ℝ, -3 < α → α < 1 → 0 < f α) := by
  intro f
  have hrad : ∀ α : ℝ, 0 < 2 * α ^ 2 - 2 * α + 1 := fun α => by
    have : 2 * α ^ 2 - 2 * α + 1 = (α - 1) ^ 2 + α ^ 2 := by ring
    nlinarith [sq_nonneg (α - 1), sq_nonneg α]
  refine ⟨by simp [f]; norm_num, hrad, fun α hlo hhi => ?_⟩
  dsimp only [f]
  have h1a : 0 < 1 - α := by linarith
  have hsqrt_pos : 0 < Real.sqrt (2 * α ^ 2 - 2 * α + 1) := Real.sqrt_pos.mpr (hrad α)
  -- Compare `(2 (1 - α) √(2 α² - 2 α + 1))²` against `(3 α² - 4 α + 1)²`:
  -- Their difference is `(1 - α)² * (1 - α) * (3 + α) > 0`!
  have hsq_lt : (3 * α ^ 2 - 4 * α + 1) ^ 2 <
      (2 * (1 - α) * Real.sqrt (2 * α ^ 2 - 2 * α + 1)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (hrad α).le]
    have hdiff : (2 * (1 - α)) ^ 2 * (2 * α ^ 2 - 2 * α + 1) - (3 * α ^ 2 - 4 * α + 1) ^ 2 =
        (1 - α) ^ 3 * (3 + α) := by ring
    have hpos : 0 < (1 - α) ^ 3 * (3 + α) := mul_pos (pow_pos h1a 3) (by linarith)
    linarith
  have hrhs_pos : 0 < 2 * (1 - α) * Real.sqrt (2 * α ^ 2 - 2 * α + 1) := by positivity
  have hlt : 3 * α ^ 2 - 4 * α + 1 < 2 * (1 - α) * Real.sqrt (2 * α ^ 2 - 2 * α + 1) := by
    by_contra! hge
    nlinarith [sq_nonneg (3 * α ^ 2 - 4 * α + 1)]
  linarith

end ClampedAndPlate

/-! ## Part 2: Section 6.1 — Heat-to-Weyl Matching, Hodge Duality & Positive-Mode Splitting -/

section HodgeTheory

/-- **Section 6.1 Heat-to-Weyl Leading Identity (line 984)**:
For every `j : ℕ`, `Weyl.a j * Real.Gamma (1 + (j : ℝ) / 2) = (4 * Real.pi) ^ (-(j : ℝ) / 2)`. -/
theorem a_mul_gamma_eq (j : ℕ) :
    a j * Real.Gamma (1 + (j : ℝ) / 2) = (4 * Real.pi) ^ (-(j : ℝ) / 2) := by
  unfold a omega
  have hΓ : Real.Gamma (1 + (j : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have h4pi : (0 : ℝ) < 4 * Real.pi := by positivity
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  calc Real.pi ^ ((j : ℝ) / 2) / Real.Gamma (1 + (j : ℝ) / 2) / (2 * Real.pi) ^ j *
        Real.Gamma (1 + (j : ℝ) / 2)
      = Real.pi ^ ((j : ℝ) / 2) / (2 * Real.pi) ^ j := by field_simp [hΓ]
    _ = (4 * Real.pi) ^ (-(j : ℝ) / 2) := by
          rw [neg_div, Real.rpow_neg h4pi.le, ← one_div,
            eq_div_iff (Real.rpow_pos_of_pos h4pi _).ne',
            div_mul_eq_mul_div, div_eq_iff (pow_ne_zero j h2pi.ne'), one_mul]
          rw [← Real.mul_rpow Real.pi_nonneg h4pi.le,
            show Real.pi * (4 * Real.pi) = (2 * Real.pi) ^ 2 by ring,
            ← Real.rpow_natCast (2 * Real.pi) 2, ← Real.rpow_mul h2pi.le,
            show ((2 : ℕ) : ℝ) * ((j : ℝ) / 2) = (j : ℝ) by push_cast; ring, Real.rpow_natCast]

/-- **Section 6.1 Heat-to-Weyl Boundary Identity (line 984)**:
For every `d ≥ 1`,
`Weyl.b d * Real.Gamma (1 + ((d - 1 : ℕ) : ℝ) / 2) = (1 / 4) * (4 * Real.pi) ^ (-((d - 1 : ℕ) : ℝ) / 2)`. -/
theorem b_mul_gamma_eq (d : ℕ) :
    b d * Real.Gamma (1 + ((d - 1 : ℕ) : ℝ) / 2) =
      (1 / 4 : ℝ) * (4 * Real.pi) ^ (-((d - 1 : ℕ) : ℝ) / 2) := by
  unfold b
  calc a (d - 1) / 4 * Real.Gamma (1 + ((d - 1 : ℕ) : ℝ) / 2)
      = (1 / 4 : ℝ) * (a (d - 1) * Real.Gamma (1 + ((d - 1 : ℕ) : ℝ) / 2)) := by ring
    _ = (1 / 4 : ℝ) * (4 * Real.pi) ^ (-((d - 1 : ℕ) : ℝ) / 2) := by rw [a_mul_gamma_eq (d - 1)]

/-- **Section 6.1 Hodge Star Duality of Full Form Coefficients (Eq. 6.3, lines 967–968)**:
For `2 ≤ d` and `0 ≤ p ≤ d`, swapping `p ↔ d - p` preserves the bulk multiplicity `choose d p`
and NEGATES the boundary multiplicity `diffChoose (d - 1) p` (matching `H_p^+ = H_{d - p}^-`
with opposite boundary sign `ε`)! -/
theorem hodge_duality_coeff {d p : ℕ} (hd : 2 ≤ d) (hp : p ≤ d) :
    Nat.choose d p = Nat.choose d (d - p) ∧
    diffChoose (d - 1) p = -diffChoose (d - 1) (d - p) := by
  refine ⟨(Nat.choose_symm hp).symm, ?_⟩
  unfold diffChoose
  by_cases hp0 : p = 0
  · subst hp0
    have hdn0 : d ≠ 0 := by omega
    have hgt : d - 1 < d := by omega
    simp only [ite_true, hdn0, ite_false, Nat.choose_zero_right, Nat.sub_zero,
      Nat.choose_eq_zero_of_lt hgt, Nat.choose_self]
    ring
  · by_cases hpd : p = d
    · have hgt : d - 1 < d := by omega
      have hd0 : d ≠ 0 := by omega
      rw [hpd]
      simp only [hd0, ite_false, Nat.sub_self, ite_true, Nat.choose_zero_right,
        Nat.choose_eq_zero_of_lt hgt, Nat.choose_self]
      ring
    · have hdp_ne : d - p ≠ 0 := by omega
      have hle1 : p ≤ d - 1 := by omega
      have hle2 : p - 1 ≤ d - 1 := by omega
      have hsym1 : Nat.choose (d - 1) p = Nat.choose (d - 1) (d - p - 1) := by
        have hsub : d - 1 - p = d - p - 1 := by omega
        rw [← hsub]
        exact (Nat.choose_symm hle1).symm
      have hsym2 : Nat.choose (d - 1) (p - 1) = Nat.choose (d - 1) (d - p) := by
        have hsub : d - 1 - (p - 1) = d - p := by omega
        rw [← hsub]
        exact (Nat.choose_symm hle2).symm
      simp only [hp0, hdp_ne, ite_false, hsym1, hsym2]
      ring

/-- **Section 6.1 Abstract Positive-Mode Hodge Decomposition & Exact/Coexact Isometry
(Eq. 6.2, lines 948–961)**:
Let `H` be a complex inner-product space (representing `⨁_p Ω^p`) with linear operators
`dOp, δOp : H →ₗ[ℂ] H` satisfying `dOp² = 0`, `δOp² = 0`, and formal adjointness
`⟪dOp u, v⟫ = ⟪u, δOp v⟫`. Then for any `s > 0`:
1. Every positive `s`-eigenform (`dOp (δOp u) + δOp (dOp u) = (s : ℂ) • u`) splits as
   `u = u_ex + u_co` where `u_ex = (s⁻¹ : ℂ) • dOp (δOp u)` and `u_co = (s⁻¹ : ℂ) • δOp (dOp u)`;
2. `dOp u_ex = 0`, `δOp u_co = 0`, and `⟪u_ex, u_co⟫_ℂ = 0` (exact & coexact summands are orthogonal);
3. Both `u_ex` and `u_co` are themselves `s`-eigenforms;
4. On any co-closed `s`-eigenform `v` (`δOp v = 0`, `δOp (dOp v) = (s : ℂ) • v`), the scaled
   exterior derivative `w = ((Real.sqrt s)⁻¹ : ℂ) • dOp v` is an exact `s`-eigenform satisfying
   **`‖w‖ = ‖v‖`** and **`((Real.sqrt s)⁻¹ : ℂ) • δOp w = v`** (unitary isomorphism `C_{p-1} ≃ E_p`)! -/
theorem hodge_positive_mode_splitting {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (dOp δOp : H →ₗ[ℂ] H)
    (hd2 : ∀ x, dOp (dOp x) = 0) (hδ2 : ∀ x, δOp (δOp x) = 0)
    (hadj : ∀ x y, inner ℂ (dOp x) y = inner ℂ x (δOp y))
    {s : ℝ} (hs : 0 < s) :
    (∀ u : H, dOp (δOp u) + δOp (dOp u) = (s : ℂ) • u →
      let u_ex : H := ((s⁻¹ : ℝ) : ℂ) • dOp (δOp u)
      let u_co : H := ((s⁻¹ : ℝ) : ℂ) • δOp (dOp u)
      u = u_ex + u_co ∧
      dOp u_ex = 0 ∧ δOp u_co = 0 ∧
      inner ℂ u_ex u_co = 0 ∧
      (dOp (δOp u_ex) + δOp (dOp u_ex) = (s : ℂ) • u_ex) ∧
      (dOp (δOp u_co) + δOp (dOp u_co) = (s : ℂ) • u_co)) ∧
    (∀ v : H, δOp v = 0 → dOp (δOp v) + δOp (dOp v) = (s : ℂ) • v →
      let w : H := (((Real.sqrt s)⁻¹ : ℝ) : ℂ) • dOp v
      dOp w = 0 ∧
      (dOp (δOp w) + δOp (dOp w) = (s : ℂ) • w) ∧
      ‖w‖ = ‖v‖ ∧
      (((Real.sqrt s)⁻¹ : ℝ) : ℂ) • δOp w = v) := by
  constructor
  · intro u hu u_ex u_co
    have hsum : u = u_ex + u_co := by
      dsimp only [u_ex, u_co]
      rw [← smul_add, hu, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hs.ne',
        Complex.ofReal_one, one_smul]
    have hd_ex : dOp u_ex = 0 := by dsimp only [u_ex]; rw [map_smul, hd2, smul_zero]
    have hδ_co : δOp u_co = 0 := by dsimp only [u_co]; rw [map_smul, hδ2, smul_zero]
    have horth : inner ℂ u_ex u_co = 0 := by
      dsimp only [u_ex, u_co]
      rw [inner_smul_left, inner_smul_right, hadj, hδ2, inner_zero_right, mul_zero, mul_zero]
    have heig_ex : dOp (δOp u_ex) + δOp (dOp u_ex) = (s : ℂ) • u_ex := by
      rw [hd_ex, map_zero, add_zero]
      dsimp only [u_ex]
      have hδ_split : δOp (dOp (δOp u)) = (s : ℂ) • δOp u := by
        have := congrArg δOp hu
        rw [map_add, map_smul, hδ2, add_zero] at this
        exact this
      rw [map_smul, map_smul, hδ_split, map_smul, smul_comm]
    have heig_co : dOp (δOp u_co) + δOp (dOp u_co) = (s : ℂ) • u_co := by
      rw [hδ_co, map_zero, zero_add]
      dsimp only [u_co]
      have hd_split : dOp (δOp (dOp u)) = (s : ℂ) • dOp u := by
        have := congrArg dOp hu
        rw [map_add, map_smul, hd2, zero_add] at this
        exact this
      rw [map_smul, map_smul, hd_split, map_smul, smul_comm]
    exact ⟨hsum, hd_ex, hδ_co, horth, heig_ex, heig_co⟩
  · intro v hδv hv w
    have hδdv : δOp (dOp v) = (s : ℂ) • v := by
      rw [hδv, map_zero, zero_add] at hv; exact hv
    have hdw : dOp w = 0 := by dsimp only [w]; rw [map_smul, hd2, smul_zero]
    have hinv : (((Real.sqrt s)⁻¹ : ℝ) : ℂ) • δOp w = v := by
      dsimp only [w]
      rw [map_smul, hδdv, smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      have hmul : (Real.sqrt s)⁻¹ * (Real.sqrt s)⁻¹ * s = 1 := by
        rw [← mul_inv, Real.mul_self_sqrt hs.le, inv_mul_cancel₀ hs.ne']
      rw [hmul, Complex.ofReal_one, one_smul]
    have heig_w : dOp (δOp w) + δOp (dOp w) = (s : ℂ) • w := by
      rw [hdw, map_zero, add_zero]
      dsimp only [w]
      rw [map_smul, hδdv, map_smul, map_smul, smul_comm]
    have hnorm : ‖w‖ = ‖v‖ := by
      have hsq : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
        have hinner : inner ℂ w w = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
          dsimp only [w]
          rw [inner_smul_left, inner_smul_right, hadj, hδdv, inner_smul_right, Complex.conj_ofReal]
          rw [inner_self_eq_norm_sq_to_K]
          simp only [Complex.coe_algebraMap]
          rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
          have hmul : (Real.sqrt s)⁻¹ * (Real.sqrt s)⁻¹ * s = 1 := by
            rw [← mul_inv, Real.mul_self_sqrt hs.le, inv_mul_cancel₀ hs.ne']
          rw [hmul, Complex.ofReal_one, one_mul]
          exact (Complex.ofReal_pow ‖v‖ 2).symm
        have hre := congrArg Complex.re hinner
        rw [inner_self_eq_norm_sq_to_K] at hre
        simp only [Complex.coe_algebraMap] at hre
        rw [← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_re] at hre
        exact hre
      nlinarith [norm_nonneg w, norm_nonneg v]
    exact ⟨hdw, heig_w, hnorm, hinv⟩

end HodgeTheory

/-! ## Part 3: Section 9 — Model Spectra: Round Hemisphere Counterexample -/

section HemisphereCounterexample

/-- **Section 9 Round Hemisphere Cluster Jump Identity (lines 1335–1350)**:
For every dimension `d ≥ 2` and cluster index `k ≥ 1`, the exact Dirichlet cluster jump
`choose (k + d - 1) d - choose (k + d - 2) d = choose (k + d - 2) (d - 1)` divided by
`x_k ^ (d - 1)` (where `x_k = √(k (k + d - 1))`) converges to `1 / (d - 1)! > 0` as `k → ∞`! -/
theorem hemisphere_jump_tendsto {d : ℕ} (hd : 2 ≤ d) :
    (∀ k : ℕ, 1 ≤ k →
      Nat.choose (k + d - 1) d = Nat.choose (k + d - 2) d + Nat.choose (k + d - 2) (d - 1)) ∧
    Tendsto (fun k : ℕ =>
      (Nat.choose (k + d - 2) (d - 1) : ℝ) /
        (Real.sqrt ((k : ℝ) * ((k : ℝ) + (d : ℝ) - 1))) ^ (d - 1))
      atTop (𝓝 (1 / (Nat.factorial (d - 1) : ℝ))) := by
  constructor
  · intro k hk
    have hchoose := Nat.choose_succ_succ (k + d - 2) (d - 1)
    have h1 : (k + d - 2).succ = k + d - 1 := by omega
    have h2 : (d - 1).succ = d := by omega
    rw [h1, h2] at hchoose
    omega
  · -- Write `choose (k + d - 2) (d - 1) * (d - 1)! = ∏_{i < d - 1} (k + i)`!
    have hprod_nat : ∀ k r : ℕ, 1 ≤ k →
        Nat.choose (k + r - 1) r * Nat.factorial r = ∏ i ∈ Finset.range r, (k + i) := by
      intro k r hk
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Finset.prod_range_succ, ← ih, Nat.factorial_succ]
        have hstep := Nat.add_one_mul_choose_eq (k + r - 1) r
        have hkr : k + r - 1 + 1 = k + r := by omega
        rw [hkr] at hstep
        have hkr2 : k + (r + 1) - 1 = k + r := by omega
        rw [hkr2]
        calc Nat.choose (k + r) (r + 1) * ((r + 1) * Nat.factorial r)
            = (Nat.choose (k + r) (r + 1) * (r + 1)) * Nat.factorial r := by ring
          _ = ((k + r) * Nat.choose (k + r - 1) r) * Nat.factorial r := by rw [← hstep]
          _ = Nat.choose (k + r - 1) r * Nat.factorial r * (k + r) := by ring
    have hprod_eq : ∀ k : ℕ, 1 ≤ k →
        (Nat.choose (k + d - 2) (d - 1) : ℝ) * (Nat.factorial (d - 1) : ℝ) =
          ∏ i ∈ Finset.range (d - 1), ((k : ℝ) + (i : ℝ)) := by
      intro k hk
      have hnat := hprod_nat k (d - 1) hk
      have hsub : k + (d - 1) - 1 = k + d - 2 := by omega
      rw [hsub] at hnat
      have hcast := congrArg (fun n : ℕ => (n : ℝ)) hnat
      simpa [Nat.cast_mul, Nat.cast_prod, Nat.cast_add] using hcast
    -- Each factor `(k + i) / x_k → 1` as `k → ∞`!
    have hfac : ∀ i : ℕ,
        Tendsto (fun k : ℕ => ((k : ℝ) + (i : ℝ)) / Real.sqrt ((k : ℝ) * ((k : ℝ) + (d : ℝ) - 1)))
          atTop (𝓝 1) := by
      intro i
      -- Square: `((k + i) / √(k(k + d - 1)))² = (1 + i/k)² / (1 + (d-1)/k) → 1`!
      have hsq : Tendsto (fun k : ℕ =>
          (((k : ℝ) + (i : ℝ)) / Real.sqrt ((k : ℝ) * ((k : ℝ) + (d : ℝ) - 1))) ^ 2)
          atTop (𝓝 1) := by
        have h1 : Tendsto (fun k : ℕ => (1 + (i : ℝ) / (k : ℝ)) ^ 2 / (1 + ((d : ℝ) - 1) / (k : ℝ)))
            atTop (𝓝 ((1 + 0) ^ 2 / (1 + 0))) := by
          refine Tendsto.div (Tendsto.pow (tendsto_const_nhds.add ?_) 2) (tendsto_const_nhds.add ?_) (by norm_num)
          · exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
          · exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        simp only [add_zero, one_pow, div_one] at h1
        refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with k hk
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hkd_pos : (0 : ℝ) < (k : ℝ) + (d : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          linarith
        have hkd_ne : (k : ℝ) + ((d : ℝ) - 1) ≠ 0 := by linarith
        rw [div_pow, Real.sq_sqrt (mul_nonneg hk_pos.le hkd_pos.le)]
        field_simp [hk_pos.ne', hkd_pos.ne', hkd_ne]
        ring
      have hsqrt_t := hsq.sqrt
      rw [Real.sqrt_one] at hsqrt_t
      refine hsqrt_t.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hnn : 0 ≤ ((k : ℝ) + (i : ℝ)) / Real.sqrt ((k : ℝ) * ((k : ℝ) + (d : ℝ) - 1)) := by
        positivity
      exact Real.sqrt_sq hnn
    have hprod_t : Tendsto (fun k : ℕ =>
        ∏ i ∈ Finset.range (d - 1),
          (((k : ℝ) + (i : ℝ)) / Real.sqrt ((k : ℝ) * ((k : ℝ) + (d : ℝ) - 1))))
        atTop (𝓝 1) := by
      have hgen : ∀ s : Finset ℕ, Tendsto (fun k : ℕ =>
          ∏ i ∈ s, (((k : ℝ) + (i : ℝ)) / Real.sqrt ((k : ℝ) * ((k : ℝ) + (d : ℝ) - 1))))
          atTop (𝓝 1) := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          simp only [Finset.prod_cons]
          simpa using (hfac a).mul ih
      exact hgen (Finset.range (d - 1))
    have hdiv_t := hprod_t.div_const (Nat.factorial (d - 1) : ℝ)
    refine hdiv_t.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hfac_ne : (Nat.factorial (d - 1) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (d - 1)
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range, ← hprod_eq k hk]
    field_simp [hfac_ne]

/-- **Section 9 Round Hemisphere Little-Oh Failure (lines 1343–1350)**:
For EVERY `d ≥ 2`, if a monotone counting function `N : ℝ → ℝ` has cluster jump
`N x_k - N (x_k - 1 / k) ≥ choose (k + d - 2) (d - 1)` at `x_k = √(k (k + d - 1))`
(as holds for BOTH Dirichlet and Neumann on the round hemisphere `S^d_+`), then for **NO**
constants `A B : ℝ` can `N` satisfy `N(t) = A t^d + B t^(d - 1) + o(t^(d - 1))`! -/
theorem hemisphere_littleO_failure {d : ℕ} (hd : 2 ≤ d) {N : ℝ → ℝ}
    (hjump : ∀ᶠ k : ℕ in atTop,
      let x := Real.sqrt ((k : ℝ) * ((k : ℝ) + (d : ℝ) - 1))
      (Nat.choose (k + d - 2) (d - 1) : ℝ) ≤ N x - N (x - 1 / (k : ℝ))) :
    ∀ A B : ℝ, ¬ ((fun t : ℝ => N t - A * t ^ d - B * t ^ (d - 1)) =o[atTop]
      (fun t : ℝ => t ^ (d - 1))) := by
  intro A B hlaw
  let x : ℕ → ℝ := fun k => Real.sqrt ((k : ℝ) * ((k : ℝ) + (d : ℝ) - 1))
  have hx_tendsto : Tendsto x atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_) tendsto_natCast_atTop_atTop
    dsimp only [x]
    have hkd : (k : ℝ) ≤ (k : ℝ) + (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    calc (k : ℝ) = Real.sqrt ((k : ℝ) * (k : ℝ)) := (Real.sqrt_mul_self (Nat.cast_nonneg k)).symm
      _ ≤ Real.sqrt ((k : ℝ) * ((k : ℝ) + (d : ℝ) - 1)) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hkd (Nat.cast_nonneg k))
  have hx_sub_tendsto : Tendsto (fun k : ℕ => x k - 1 / (k : ℝ)) atTop atTop := by
    have hinv : Tendsto (fun k : ℕ => 1 / (k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [sub_eq_add_neg] using Tendsto.atTop_add hx_tendsto hinv.neg
  -- Compare `(N(x k) - N(x k - 1/k)) / (x k)^(d - 1) → 0` under `hlaw` vs `≥ 1 / (d - 1)! > 0`!
  let c₀ : ℝ := 1 / (Nat.factorial (d - 1) : ℝ)
  have hc₀ : 0 < c₀ := by
    dsimp only [c₀]
    exact one_div_pos.mpr (by exact_mod_cast Nat.factorial_pos (d - 1))
  -- Main term difference `(A x^d + B x^(d-1)) - (A (x - 1/k)^d + B (x - 1/k)^(d-1))` is `O(x^(d-1) / k) = o(x^(d-1))`!
  have hpoly_diff : Tendsto (fun k : ℕ =>
      ((A * x k ^ d + B * x k ^ (d - 1)) -
        (A * (x k - 1 / (k : ℝ)) ^ d + B * (x k - 1 / (k : ℝ)) ^ (d - 1))) / x k ^ (d - 1))
      atTop (𝓝 0) := by
    -- Factor out `x k ^ (d - 1)`: `A * x k * (1 - (1 - 1/(k x k))^d) + B * (1 - (1 - 1/(k x k))^(d-1)) → 0`!
    -- Even simpler: `|x^n - (x - δ)^n| ≤ n * x^(n-1) * δ` for `0 ≤ δ ≤ x` (by mean value / telescoping)!
    have hpow_diff : ∀ n : ℕ, ∀ u v : ℝ, 0 ≤ v → v ≤ u →
        u ^ n - v ^ n ≤ (n : ℝ) * u ^ (n - 1) * (u - v) := by
      intro n u v hv hvu
      induction n with
      | zero => simp
      | succ n ih =>
        have h1 : u ^ (n + 1) - v ^ (n + 1) = (u - v) * u ^ n + v * (u ^ n - v ^ n) := by
          rw [pow_succ, pow_succ]; ring
        rw [h1]
        have hstep : v * (u ^ n - v ^ n) ≤ u * ((n : ℝ) * u ^ (n - 1) * (u - v)) := by
          have hnn : 0 ≤ u ^ n - v ^ n := sub_nonneg.mpr (pow_le_pow_left₀ hv hvu n)
          calc v * (u ^ n - v ^ n) ≤ u * (u ^ n - v ^ n) := mul_le_mul_of_nonneg_right hvu hnn
            _ ≤ u * ((n : ℝ) * u ^ (n - 1) * (u - v)) :=
                  mul_le_mul_of_nonneg_left ih (hv.trans hvu)
        cases n with
        | zero => simp
        | succ m =>
          have hmul : u * (((m + 1 : ℕ) : ℝ) * u ^ m * (u - v)) =
              ((m + 1 : ℕ) : ℝ) * u ^ (m + 1) * (u - v) := by rw [pow_succ']; ring
          simp only [Nat.add_sub_cancel] at hstep ⊢
          rw [hmul] at hstep
          push_cast at hstep ⊢
          linarith
    refine squeeze_zero_norm' ?_ (show Tendsto (fun k : ℕ =>
        (|A| * (d : ℝ) + |B| * ((d - 1 : ℕ) : ℝ)) / (k : ℝ)) atTop (𝓝 0) from
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 2] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hxk_ge_k : (k : ℝ) ≤ x k := by
      dsimp only [x]
      have hkd : (k : ℝ) ≤ (k : ℝ) + (d : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      calc (k : ℝ) = Real.sqrt ((k : ℝ) * (k : ℝ)) := (Real.sqrt_mul_self hk_pos.le).symm
        _ ≤ Real.sqrt ((k : ℝ) * ((k : ℝ) + (d : ℝ) - 1)) :=
              Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hkd hk_pos.le)
    have hxk_ge1 : 1 ≤ x k := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hinv_le1 : 1 / (k : ℝ) ≤ 1 := by
      rw [div_le_one hk_pos]; exact_mod_cast (by omega : 1 ≤ k)
    have hv_nn : 0 ≤ x k - 1 / (k : ℝ) := by linarith
    have hv_le : x k - 1 / (k : ℝ) ≤ x k := by linarith [show (0 : ℝ) ≤ 1 / (k : ℝ) by positivity]
    have hd_diff : 0 ≤ x k ^ d - (x k - 1 / (k : ℝ)) ^ d ∧
        x k ^ d - (x k - 1 / (k : ℝ)) ^ d ≤ (d : ℝ) * x k ^ (d - 1) * (1 / (k : ℝ)) := by
      refine ⟨sub_nonneg.mpr (pow_le_pow_left₀ hv_nn hv_le d), ?_⟩
      simpa using hpow_diff d (x k) (x k - 1 / (k : ℝ)) hv_nn hv_le
    have hdm1_diff : 0 ≤ x k ^ (d - 1) - (x k - 1 / (k : ℝ)) ^ (d - 1) ∧
        x k ^ (d - 1) - (x k - 1 / (k : ℝ)) ^ (d - 1) ≤
          ((d - 1 : ℕ) : ℝ) * x k ^ (d - 1 - 1) * (1 / (k : ℝ)) := by
      refine ⟨sub_nonneg.mpr (pow_le_pow_left₀ hv_nn hv_le (d - 1)), ?_⟩
      simpa using hpow_diff (d - 1) (x k) (x k - 1 / (k : ℝ)) hv_nn hv_le
    have hxp_le : x k ^ (d - 1 - 1) ≤ x k ^ (d - 1) :=
      pow_le_pow_right₀ hxk_ge1 (Nat.sub_le (d - 1) 1)
    have hxpow_pos : 0 < x k ^ (d - 1) := pow_pos (by linarith) _
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hxpow_pos, div_le_iff₀ hxpow_pos]
    have hrew : (A * x k ^ d + B * x k ^ (d - 1)) -
          (A * (x k - 1 / (k : ℝ)) ^ d + B * (x k - 1 / (k : ℝ)) ^ (d - 1)) =
        A * (x k ^ d - (x k - 1 / (k : ℝ)) ^ d) +
          B * (x k ^ (d - 1) - (x k - 1 / (k : ℝ)) ^ (d - 1)) := by ring
    rw [hrew]
    calc |A * (x k ^ d - (x k - 1 / (k : ℝ)) ^ d) +
            B * (x k ^ (d - 1) - (x k - 1 / (k : ℝ)) ^ (d - 1))|
        ≤ |A * (x k ^ d - (x k - 1 / (k : ℝ)) ^ d)| +
            |B * (x k ^ (d - 1) - (x k - 1 / (k : ℝ)) ^ (d - 1))| := abs_add_le _ _
      _ = |A| * (x k ^ d - (x k - 1 / (k : ℝ)) ^ d) +
            |B| * (x k ^ (d - 1) - (x k - 1 / (k : ℝ)) ^ (d - 1)) := by
              rw [abs_mul, abs_mul, abs_of_nonneg hd_diff.1, abs_of_nonneg hdm1_diff.1]
      _ ≤ |A| * ((d : ℝ) * x k ^ (d - 1) * (1 / (k : ℝ))) +
            |B| * (((d - 1 : ℕ) : ℝ) * x k ^ (d - 1) * (1 / (k : ℝ))) := by
              have hB_step : ((d - 1 : ℕ) : ℝ) * x k ^ (d - 1 - 1) * (1 / (k : ℝ)) ≤
                  ((d - 1 : ℕ) : ℝ) * x k ^ (d - 1) * (1 / (k : ℝ)) := by
                gcongr
              exact add_le_add
                (mul_le_mul_of_nonneg_left hd_diff.2 (abs_nonneg A))
                (mul_le_mul_of_nonneg_left (hdm1_diff.2.trans hB_step) (abs_nonneg B))
      _ = (|A| * (d : ℝ) + |B| * ((d - 1 : ℕ) : ℝ)) / (k : ℝ) * x k ^ (d - 1) := by ring
  -- Now derive contradiction from `hlaw` at `x k` and `x k - 1 / k`!
  have h1 := ((Asymptotics.isLittleO_iff.mp hlaw) (show 0 < c₀ / 8 by linarith))
  have h1x := hx_tendsto.eventually h1
  have h1xm := hx_sub_tendsto.eventually h1
  have hjp_lim := (hemisphere_jump_tendsto hd).2
  have hjp_ev : ∀ᶠ k : ℕ in atTop,
      c₀ / 2 ≤ (Nat.choose (k + d - 2) (d - 1) : ℝ) / x k ^ (d - 1) :=
    hjp_lim.eventually (Ici_mem_nhds (by linarith : c₀ / 2 < c₀))
  have hpd_ev : ∀ᶠ k : ℕ in atTop,
      |((A * x k ^ d + B * x k ^ (d - 1)) -
        (A * (x k - 1 / (k : ℝ)) ^ d + B * (x k - 1 / (k : ℝ)) ^ (d - 1))) / x k ^ (d - 1)| ≤ c₀ / 8 :=
    hpoly_diff.eventually (Metric.ball_mem_nhds 0 (by linarith : 0 < c₀ / 8)) |>.mono fun k hk => by
      rw [Real.dist_eq, sub_zero] at hk
      exact hk.le
  obtain ⟨k, hk_jump, hk_1x, hk_1xm, hk_jp, hk_pd, hk2⟩ :=
    (hjump.and (h1x.and (h1xm.and (hjp_ev.and (hpd_ev.and (eventually_ge_atTop 2)))))).exists
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hxk_ge1 : 1 ≤ x k := by
    dsimp only [x]
    have hkd : (k : ℝ) ≤ (k : ℝ) + (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hk2' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hge : (k : ℝ) ≤ Real.sqrt ((k : ℝ) * ((k : ℝ) + (d : ℝ) - 1)) :=
      calc (k : ℝ) = Real.sqrt ((k : ℝ) * (k : ℝ)) := (Real.sqrt_mul_self hk_pos.le).symm
        _ ≤ Real.sqrt ((k : ℝ) * ((k : ℝ) + (d : ℝ) - 1)) :=
              Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hkd hk_pos.le)
    linarith
  have hxpow_pos : 0 < x k ^ (d - 1) := pow_pos (by linarith) _
  have hv_nn : 0 ≤ x k - 1 / (k : ℝ) := by
    have : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one hk_pos]; exact_mod_cast (by omega : 1 ≤ k)
    linarith
  have hv_le : x k - 1 / (k : ℝ) ≤ x k := by linarith [show (0 : ℝ) ≤ 1 / (k : ℝ) by positivity]
  have hvpow_le : (x k - 1 / (k : ℝ)) ^ (d - 1) ≤ x k ^ (d - 1) :=
    pow_le_pow_left₀ hv_nn hv_le (d - 1)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hxpow_pos] at hk_1x
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hv_nn _)] at hk_1xm
  have hrem_x : |N (x k) - A * x k ^ d - B * x k ^ (d - 1)| / x k ^ (d - 1) ≤ c₀ / 8 :=
    (div_le_iff₀ hxpow_pos).mpr hk_1x
  have hrem_xm : |N (x k - 1 / (k : ℝ)) - A * (x k - 1 / (k : ℝ)) ^ d -
      B * (x k - 1 / (k : ℝ)) ^ (d - 1)| / x k ^ (d - 1) ≤ c₀ / 8 := by
    rw [div_le_iff₀ hxpow_pos]
    exact hk_1xm.trans (mul_le_mul_of_nonneg_left hvpow_le (by linarith))
  have hdiff_le : (N (x k) - N (x k - 1 / (k : ℝ))) / x k ^ (d - 1) ≤ 3 * c₀ / 8 := by
    have hsplit : (N (x k) - N (x k - 1 / (k : ℝ))) / x k ^ (d - 1) =
        (N (x k) - A * x k ^ d - B * x k ^ (d - 1)) / x k ^ (d - 1) -
        (N (x k - 1 / (k : ℝ)) - A * (x k - 1 / (k : ℝ)) ^ d - B * (x k - 1 / (k : ℝ)) ^ (d - 1)) /
          x k ^ (d - 1) +
        ((A * x k ^ d + B * x k ^ (d - 1)) -
          (A * (x k - 1 / (k : ℝ)) ^ d + B * (x k - 1 / (k : ℝ)) ^ (d - 1))) / x k ^ (d - 1) := by
      ring
    rw [hsplit]
    have ha1 := (abs_le.mp (by rwa [abs_div, abs_of_pos hxpow_pos] : |(N (x k) - A * x k ^ d - B * x k ^ (d - 1)) / x k ^ (d - 1)| ≤ c₀ / 8)).2
    have ha2 := (abs_le.mp (by rwa [abs_div, abs_of_pos hxpow_pos] : |(N (x k - 1 / (k : ℝ)) - A * (x k - 1 / (k : ℝ)) ^ d - B * (x k - 1 / (k : ℝ)) ^ (d - 1)) / x k ^ (d - 1)| ≤ c₀ / 8)).1
    have ha3 := (abs_le.mp hk_pd).2
    linarith
  have hdiff_ge : c₀ / 2 ≤ (N (x k) - N (x k - 1 / (k : ℝ))) / x k ^ (d - 1) :=
    hk_jp.trans (div_le_div_of_nonneg_right hk_jump hxpow_pos.le)
  linarith

end HemisphereCounterexample

end Weyl.AuxBridge.HigherOrderAndHodge
