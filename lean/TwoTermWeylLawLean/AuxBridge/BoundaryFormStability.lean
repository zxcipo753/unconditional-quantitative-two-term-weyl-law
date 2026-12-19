module

public import TwoTermWeylLawLean.SpecGate
public import TwoTermWeylLawLean.Coefficients

@[expose] public section

/-!
# Boundary Form Stability & Elasticity / Stokes Reduction (§§7–8)

Self-contained spectral, variational, and algebraic engines formalizing Sections 7 and 8 of
the two-term Weyl law paper, directly against `Weyl.SpecGate` (`Weyl.Law`, `Weyl.dimensions`,
`Weyl.Variational`, `Weyl.a`, `Weyl.b`, `Weyl.speedFactor`, `Weyl.diffChoose`, `Weyl.Wall`):

1. **Frequency-Sandwich Transfer of Two-Term Weyl Laws (`law_of_frequency_sandwich`, §7 lines 1093–1100)**:
   If `N` obeys `Law Ω N A₀ A₁` and `Ñ` satisfies for every fixed `h > 0`
   `N (R - h) - ε_h(R) ≤ Ñ R ≤ N (R + h) + ε_h(R)` with `ε_h = o(R^(d - 1))`, then
   `Law Ω Ñ A₀ A₁` holds with the exact same leading and boundary coefficients!

2. **Variational `dimensions` Monotonicity & Finite-Codimension Bounds (`dimensions_mono`,
   `dimensions_upper_of_codim`, `dimensions_lower_of_subspace`, §7)**:
   Direct min-max bounds on `SpecGate`'s `Weyl.dimensions admissible M Q c E` under form
   comparison and discarding at most `k` linear constraints.

3. **Trace-Window Decay (`trace_window_lower_littleO`, `trace_window_upper_littleO`,
   `trace_window_subcollection`, `trace_window_rescale`, §7 Lemma 7.1 Eq. 7.1–7.2)**:
   Given nonnegative sequences `s, w : ℕ → ℝ` (`s → ∞`) obeying Eq. (7.1), BOTH weighted
   resolvent sums `∑_{s_j ≤ R - h} C w_j / (R² - s_j²)` and
   `∑_{R + h < s_j ≤ 2 R} 2 C w_j / (s_j² - R²)` are `o(R^(d - 1))` for every fixed `h > 0`.
   Furthermore, Eq. (7.1) is closed under passing to arbitrary subcollections and rescaling
   frequencies by any positive speed `c > 0` (Lemma 7.2 end).

4. **Finite-Dimensional Positive-Form Eigenvalue Markov Inequality (`spectral_markov_subspace`,
   §7 lines 1075–1076 & 1089–1090)**:
   For any nonnegative spectrum `lam : Fin N → ℝ` on an orthonormal basis and threshold `θ > 0`,
   the count `k` of eigenvalues `≥ θ` satisfies `k * θ ≤ ∑ i, lam i`, and on the complementary
   `(N - k)`-dimensional subspace every nonzero vector satisfies `∑ i, lam i * ‖c i‖² < θ * ∑ i, ‖c i‖²`.

5. **Spectral Jensen Heat-Trace Sandwich (`heat_jensen_sandwich`, §7 Lemma 7.2 Eq. 7.3)**:
   Exact pointwise and summed Jensen inequality bounding `∑ e^(-t s_j²) w_j` between
   `(Z_H(t) - Z_{H_+}(t)) / t` and `(Z_{H_-}(t) - Z_H(t)) / t`.

6. **§8 Mixed Elasticity & Navier-Slip Stokes Reduction (`elastic_bulk_energy_identity`,
   `elastic_two_term_law_from_hodge`, `stokes_two_term_law_from_hodge`)**:
   - Exact pointwise identity `2 μ ‖e(G)‖² + ℓ₀ |div G|² - (μ ‖d G‖² + (ℓ₀ + 2 μ) |div G|²) =
     2 μ (P(G) - |div G|²)` (lines 1208–1217);
   - Exact combination of co-closed Hodge two-term laws `C₁^ε(t / c_s) + C₀^ε(t / c_p)` matching
     the exact coefficients in `SpecGate.Weyl.ElasticB` and `SpecGate.Weyl.StokesB`!
-/

noncomputable section

namespace Weyl.AuxBridge.BoundaryFormStability

open Set Filter MeasureTheory Asymptotics Metric BigOperators
open scoped RealInnerProductSpace Topology ComplexConjugate

/-! ## Part 1: Section 7 — Frequency-Sandwich Transfer of Two-Term Weyl Laws -/

section FrequencySandwich

/-- Helper: for every `d ≥ 1` and fixed shift `h : ℝ`,
`(R + h) ^ d - R ^ d - d * h * R ^ (d - 1) = o(R ^ (d - 1))` as `R → ∞`. -/
theorem pow_shift_sub_linear_isLittleO {d : ℕ} (hd : 1 ≤ d) (h : ℝ) :
    (fun R : ℝ => (R + h) ^ d - R ^ d - (d : ℝ) * h * R ^ (d - 1)) =o[atTop]
      (fun R : ℝ => R ^ (d - 1)) := by
  induction d, hd using Nat.le_induction with
  | base =>
    have hzero : (fun R : ℝ => (R + h) ^ 1 - R ^ 1 - ((1 : ℕ) : ℝ) * h * R ^ (1 - 1)) = 0 := by
      ext R; simp
    rw [hzero]
    exact isLittleO_zero _ _
  | succ k hk ih =>
    have hterm1 : (fun R : ℝ => (R + h) * ((R + h) ^ k - R ^ k - (k : ℝ) * h * R ^ (k - 1)))
        =o[atTop] (fun R : ℝ => R ^ k) := by
      have hO : (fun R : ℝ => R + h) =O[atTop] (fun R : ℝ => R) := by
        rw [Asymptotics.isBigO_iff]
        refine ⟨1 + |h|, ?_⟩
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ R)]
        calc |R + h| ≤ |R| + |h| := abs_add_le R h
          _ = R + |h| := by rw [abs_of_nonneg (by linarith)]
          _ ≤ R + |h| * R := by nlinarith [abs_nonneg h]
          _ = (1 + |h|) * R := by ring
      have hmul := hO.mul_isLittleO ih
      refine hmul.congr' (Eventually.of_forall fun _ => rfl) ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R _
      have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
      conv_rhs => rw [hk1, pow_succ']
    have hterm2 : (fun R : ℝ => (k : ℝ) * h ^ 2 * R ^ (k - 1)) =o[atTop] (fun R : ℝ => R ^ k) := by
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [eventually_ge_atTop (max 1 (((k : ℝ) * h ^ 2 + 1) / c))] with R hR
      have hR1 : 1 ≤ R := le_trans (le_max_left _ _) hR
      have hRpos : 0 < R := by linarith
      have hRc : ((k : ℝ) * h ^ 2 + 1) / c ≤ R := le_trans (le_max_right _ _) hR
      have hbound : (k : ℝ) * h ^ 2 ≤ c * R := by
        have hmul := (div_le_iff₀ hc).mp hRc
        linarith
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        abs_of_nonneg (pow_nonneg hRpos.le k)]
      have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
      conv_rhs => rw [hk1, pow_succ']
      calc (k : ℝ) * h ^ 2 * R ^ (k - 1) ≤ (c * R) * R ^ (k - 1) :=
            mul_le_mul_of_nonneg_right hbound (pow_nonneg hRpos.le _)
        _ = c * (R * R ^ (k - 1)) := by ring
    refine (hterm1.add hterm2).congr' (Eventually.of_forall fun R => ?_) (Eventually.of_forall fun _ => rfl)
    have hk1 : R ^ k = R * R ^ (k - 1) := by
      conv_lhs => rw [(Nat.sub_add_cancel hk).symm, pow_succ']
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ', hk1]
    ring

/-- Helper: for every `d ≥ 2` and fixed shift `h : ℝ`,
`(R + h) ^ (d - 1) - R ^ (d - 1) = o(R ^ (d - 1))` as `R → ∞`. -/
theorem pow_pred_shift_isLittleO {d : ℕ} (hd : 2 ≤ d) (h : ℝ) :
    (fun R : ℝ => (R + h) ^ (d - 1) - R ^ (d - 1)) =o[atTop] (fun R : ℝ => R ^ (d - 1)) := by
  have hd1 : 1 ≤ d - 1 := by omega
  have h1 := pow_shift_sub_linear_isLittleO hd1 h
  have hpow : (fun R : ℝ => R ^ (d - 1 - 1)) =o[atTop] (fun R : ℝ => R ^ (d - 1)) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [eventually_ge_atTop (max 1 (1 / c))] with R hR
    have hR1 : 1 ≤ R := le_trans (le_max_left _ _) hR
    have hRpos : 0 < R := by linarith
    have hRc : 1 ≤ c * R := by
      have := (div_le_iff₀ hc).mp (le_trans (le_max_right _ _) hR)
      linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hRpos.le _),
      abs_of_nonneg (pow_nonneg hRpos.le _)]
    have hexp : d - 1 = (d - 1 - 1) + 1 := by omega
    conv_rhs => rw [hexp, pow_succ']
    calc R ^ (d - 1 - 1) = 1 * R ^ (d - 1 - 1) := (one_mul _).symm
      _ ≤ (c * R) * R ^ (d - 1 - 1) := mul_le_mul_of_nonneg_right hRc (pow_nonneg hRpos.le _)
      _ = c * (R * R ^ (d - 1 - 1)) := by ring
  have hsub : (fun R : ℝ => (R + h) ^ (d - 1) - R ^ (d - 1) - ((d - 1 : ℕ) : ℝ) * h * R ^ (d - 1 - 1))
      =o[atTop] (fun R : ℝ => R ^ (d - 1)) :=
    h1.trans_isBigO hpow.isBigO
  have hlin : (fun R : ℝ => ((d - 1 : ℕ) : ℝ) * h * R ^ (d - 1 - 1)) =o[atTop]
      (fun R : ℝ => R ^ (d - 1)) :=
    hpow.const_mul_left _
  refine (hsub.add hlin).congr' (Eventually.of_forall fun R => ?_) (Eventually.of_forall fun _ => rfl)
  ring

/-- Helper: shifting a two-term Weyl law `Law Ω N A₀ A₁` by a fixed `h : ℝ` shifts the remainder
by `A₀ * vol Ω * d * h * R^(d - 1) + o(R^(d - 1))`. -/
theorem law_shift_remainder {d : ℕ} (hd : 2 ≤ d) {Ω : Set (V d)} {N : ℝ → ℝ} {A₀ A₁ : ℝ}
    (hN : Law Ω N A₀ A₁) (h : ℝ) :
    (fun R : ℝ => remainder Ω (fun t => N (t + h)) A₀ A₁ R -
      A₀ * vol Ω * (d : ℝ) * h * R ^ (d - 1)) =o[atTop] (fun R : ℝ => R ^ (d - 1)) := by
  have htend : Tendsto (fun R : ℝ => R + h) atTop atTop :=
    tendsto_atTop_add_const_right atTop h tendsto_id
  have hcomp : (fun R : ℝ => remainder Ω N A₀ A₁ (R + h)) =o[atTop] (fun R : ℝ => (R + h) ^ (d - 1)) :=
    hN.comp_tendsto htend
  have hO : (fun R : ℝ => (R + h) ^ (d - 1)) =O[atTop] (fun R : ℝ => R ^ (d - 1)) := by
    have hdiff := (pow_pred_shift_isLittleO hd h).isBigO
    have hid : (fun R : ℝ => R ^ (d - 1)) =O[atTop] (fun R : ℝ => R ^ (d - 1)) := isBigO_refl _ _
    refine (hdiff.add hid).congr' (Eventually.of_forall fun R => ?_) (Eventually.of_forall fun _ => rfl)
    ring
  have hrem : (fun R : ℝ => remainder Ω N A₀ A₁ (R + h)) =o[atTop] (fun R : ℝ => R ^ (d - 1)) :=
    hcomp.trans_isBigO hO
  have hlead : (fun R : ℝ => A₀ * vol Ω * ((R + h) ^ d - R ^ d - (d : ℝ) * h * R ^ (d - 1)))
      =o[atTop] (fun R : ℝ => R ^ (d - 1)) :=
    (pow_shift_sub_linear_isLittleO (by omega : 1 ≤ d) h).const_mul_left _
  have hsurf : (fun R : ℝ => A₁ * surf Ω * ((R + h) ^ (d - 1) - R ^ (d - 1)))
      =o[atTop] (fun R : ℝ => R ^ (d - 1)) :=
    (pow_pred_shift_isLittleO hd h).const_mul_left _
  refine ((hrem.add hlead).add hsurf).congr' (Eventually.of_forall fun R => ?_)
    (Eventually.of_forall fun _ => rfl)
  unfold remainder
  ring

/-- **Section 7 Frequency-Sandwich Transfer Theorem (lines 1093–1100)**:
Suppose `N` satisfies the two-term Weyl law `Law Ω N A₀ A₁` (`d ≥ 2`), and `Ñ` satisfies for
EVERY fixed frequency shift `h > 0` an asymptotic sandwich
`N (R - h) - ε_h(R) ≤ Ñ R ≤ N (R + h) + ε_h(R)` with `ε_h = o(R ^ (d - 1))`.
Then **`Law Ω Ñ A₀ A₁`** holds with the EXACT SAME two coefficients `A₀, A₁`! -/
theorem law_of_frequency_sandwich {d : ℕ} (hd : 2 ≤ d) {Ω : Set (V d)} {N M : ℝ → ℝ} {A₀ A₁ : ℝ}
    (hN : Law Ω N A₀ A₁)
    (hsand : ∀ h : ℝ, 0 < h → ∃ ε : ℝ → ℝ,
      ε =o[atTop] (fun R : ℝ => R ^ (d - 1)) ∧
      ∀ᶠ R in atTop, N (R - h) - ε R ≤ M R ∧ M R ≤ N (R + h) + ε R) :
    Law Ω M A₀ A₁ := by
  unfold Law
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set K : ℝ := |A₀ * vol Ω| * (d : ℝ)
  have hK0 : 0 ≤ K := by positivity
  let h : ℝ := c / (2 * (K + 1))
  have hh : 0 < h := by positivity
  have hKh : K * h ≤ c / 2 := by
    dsimp only [h]
    have hK1 : 0 < K + 1 := by linarith
    have hle : K ≤ K + 1 := by linarith
    calc K * (c / (2 * (K + 1))) = (K / (K + 1)) * (c / 2) := by field_simp
      _ ≤ 1 * (c / 2) := mul_le_mul_of_nonneg_right ((div_le_one hK1).mpr hle) (by linarith)
      _ = c / 2 := one_mul _
  obtain ⟨ε, hε, hbounds⟩ := hsand h hh
  have hplus := law_shift_remainder hd hN h
  have hminus := law_shift_remainder hd hN (-h)
  have hc6 : 0 < c / 4 := by linarith
  filter_upwards [hbounds,
    (Asymptotics.isLittleO_iff.mp hε) hc6,
    (Asymptotics.isLittleO_iff.mp hplus) hc6,
    (Asymptotics.isLittleO_iff.mp hminus) hc6,
    eventually_ge_atTop (1 : ℝ)] with R hR hεR hpR hmR hR1
  have hRpos : 0 ≤ R ^ (d - 1) := pow_nonneg (by linarith) _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hRpos] at hεR hpR hmR ⊢
  have hsub_eq : R - h = R + (-h) := sub_eq_add_neg R h
  have hupper : remainder Ω M A₀ A₁ R ≤ c * R ^ (d - 1) := by
    have h1 : remainder Ω M A₀ A₁ R ≤ remainder Ω (fun t => N (t + h)) A₀ A₁ R + ε R := by
      unfold remainder; linarith [hR.2]
    have h2 : remainder Ω (fun t => N (t + h)) A₀ A₁ R ≤
        A₀ * vol Ω * (d : ℝ) * h * R ^ (d - 1) + (c / 4) * R ^ (d - 1) := by
      have := (abs_le.mp hpR).2; linarith
    have h3 : A₀ * vol Ω * (d : ℝ) * h ≤ K * h := by
      have := le_abs_self (A₀ * vol Ω)
      dsimp only [K]
      nlinarith [show 0 ≤ (d : ℝ) * h by positivity]
    have h4 : ε R ≤ (c / 4) * R ^ (d - 1) := (abs_le.mp hεR).2
    nlinarith
  have hlower : -(c * R ^ (d - 1)) ≤ remainder Ω M A₀ A₁ R := by
    have h1 : remainder Ω (fun t => N (t + (-h))) A₀ A₁ R - ε R ≤ remainder Ω M A₀ A₁ R := by
      unfold remainder; dsimp only; rw [← hsub_eq]; linarith [hR.1]
    have h2 : A₀ * vol Ω * (d : ℝ) * (-h) * R ^ (d - 1) - (c / 4) * R ^ (d - 1) ≤
        remainder Ω (fun t => N (t + (-h))) A₀ A₁ R := by
      have := (abs_le.mp hmR).1; linarith
    have h3 : -(K * h) ≤ A₀ * vol Ω * (d : ℝ) * (-h) := by
      have := le_abs_self (A₀ * vol Ω)
      dsimp only [K]
      nlinarith [show 0 ≤ (d : ℝ) * h by positivity]
    have h4 : -(c / 4 * R ^ (d - 1)) ≤ -ε R := by
      have := (abs_le.mp hεR).2; linarith
    nlinarith
  exact abs_le.mpr ⟨hlower, hupper⟩

end FrequencySandwich

/-! ## Part 2: Section 7 — Variational `dimensions` Monotonicity & Finite-Codimension Bounds -/

section VariationalDimensions

variable {F : Type} [AddCommGroup F] [Module ℂ F]

/-- Monotonicity of `Weyl.dimensions` under pointwise inequality of quadratic forms `Q₁ ≤ Q₂`
and weakening of admissibility `adm₂ → adm₁`. -/
theorem dimensions_mono {adm₁ adm₂ : F → Prop} {M Q₁ Q₂ : F → ℝ} {c : Cut} {E : ℝ}
    (hadm : ∀ v, adm₂ v → adm₁ v)
    (hQ : ∀ v, adm₂ v → Q₁ v ≤ Q₂ v) :
    dimensions adm₂ M Q₂ c E ⊆ dimensions adm₁ M Q₁ c E := by
  rintro n ⟨u, hu⟩
  refine ⟨u, fun z hz => ?_⟩
  obtain ⟨ha, hM, htest⟩ := hu z hz
  refine ⟨hadm _ ha, hM, ?_⟩
  cases c with
  | closed => exact (hQ _ ha).trans htest
  | strict => exact (hQ _ ha).trans_lt htest

/-- **Finite-Codimension Upper Bound on `Weyl.dimensions` (§7 Lemma 7.1 upper bound)**:
If `L : F →ₗ[ℂ] (Fin k → ℂ)` is a linear map into `ℂ^k` such that every admissible vector
`v ∈ ker L` with `0 < M v` satisfies `¬ c.test (Q v) (E * M v)`, then EVERY
`n ∈ dimensions adm M Q c E` satisfies **`n ≤ k`**!
(Because any `n > k` vectors have a nontrivial linear combination in `ker L`!) -/
theorem dimensions_le_of_codim_kernel {adm : F → Prop} {M Q : F → ℝ} {c : Cut} {E : ℝ} {k : ℕ}
    (L : F →ₗ[ℂ] (Fin k → ℂ))
    (hker : ∀ v, adm v → 0 < M v → L v = 0 → ¬ c.test (Q v) (E * M v)) :
    ∀ n ∈ dimensions adm M Q c E, n ≤ k := by
  rintro n ⟨u, hu⟩
  by_contra! hgt
  -- Define `Φ : (Fin n → ℂ) →ₗ[ℂ] (Fin k → ℂ)` by `Φ z = L (∑ i, z i • u i)`.
  let Φ : (Fin n → ℂ) →ₗ[ℂ] (Fin k → ℂ) :=
    { toFun := fun z => L (∑ i, z i • u i)
      map_add' := fun z₁ z₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add]
      map_smul' := fun a z => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, map_smul, RingHom.id_apply] }
  have hfin : Module.finrank ℂ (Fin k → ℂ) < Module.finrank ℂ (Fin n → ℂ) := by
    simp [hgt]
  have hnotinj : ¬ Function.Injective Φ := fun hinj =>
    (LinearMap.finrank_le_finrank_of_injective hinj).not_gt hfin
  rw [injective_iff_map_eq_zero] at hnotinj
  push Not at hnotinj
  obtain ⟨z, hΦz, hz⟩ := hnotinj
  obtain ⟨ha, hM, htest⟩ := hu z hz
  exact hker _ ha hM hΦz htest

/-- **Finite-Codimension Lower Bound on `Weyl.dimensions` (§7 Lemma 7.1 lower bound)**:
Suppose `u : Fin m → F` spans an `m`-dimensional admissible subspace (all nontrivial linear
combinations are admissible with `0 < M`), and `L : F →ₗ[ℂ] (Fin k → ℂ)` cuts out a subspace
of codimension at most `k` on which every nontrivial linear combination satisfies
`c.test (Q v) (E * M v)`. Then **`m - k ∈ dimensions adm M Q c E`**! -/
theorem dimensions_sub_mem_of_codim_kernel {adm : F → Prop} {M Q : F → ℝ} {c : Cut} {E : ℝ}
    {m k : ℕ} (u : Fin m → F) (L : F →ₗ[ℂ] (Fin k → ℂ))
    (hgood : ∀ z : Fin m → ℂ, z ≠ 0 → L (∑ i, z i • u i) = 0 →
      let v := ∑ i, z i • u i
      adm v ∧ 0 < M v ∧ c.test (Q v) (E * M v)) :
    m - k ∈ dimensions adm M Q c E := by
  let Φ : (Fin m → ℂ) →ₗ[ℂ] (Fin k → ℂ) :=
    { toFun := fun z => L (∑ i, z i • u i)
      map_add' := fun z₁ z₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add]
      map_smul' := fun a z => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, map_smul, RingHom.id_apply] }
  have hrk := LinearMap.finrank_range_add_finrank_ker Φ
  have hrng : Module.finrank ℂ (LinearMap.range Φ) ≤ k := by
    calc Module.finrank ℂ (LinearMap.range Φ) ≤ Module.finrank ℂ (Fin k → ℂ) :=
          Submodule.finrank_le _
      _ = k := by simp
  have hdom : Module.finrank ℂ (Fin m → ℂ) = m := by simp
  have hker_dim : m - k ≤ Module.finrank ℂ (LinearMap.ker Φ) := by omega
  let b := Module.finBasis ℂ (LinearMap.ker Φ)
  have hb_card : m - k ≤ Module.finrank ℂ (LinearMap.ker Φ) := hker_dim
  let idx : Fin (m - k) → Fin (Module.finrank ℂ (LinearMap.ker Φ)) :=
    fun j => ⟨j.val, lt_of_lt_of_le j.isLt hb_card⟩
  refine ⟨fun j => ∑ i, (b (idx j)).val i • u i, fun w hw => ?_⟩
  let z : Fin m → ℂ := ∑ j, w j • (b (idx j)).val
  have hcomb : ∑ j : Fin (m - k), w j • (∑ i : Fin m, (b (idx j)).val i • u i) =
      ∑ i : Fin m, z i • u i := by
    simp only [z, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, mul_smul,
      Finset.smul_sum]
    exact Finset.sum_comm
  have hz_ker : z ∈ LinearMap.ker Φ := by
    have hmem : (∑ j : Fin (m - k), w j • b (idx j) : LinearMap.ker Φ).val = z := by
      simp [z]
    rw [← hmem]
    exact (∑ j : Fin (m - k), w j • b (idx j)).property
  have hz_ne : z ≠ 0 := by
    intro hz0
    have hsub0 : (∑ j : Fin (m - k), w j • b (idx j) : LinearMap.ker Φ) = 0 := by
      ext i
      simpa [z] using congrFun hz0 i
    have hind : LinearIndependent ℂ (fun j : Fin (m - k) => b (idx j)) := by
      refine b.linearIndependent.comp idx ?_
      intro a₁ a₂ heq
      ext
      simpa [idx] using congrArg Fin.val heq
    have hw0 := Fintype.linearIndependent_iff.mp hind w hsub0
    exact hw (funext hw0)
  rw [hcomb]
  exact hgood z hz_ne hz_ker

end VariationalDimensions

/-! ## Part 3: Section 7 — Trace-Window Resolvent Sums & Spectral Markov Inequality -/

section TraceWindow

/-- **Section 7 Eq. (7.1) Boundary Trace Distribution Hypothesis**:
Nonnegative frequencies `s j → ∞` and boundary trace weights `w j ≥ 0` satisfying
`∑_{s_j ≤ R} w_j = O(R^d)` and `lim_{δ↓0} limsup_{R→∞} R^(-d) ∑_{|s_j - R| ≤ δ R} w_j = 0`. -/
structure HasTraceWindow (d : ℕ) (s w : ℕ → ℝ) : Prop where
  s_nonneg : ∀ j, 0 ≤ s j
  w_nonneg : ∀ j, 0 ≤ w j
  s_tendsto : Tendsto s atTop atTop
  global_bound : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ R : ℝ, 1 ≤ R →
    (∑' j, if s j ≤ R then w j else 0) ≤ C₀ * R ^ d
  shell_small : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ R in atTop,
    (∑' j, if |s j - R| ≤ δ * R then w j else 0) ≤ ε * R ^ d

theorem HasTraceWindow.finite_le {d : ℕ} {s w : ℕ → ℝ} (H : HasTraceWindow d s w) (R : ℝ) :
    {j : ℕ | s j ≤ R}.Finite := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (H.s_tendsto.eventually (eventually_gt_atTop R))
  exact (Set.finite_Iio N).subset fun j hj => lt_of_not_ge fun hge => (hN j hge).not_ge hj

theorem HasTraceWindow.summable_of_le {d : ℕ} {s w : ℕ → ℝ} (H : HasTraceWindow d s w)
    (R : ℝ) (f : ℕ → ℝ) (hsupp : ∀ j, R < s j → f j = 0) :
    Summable f := by
  refine summable_of_ne_finset_zero (s := (H.finite_le R).toFinset) fun j hj => ?_
  apply hsupp
  by_contra! hle
  exact hj ((H.finite_le R).mem_toFinset.mpr hle)

/-- **Section 7 Lemma 7.1 Lower Resolvent Trace Bound (Eq. 7.2, lines 1070–1075)**:
Under `HasTraceWindow d s w`, for every fixed `h > 0` and `C ≥ 0`:
`(fun R => ∑' j, if s j ≤ R - h then C * w j / (R² - s j ^ 2) else 0) =o[atTop] (fun R => R ^ (d - 1))`. -/
theorem trace_window_lower_littleO {d : ℕ} (hd : 2 ≤ d) {s w : ℕ → ℝ}
    (H : HasTraceWindow d s w) {h C : ℝ} (hh : 0 < h) (hC : 0 ≤ C) :
    (fun R : ℝ => ∑' j, if s j ≤ R - h then C * w j / (R ^ 2 - s j ^ 2) else 0)
      =o[atTop] (fun R : ℝ => R ^ (d - 1)) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨C₀, hC₀, hglob⟩ := H.global_bound
  let ε₁ : ℝ := ε * h / (2 * (C + 1))
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨δ, hδ, hshell⟩ := H.shell_small ε₁ hε₁
  let δ' : ℝ := min δ (1 / 2)
  have hδ' : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'_le : δ' ≤ δ := min_le_left _ _
  have hδ'_half : δ' ≤ 1 / 2 := min_le_right _ _
  -- For `R` large, bulk term `≤ C * C₀ * R^(d - 2) / δ' ≤ (ε / 2) * R^(d - 1)` and shell term `≤ (ε / 2) * R^(d - 1)`.
  let R₀ : ℝ := max (max 1 (h + 1)) (2 * (C * C₀ + 1) / (ε * δ'))
  filter_upwards [hshell, eventually_ge_atTop R₀] with R hsh hR
  have hR1 : 1 ≤ R := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR
  have hRh : h + 1 ≤ R := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR
  have hRbulk : 2 * (C * C₀ + 1) / (ε * δ') ≤ R := le_trans (le_max_right _ _) hR
  have hRpos : 0 < R := by linarith
  let f : ℕ → ℝ := fun j => if s j ≤ R - h then C * w j / (R ^ 2 - s j ^ 2) else 0
  let g₁ : ℕ → ℝ := fun j => if s j ≤ R then (C / (δ' * R ^ 2)) * w j else 0
  let g₂ : ℕ → ℝ := fun j => if |s j - R| ≤ δ * R then (C / (h * R)) * w j else 0
  have hf_nonneg : ∀ j, 0 ≤ f j := by
    intro j
    dsimp only [f]
    split_ifs with hj
    · have hdenom : 0 < R ^ 2 - s j ^ 2 := by
        have hs0 := H.s_nonneg j
        nlinarith
      exact div_nonneg (mul_nonneg hC (H.w_nonneg j)) hdenom.le
    · exact le_rfl
  have hfg : ∀ j, f j ≤ g₁ j + g₂ j := by
    intro j
    dsimp only [f, g₁, g₂]
    split_ifs with h1 h2 h3
    · -- Both `s j ≤ R` and `|s j - R| ≤ δ R`; bound by `g₂ j` alone
      have hg1 : 0 ≤ C / (δ' * R ^ 2) * w j := by positivity [H.w_nonneg j]
      have hdenom : h * R ≤ R ^ 2 - s j ^ 2 := by
        have hs0 := H.s_nonneg j
        nlinarith
      have hle : C * w j / (R ^ 2 - s j ^ 2) ≤ C / (h * R) * w j := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_left (mul_nonneg hC (H.w_nonneg j)) (by positivity) hdenom
      linarith
    · -- `s j ≤ R - h`, `s j ≤ R`, `¬ |s j - R| ≤ δ R` → `s j < (1 - δ) R ≤ (1 - δ') R`, bound by `g₁ j`!
      rw [add_zero]
      have hnot : δ * R < |s j - R| := not_le.mp h3
      have hdiff : R - s j = |s j - R| := by
        rw [abs_of_nonpos (by linarith : s j - R ≤ 0)]; ring
      have hs_lt : s j ≤ (1 - δ') * R := by nlinarith
      have hdenom : δ' * R ^ 2 ≤ R ^ 2 - s j ^ 2 := by
        have hs0 := H.s_nonneg j
        nlinarith
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (mul_nonneg hC (H.w_nonneg j)) (by positivity) hdenom
    · exfalso; linarith
    · exfalso; linarith
    · positivity [H.w_nonneg j]
    · positivity [H.w_nonneg j]
    · positivity [H.w_nonneg j]
    · linarith
  have hf_sum : Summable f := H.summable_of_le (R - h) f (fun j hj => by simp [f, hj.not_ge])
  have hg1_sum : Summable g₁ := H.summable_of_le R g₁ (fun j hj => by simp [g₁, hj.not_ge])
  have hg2_sum : Summable g₂ := H.summable_of_le ((1 + δ) * R) g₂ (fun j hj => by
    have : ¬ |s j - R| ≤ δ * R := by
      rw [abs_of_nonneg (by nlinarith : 0 ≤ s j - R)]; nlinarith
    simp [g₂, this])
  have hsum_le : (∑' j, f j) ≤ (∑' j, g₁ j) + (∑' j, g₂ j) := by
    rw [← hg1_sum.tsum_add hg2_sum]
    exact hf_sum.tsum_le_tsum hfg (hg1_sum.add hg2_sum)
  have hg1_eq : (∑' j, g₁ j) = (C / (δ' * R ^ 2)) * (∑' j, if s j ≤ R then w j else 0) := by
    rw [← tsum_mul_left]
    congr 1; ext j; dsimp only [g₁]; split_ifs <;> ring
  have hg2_eq : (∑' j, g₂ j) = (C / (h * R)) * (∑' j, if |s j - R| ≤ δ * R then w j else 0) := by
    rw [← tsum_mul_left]
    congr 1; ext j; dsimp only [g₂]; split_ifs <;> ring
  have hb1 : (∑' j, g₁ j) ≤ (ε / 2) * R ^ (d - 1) := by
    rw [hg1_eq]
    have hgl := hglob R hR1
    have hmul1 : (C / (δ' * R ^ 2)) * (∑' j, if s j ≤ R then w j else 0) ≤
        (C / (δ' * R ^ 2)) * (C₀ * R ^ d) :=
      mul_le_mul_of_nonneg_left hgl (by positivity)
    refine hmul1.trans ?_
    have hR2 : 0 < δ' * R ^ 2 := by positivity
    have hεR : 2 * (C * C₀) ≤ ε * δ' * R := by
      have := (div_le_iff₀ (by positivity : 0 < ε * δ')).mp hRbulk
      linarith
    have hexp : R ^ d = R * R ^ (d - 1) := by
      conv_lhs => rw [(Nat.sub_add_cancel (by omega : 1 ≤ d)).symm, pow_succ']
    rw [div_mul_eq_mul_div, div_le_iff₀ hR2]
    calc C * (C₀ * R ^ d) = (C * C₀) * R * R ^ (d - 1) := by rw [hexp]; ring
      _ ≤ (ε * δ' * R / 2) * R * R ^ (d - 1) := by
            have : C * C₀ ≤ ε * δ' * R / 2 := by linarith
            gcongr
      _ = ε / 2 * R ^ (d - 1) * (δ' * R ^ 2) := by ring
  have hb2 : (∑' j, g₂ j) ≤ (ε / 2) * R ^ (d - 1) := by
    rw [hg2_eq]
    have hmul2 : (C / (h * R)) * (∑' j, if |s j - R| ≤ δ * R then w j else 0) ≤
        (C / (h * R)) * (ε₁ * R ^ d) :=
      mul_le_mul_of_nonneg_left hsh (by positivity)
    refine hmul2.trans ?_
    have hC1 : C / (C + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hexp : R ^ d = R * R ^ (d - 1) := by
      conv_lhs => rw [(Nat.sub_add_cancel (by omega : 1 ≤ d)).symm, pow_succ']
    have hhR : 0 < h * R := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hhR]
    calc C * (ε₁ * R ^ d) = (C * (ε * h / (2 * (C + 1)))) * (R * R ^ (d - 1)) := by
            rw [hexp]; dsimp only [ε₁]; ring
      _ = (C / (C + 1)) * (ε / 2 * R ^ (d - 1) * (h * R)) := by field_simp
      _ ≤ 1 * (ε / 2 * R ^ (d - 1) * (h * R)) :=
            mul_le_mul_of_nonneg_right hC1 (by positivity)
      _ = ε / 2 * R ^ (d - 1) * (h * R) := one_mul _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg hf_nonneg),
    abs_of_nonneg (pow_nonneg hRpos.le _)]
  change (∑' j, f j) ≤ ε * R ^ (d - 1)
  linarith

/-- **Section 7 Lemma 7.1 Upper Resolvent Trace Bound (line 1088)**:
Under `HasTraceWindow d s w`, for every fixed `h > 0` and `C ≥ 0`:
`(fun R => ∑' j, if R + h < s j ∧ s j ≤ 2 * R then 2 * C * w j / (s j ^ 2 - R²) else 0)
  =o[atTop] (fun R => R ^ (d - 1))`. -/
theorem trace_window_upper_littleO {d : ℕ} (hd : 2 ≤ d) {s w : ℕ → ℝ}
    (H : HasTraceWindow d s w) {h C : ℝ} (hh : 0 < h) (hC : 0 ≤ C) :
    (fun R : ℝ => ∑' j, if R + h < s j ∧ s j ≤ 2 * R then 2 * C * w j / (s j ^ 2 - R ^ 2) else 0)
      =o[atTop] (fun R : ℝ => R ^ (d - 1)) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨C₀, hC₀, hglob⟩ := H.global_bound
  let ε₁ : ℝ := ε * h / (4 * (C + 1))
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨δ, hδ, hshell⟩ := H.shell_small ε₁ hε₁
  let R₀ : ℝ := max 1 (2 * (2 * C * C₀ * (2 : ℝ) ^ d + 1) / (ε * δ))
  filter_upwards [hshell, eventually_ge_atTop R₀] with R hsh hR
  have hR1 : 1 ≤ R := le_trans (le_max_left _ _) hR
  have hRbulk : 2 * (2 * C * C₀ * (2 : ℝ) ^ d + 1) / (ε * δ) ≤ R := le_trans (le_max_right _ _) hR
  have hRpos : 0 < R := by linarith
  let f : ℕ → ℝ := fun j => if R + h < s j ∧ s j ≤ 2 * R then 2 * C * w j / (s j ^ 2 - R ^ 2) else 0
  let g₁ : ℕ → ℝ := fun j => if s j ≤ 2 * R then (2 * C / (δ * R ^ 2)) * w j else 0
  let g₂ : ℕ → ℝ := fun j => if |s j - R| ≤ δ * R then (2 * C / (h * R)) * w j else 0
  have hf_nonneg : ∀ j, 0 ≤ f j := by
    intro j; dsimp only [f]
    split_ifs with hj
    · have hdenom : 0 < s j ^ 2 - R ^ 2 := by nlinarith [hj.1]
      exact div_nonneg (by positivity [H.w_nonneg j]) hdenom.le
    · exact le_rfl
  have hfg : ∀ j, f j ≤ g₁ j + g₂ j := by
    intro j; dsimp only [f, g₁, g₂]
    split_ifs with h1 h2 h3
    · have hg1 : 0 ≤ 2 * C / (δ * R ^ 2) * w j := by positivity [H.w_nonneg j]
      have hdenom : h * R ≤ s j ^ 2 - R ^ 2 := by nlinarith [h1.1]
      have hle : 2 * C * w j / (s j ^ 2 - R ^ 2) ≤ 2 * C / (h * R) * w j := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_left (by positivity [H.w_nonneg j]) (by positivity) hdenom
      linarith
    · rw [add_zero]
      have hnot : δ * R < |s j - R| := not_le.mp h3
      have hdiff : s j - R = |s j - R| := (abs_of_nonneg (by linarith [h1.1])).symm
      have hdenom : δ * R ^ 2 ≤ s j ^ 2 - R ^ 2 := by nlinarith [h1.1]
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (by positivity [H.w_nonneg j]) (by positivity) hdenom
    · exact absurd h1.2 h2
    · exact absurd h1.2 h2
    · positivity [H.w_nonneg j]
    · positivity [H.w_nonneg j]
    · positivity [H.w_nonneg j]
    · linarith
  have hf_sum : Summable f := H.summable_of_le (2 * R) f (fun j hj => by simp [f, hj.not_ge])
  have hg1_sum : Summable g₁ := H.summable_of_le (2 * R) g₁ (fun j hj => by simp [g₁, hj.not_ge])
  have hg2_sum : Summable g₂ := H.summable_of_le ((1 + δ) * R) g₂ (fun j hj => by
    have : ¬ |s j - R| ≤ δ * R := by
      rw [abs_of_nonneg (by nlinarith : 0 ≤ s j - R)]; nlinarith
    simp [g₂, this])
  have hsum_le : (∑' j, f j) ≤ (∑' j, g₁ j) + (∑' j, g₂ j) := by
    rw [← hg1_sum.tsum_add hg2_sum]
    exact hf_sum.tsum_le_tsum hfg (hg1_sum.add hg2_sum)
  have hg1_eq : (∑' j, g₁ j) = (2 * C / (δ * R ^ 2)) * (∑' j, if s j ≤ 2 * R then w j else 0) := by
    rw [← tsum_mul_left]; congr 1; ext j; dsimp only [g₁]; split_ifs <;> ring
  have hg2_eq : (∑' j, g₂ j) = (2 * C / (h * R)) * (∑' j, if |s j - R| ≤ δ * R then w j else 0) := by
    rw [← tsum_mul_left]; congr 1; ext j; dsimp only [g₂]; split_ifs <;> ring
  have hb1 : (∑' j, g₁ j) ≤ (ε / 2) * R ^ (d - 1) := by
    rw [hg1_eq]
    have hgl := hglob (2 * R) (by linarith)
    have hmul1 : (2 * C / (δ * R ^ 2)) * (∑' j, if s j ≤ 2 * R then w j else 0) ≤
        (2 * C / (δ * R ^ 2)) * (C₀ * (2 * R) ^ d) :=
      mul_le_mul_of_nonneg_left hgl (by positivity)
    refine hmul1.trans ?_
    have hR2 : 0 < δ * R ^ 2 := by positivity
    have hεR : 2 * (2 * C * C₀ * (2 : ℝ) ^ d) ≤ ε * δ * R := by
      have := (div_le_iff₀ (by positivity : 0 < ε * δ)).mp hRbulk
      linarith
    have hexp : R ^ d = R * R ^ (d - 1) := by
      conv_lhs => rw [(Nat.sub_add_cancel (by omega : 1 ≤ d)).symm, pow_succ']
    rw [div_mul_eq_mul_div, div_le_iff₀ hR2, mul_pow]
    calc 2 * C * (C₀ * (2 ^ d * R ^ d)) = (2 * C * C₀ * 2 ^ d) * R * R ^ (d - 1) := by rw [hexp]; ring
      _ ≤ (ε * δ * R / 2) * R * R ^ (d - 1) := by
            have : 2 * C * C₀ * 2 ^ d ≤ ε * δ * R / 2 := by linarith
            gcongr
      _ = ε / 2 * R ^ (d - 1) * (δ * R ^ 2) := by ring
  have hb2 : (∑' j, g₂ j) ≤ (ε / 2) * R ^ (d - 1) := by
    rw [hg2_eq]
    have hmul2 : (2 * C / (h * R)) * (∑' j, if |s j - R| ≤ δ * R then w j else 0) ≤
        (2 * C / (h * R)) * (ε₁ * R ^ d) :=
      mul_le_mul_of_nonneg_left hsh (by positivity)
    refine hmul2.trans ?_
    have hC1 : C / (C + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hexp : R ^ d = R * R ^ (d - 1) := by
      conv_lhs => rw [(Nat.sub_add_cancel (by omega : 1 ≤ d)).symm, pow_succ']
    have hhR : 0 < h * R := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hhR]
    calc 2 * C * (ε₁ * R ^ d) = (C / (C + 1)) * (ε / 2 * R ^ (d - 1) * (h * R)) := by
            rw [hexp]; dsimp only [ε₁]; field_simp; ring
      _ ≤ 1 * (ε / 2 * R ^ (d - 1) * (h * R)) :=
            mul_le_mul_of_nonneg_right hC1 (by positivity)
      _ = ε / 2 * R ^ (d - 1) * (h * R) := one_mul _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg hf_nonneg),
    abs_of_nonneg (pow_nonneg hRpos.le _)]
  change (∑' j, f j) ≤ ε * R ^ (d - 1)
  linarith

/-- **Section 7 Lemma 7.2 Subcollection Closure (line 1147)**:
Passing to ANY subcollection `I : Set ℕ` of modes preserves `HasTraceWindow`. -/
theorem trace_window_subcollection {d : ℕ} {s w : ℕ → ℝ} (H : HasTraceWindow d s w)
    (I : Set ℕ) [DecidablePred (· ∈ I)] :
    HasTraceWindow d s (fun j => if j ∈ I then w j else 0) where
  s_nonneg := H.s_nonneg
  w_nonneg := fun j => by split_ifs; exact H.w_nonneg j; exact le_rfl
  s_tendsto := H.s_tendsto
  global_bound := by
    obtain ⟨C₀, hC₀, hglob⟩ := H.global_bound
    refine ⟨C₀, hC₀, fun R hR => (Summable.tsum_le_tsum ?_ ?_ ?_).trans (hglob R hR)⟩
    · intro j; split_ifs <;> linarith [H.w_nonneg j]
    · exact H.summable_of_le R _ (fun j hj => by simp [hj.not_ge])
    · exact H.summable_of_le R _ (fun j hj => by simp [hj.not_ge])
  shell_small := by
    intro ε hε
    obtain ⟨δ, hδ, hsh⟩ := H.shell_small ε hε
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [hsh, eventually_ge_atTop (1 : ℝ)] with R hR _
    refine (Summable.tsum_le_tsum ?_ ?_ ?_).trans hR
    · intro j; split_ifs <;> linarith [H.w_nonneg j]
    · exact H.summable_of_le ((1 + δ) * R) _ (fun j hj => by
        have : ¬ |s j - R| ≤ δ * R := by
          rw [abs_of_nonneg (by nlinarith : 0 ≤ s j - R)]; nlinarith
        simp [this])
    · exact H.summable_of_le ((1 + δ) * R) _ (fun j hj => by
        have : ¬ |s j - R| ≤ δ * R := by
          rw [abs_of_nonneg (by nlinarith : 0 ≤ s j - R)]; nlinarith
        simp [this])

/-- **Section 7 Lemma 7.2 Speed-Rescaling Closure (line 1148)**:
Rescaling frequencies by ANY positive speed `c > 0` (`s_j ↦ c * s_j`) preserves `HasTraceWindow`! -/
theorem trace_window_rescale {d : ℕ} {s w : ℕ → ℝ} (H : HasTraceWindow d s w)
    {c : ℝ} (hc : 0 < c) :
    HasTraceWindow d (fun j => c * s j) w where
  s_nonneg := fun j => mul_nonneg hc.le (H.s_nonneg j)
  w_nonneg := H.w_nonneg
  s_tendsto := Tendsto.const_mul_atTop hc H.s_tendsto
  global_bound := by
    obtain ⟨C₀, hC₀, hglob⟩ := H.global_bound
    refine ⟨C₀ * (max 1 c⁻¹) ^ d, by positivity, fun R hR => ?_⟩
    have hR' : 1 ≤ max 1 (R / c) := le_max_left _ _
    have hle : (∑' j, if c * s j ≤ R then w j else 0) ≤
        ∑' j, if s j ≤ max 1 (R / c) then w j else 0 := by
      refine Summable.tsum_le_tsum ?_ ?_ ?_
      · intro j
        by_cases h1 : c * s j ≤ R
        · have h2 : s j ≤ max 1 (R / c) := le_trans ((le_div_iff₀' hc).mpr h1) (le_max_right _ _)
          simp [h1, h2]
        · simp only [h1, ite_false]; split_ifs; exact H.w_nonneg j; exact le_rfl
      · exact H.summable_of_le (R / c) _ (fun j hj => by
          have : ¬ c * s j ≤ R := not_le.mpr ((div_lt_iff₀' hc).mp hj)
          simp [this])
      · exact H.summable_of_le (max 1 (R / c)) _ (fun j hj => by simp [hj.not_ge])
    refine (hle.trans (hglob _ hR')).trans ?_
    have hmax : max 1 (R / c) ≤ max 1 c⁻¹ * R := by
      apply max_le
      · calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
          _ ≤ max 1 c⁻¹ * R := mul_le_mul (le_max_left _ _) hR zero_le_one (by positivity)
      · rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
    calc C₀ * (max 1 (R / c)) ^ d ≤ C₀ * (max 1 c⁻¹ * R) ^ d := by gcongr
      _ = C₀ * max 1 c⁻¹ ^ d * R ^ d := by rw [mul_pow]; ring
  shell_small := by
    intro ε hε
    obtain ⟨δ, hδ, hsh⟩ := H.shell_small (ε * c ^ d) (by positivity)
    refine ⟨δ, hδ, ?_⟩
    have htend : Tendsto (fun R : ℝ => R / c) atTop atTop :=
      Tendsto.atTop_div_const hc tendsto_id
    filter_upwards [htend.eventually hsh] with R hR
    have heq : (∑' j, if |c * s j - R| ≤ δ * R then w j else 0) =
        ∑' j, if |s j - R / c| ≤ δ * (R / c) then w j else 0 := by
      congr 1; ext j
      have hiff : |c * s j - R| ≤ δ * R ↔ |s j - R / c| ≤ δ * (R / c) := by
        have h1 : c * s j - R = c * (s j - R / c) := by field_simp
        rw [h1, abs_mul, abs_of_pos hc]
        constructor
        · intro hle
          rw [mul_div_assoc', le_div_iff₀' hc]
          linarith
        · intro hle
          have := (le_div_iff₀' hc).mp (by rwa [← mul_div_assoc'] : |s j - R / c| ≤ δ * R / c)
          linarith
      simp [hiff]
    rw [heq]
    refine hR.trans (le_of_eq ?_)
    rw [div_pow]
    field_simp

/-- **Section 7 Spectral Markov Inequality (lines 1075–1076 & 1089–1090)**:
Given nonnegative eigenvalues `lam : Fin N → ℝ` (`0 ≤ lam i`) and threshold `θ > 0`, let
`bad = Finset.univ.filter (fun i => θ ≤ lam i)` be the high-eigenvalue indices. Then:
1. `(bad.card : ℝ) * θ ≤ ∑ i, lam i` (dimension cost bounded by trace / θ);
2. For EVERY coefficient vector `z : Fin N → ℂ` supported outside `bad` (`∀ i ∈ bad, z i = 0`)
   with `z ≠ 0`:
   **`∑ i, lam i * ‖z i‖ ^ 2 < θ * ∑ i, ‖z i‖ ^ 2`**! -/
theorem spectral_markov_subspace {N : ℕ} {lam : Fin N → ℝ} (hnonneg : ∀ i, 0 ≤ lam i)
    (θ : ℝ) :
    let bad : Finset (Fin N) := Finset.univ.filter (fun i => θ ≤ lam i)
    ((bad.card : ℝ) * θ ≤ ∑ i, lam i) ∧
    (∀ z : Fin N → ℂ, z ≠ 0 → (∀ i ∈ bad, z i = 0) →
      ∑ i, lam i * ‖z i‖ ^ 2 < θ * ∑ i, ‖z i‖ ^ 2) := by
  intro bad
  constructor
  · calc (bad.card : ℝ) * θ = ∑ _i ∈ bad, θ := by simp
      _ ≤ ∑ i ∈ bad, lam i := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
      _ ≤ ∑ i ∈ Finset.univ, lam i :=
            Finset.sum_le_univ_sum_of_nonneg hnonneg
  · intro z hz hsupp
    rw [Finset.mul_sum]
    have hle : ∀ i ∈ (Finset.univ : Finset (Fin N)), lam i * ‖z i‖ ^ 2 ≤ θ * ‖z i‖ ^ 2 := by
      intro i _
      by_cases hbad : i ∈ bad
      · rw [hsupp i hbad]; simp
      · have hlt : lam i < θ := not_le.mp fun h => hbad (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        exact mul_le_mul_of_nonneg_right hlt.le (sq_nonneg _)
    have hex : ∃ i ∈ (Finset.univ : Finset (Fin N)), lam i * ‖z i‖ ^ 2 < θ * ‖z i‖ ^ 2 := by
      have : ∃ i, z i ≠ 0 := by
        by_contra! hall; exact hz (funext hall)
      obtain ⟨i, hi⟩ := this
      refine ⟨i, Finset.mem_univ i, ?_⟩
      have hnot : i ∉ bad := fun h => hi (hsupp i h)
      have hlt : lam i < θ := not_le.mp fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      exact mul_lt_mul_of_pos_right hlt (sq_pos_of_pos (norm_pos_iff.mpr hi))
    exact Finset.sum_lt_sum hle hex

/-- **Section 7 Lemma 7.2 Spectral Jensen Heat-Trace Sandwich (Eq. 7.3, lines 1121–1128)**:
For every `t > 0` and nonnegative `s_j, w_j`:
1. Pointwise: `(e^(-t s_j²) - e^(-t (s_j² + w_j))) / t ≤ e^(-t s_j²) w_j ≤ (e^(-t (s_j² - w_j)) - e^(-t s_j²)) / t`;
2. Summed (assuming summability of the three heat traces):
   `(Z_H(t) - Z_{H_+}(t)) / t ≤ ∑' j, e^(-t s_j²) w_j ≤ (Z_{H_-}(t) - Z_H(t)) / t`! -/
theorem heat_jensen_sandwich {t : ℝ} (ht : 0 < t) (s w : ℕ → ℝ) :
    (∀ j, (Real.exp (-t * s j ^ 2) - Real.exp (-t * (s j ^ 2 + w j))) / t ≤
        Real.exp (-t * s j ^ 2) * w j ∧
      Real.exp (-t * s j ^ 2) * w j ≤
        (Real.exp (-t * (s j ^ 2 - w j)) - Real.exp (-t * s j ^ 2)) / t) ∧
    (Summable (fun j => Real.exp (-t * s j ^ 2)) →
     Summable (fun j => Real.exp (-t * (s j ^ 2 + w j))) →
     Summable (fun j => Real.exp (-t * (s j ^ 2 - w j))) →
     Summable (fun j => Real.exp (-t * s j ^ 2) * w j) →
      ((∑' j, Real.exp (-t * s j ^ 2)) - (∑' j, Real.exp (-t * (s j ^ 2 + w j)))) / t ≤
        (∑' j, Real.exp (-t * s j ^ 2) * w j) ∧
      (∑' j, Real.exp (-t * s j ^ 2) * w j) ≤
        ((∑' j, Real.exp (-t * (s j ^ 2 - w j))) - (∑' j, Real.exp (-t * s j ^ 2))) / t) := by
  have hpt : ∀ j,
      (Real.exp (-t * s j ^ 2) - Real.exp (-t * (s j ^ 2 + w j))) / t ≤
        Real.exp (-t * s j ^ 2) * w j ∧
      Real.exp (-t * s j ^ 2) * w j ≤
        (Real.exp (-t * (s j ^ 2 - w j)) - Real.exp (-t * s j ^ 2)) / t := by
    intro j
    have hexp_pos : 0 < Real.exp (-t * s j ^ 2) := Real.exp_pos _
    have hplus : Real.exp (-t * (s j ^ 2 + w j)) = Real.exp (-t * s j ^ 2) * Real.exp (-t * w j) := by
      rw [← Real.exp_add]; congr 1; ring
    have hminus : Real.exp (-t * (s j ^ 2 - w j)) = Real.exp (-t * s j ^ 2) * Real.exp (t * w j) := by
      rw [← Real.exp_add]; congr 1; ring
    have h1 : 1 - t * w j ≤ Real.exp (-t * w j) := by
      have := Real.add_one_le_exp (-t * w j); linarith
    have h2 : 1 + t * w j ≤ Real.exp (t * w j) := by
      have := Real.add_one_le_exp (t * w j); linarith
    constructor
    · rw [div_le_iff₀ ht, hplus]
      nlinarith
    · rw [le_div_iff₀ ht, hminus]
      nlinarith
  refine ⟨hpt, fun hH hP hM hW => ?_⟩
  constructor
  · rw [← hH.tsum_sub hP, ← tsum_div_const]
    exact ((hH.sub hP).div_const t).tsum_le_tsum (fun j => (hpt j).1) hW
  · rw [← hM.tsum_sub hH, ← tsum_div_const]
    exact hW.tsum_le_tsum (fun j => (hpt j).2) ((hM.sub hH).div_const t)

end TraceWindow

/-! ## Part 4: Section 8 — Mixed Elasticity & Navier-Slip Stokes Reductions -/

section ElasticityAndStokes

/-- **Section 8 Pointwise Bulk Energy Identity (lines 1208–1217)**:
For ANY complex gradient matrix `G : Fin d → Fin d → ℂ` (`G i j = ∂_i u_j`) and Lamé constants
`μ, l : ℝ`, defining:
- `gradSq = ∑ i, ∑ j, ‖G i j‖²`,
- `P = ∑ i, ∑ j, (G i j * conj (G j i)).re`,
- `strainSq = ∑ i, ∑ j, ‖(G i j + G j i) / 2‖²`,
- `curlSq = (1 / 2) * ∑ i, ∑ j, ‖G i j - G j i‖²` (`= ‖du‖²`),
- `divSq = ‖∑ i, G i i‖²`,
we have the THREE exact identities of Section 8:
1. `curlSq = gradSq - P` (`‖du‖² = ‖∇u‖² - P`);
2. `2 * strainSq = gradSq + P` (`2 ‖e(u)‖² = ‖∇u‖² + P`);
3. `2 * μ * strainSq + l * divSq - (μ * curlSq + (l + 2 * μ) * divSq) = 2 * μ * (P - divSq)`! -/
theorem elastic_bulk_energy_identity {d : ℕ} (G : Fin d → Fin d → ℂ) (μ l : ℝ) :
    let gradSq : ℝ := ∑ i : Fin d, ∑ j : Fin d, ‖G i j‖ ^ 2
    let P : ℝ := ∑ i : Fin d, ∑ j : Fin d, (G i j * conj (G j i)).re
    let strainSq : ℝ := ∑ i : Fin d, ∑ j : Fin d, ‖(G i j + G j i) / 2‖ ^ 2
    let curlSq : ℝ := (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, ‖G i j - G j i‖ ^ 2
    let divSq : ℝ := ‖∑ i : Fin d, G i i‖ ^ 2
    (curlSq = gradSq - P) ∧
    (2 * strainSq = gradSq + P) ∧
    (2 * μ * strainSq + l * divSq - (μ * curlSq + (l + 2 * μ) * divSq) = 2 * μ * (P - divSq)) := by
  intro gradSq P strainSq curlSq divSq
  have hswap : (∑ i : Fin d, ∑ j : Fin d, ‖G j i‖ ^ 2) = gradSq := Finset.sum_comm
  have hconj_swap : (∑ i : Fin d, ∑ j : Fin d, (G j i * conj (G i j)).re) = P := Finset.sum_comm
  have hpt_sub : ∀ a b : ℂ, ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - (a * conj b).re - (b * conj a).re := by
    intro a b
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
    simp [Complex.normSq_apply]
    ring
  have hpt_add : ∀ a b : ℂ, 2 * ‖(a + b) / 2‖ ^ 2 = (‖a‖ ^ 2 + ‖b‖ ^ 2 + (a * conj b).re + (b * conj a).re) / 2 := by
    intro a b
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, map_div₀]
    simp [Complex.normSq_apply]
    ring
  have hcurl : curlSq = gradSq - P := by
    dsimp only [curlSq]
    have hsum : (∑ i : Fin d, ∑ j : Fin d, ‖G i j - G j i‖ ^ 2) = 2 * gradSq - 2 * P := by
      simp_rw [hpt_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib, hswap, hconj_swap]
      dsimp only [gradSq, P]
      ring
    rw [hsum]; ring
  have hstrain : 2 * strainSq = gradSq + P := by
    dsimp only [strainSq]
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum, hpt_add, ← Finset.sum_div, Finset.sum_add_distrib, hswap, hconj_swap]
    dsimp only [gradSq, P]
    ring
  refine ⟨hcurl, hstrain, ?_⟩
  linear_combination μ * hstrain - μ * hcurl

/-- **Section 8 Theorem 8.1 Mixed Elasticity Two-Term Law from Co-Closed Hodge Laws
(Eq. 8.2 / `SpecGate.Weyl.ElasticB`)**:
For any `d ≥ 2`, `w : Wall`, positive speeds `cs, cp > 0`, if `C₁` and `C₀` satisfy the
co-closed Hodge two-term laws of degrees `1` and `0` (`SpecGate.Weyl.FormsB`), then
`t ↦ C₁ (t / cs) + C₀ (t / cp)` satisfies the EXACT mixed elasticity two-term Weyl law of
`SpecGate.Weyl.ElasticB`! -/
theorem elastic_two_term_law_from_hodge {d : ℕ} (hd : 2 ≤ d) {Ω : Set (V d)} (w : Wall)
    {C₁ C₀ : ℝ → ℝ} {cs cp : ℝ} (hcs : 0 < cs) (hcp : 0 < cp)
    (hC₁ : Law Ω C₁ (Nat.choose (d - 1) 1 * a d) (w.sign * diffChoose (d - 2) 1 * b d))
    (hC₀ : Law Ω C₀ (Nat.choose (d - 1) 0 * a d) (w.sign * diffChoose (d - 2) 0 * b d)) :
    Law Ω (fun t => C₁ (t / cs) + C₀ (t / cp))
      (a d * (((d : ℝ) - 1) * speedFactor d cs + speedFactor d cp))
      (w.sign * b d * (((d : ℝ) - 3) * speedFactor (d - 1) cs + speedFactor (d - 1) cp)) := by
  have h1 := hC₁.rescale hcs
  have h0 := hC₀.rescale hcp
  have hsum := h1.add h0
  have hchoose1 : (Nat.choose (d - 1) 1 : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.choose_one_right, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hchoose0 : (Nat.choose (d - 1) 0 : ℝ) = 1 := by simp
  have hdiff1 : diffChoose (d - 2) 1 = (d : ℝ) - 3 := by
    simp only [diffChoose, one_ne_zero, ite_false, Nat.choose_one_right, Nat.sub_self,
      Nat.choose_zero_right, Nat.cast_one]
    rw [Nat.cast_sub hd]
    push_cast
    ring
  have hdiff0 : diffChoose (d - 2) 0 = 1 := diffChoose_zero (d - 2)
  rw [hchoose1, hchoose0, hdiff1, hdiff0] at hsum
  convert hsum using 1 <;> unfold speedFactor <;> ring

/-- **Section 8 Theorem 8.2 Navier-Slip Stokes Two-Term Law from Co-Closed Absolute Hodge Law
(Eq. 8.4 / `SpecGate.Weyl.StokesB`)**:
For any `d ≥ 2` and positive shear speed `cs > 0` (`cs = √μ`), if `C₁` satisfies the co-closed
absolute (`Wall.neumann`) Hodge two-term law of degree `1`, then `t ↦ C₁ (t / cs)` satisfies the
EXACT Navier-slip Stokes two-term Weyl law of `SpecGate.Weyl.StokesB`! -/
theorem stokes_two_term_law_from_hodge {d : ℕ} (hd : 2 ≤ d) {Ω : Set (V d)}
    {C₁ : ℝ → ℝ} {cs : ℝ} (hcs : 0 < cs)
    (hC₁ : Law Ω C₁ (Nat.choose (d - 1) 1 * a d) (Wall.neumann.sign * diffChoose (d - 2) 1 * b d)) :
    Law Ω (fun t => C₁ (t / cs))
      (((d : ℝ) - 1) * a d * speedFactor d cs)
      (((d : ℝ) - 3) * b d * speedFactor (d - 1) cs) := by
  have h1 := hC₁.rescale hcs
  have hchoose1 : (Nat.choose (d - 1) 1 : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.choose_one_right, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hdiff1 : diffChoose (d - 2) 1 = (d : ℝ) - 3 := by
    simp only [diffChoose, one_ne_zero, ite_false, Nat.choose_one_right, Nat.sub_self,
      Nat.choose_zero_right, Nat.cast_one]
    rw [Nat.cast_sub hd]
    push_cast
    ring
  rw [hchoose1, hdiff1, Wall.sign, one_mul] at h1
  convert h1 using 1 <;> unfold speedFactor <;> ring

end ElasticityAndStokes

end Weyl.AuxBridge.BoundaryFormStability
