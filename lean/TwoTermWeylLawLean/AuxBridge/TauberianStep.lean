module

public import TwoTermWeylLawLean.SpecGate
public import TwoTermWeylLawLean.PacketReduction

@[expose] public section

/-!
# Positive Trace Subtraction, Sharp Tauberian Cutoff & Local Spectral Reduction (§13, §17)

Self-contained measure-theoretic, Tauberian, and asymptotic engines formalizing Section 13
(Theorem C: positive trace subtraction and the sharp cutoff) and Section 17 (Theorem E: local
spectral function cutoff and collar-weight integration), directly wired to `SpecGate.lean` and
`PacketReduction.lean` (`Weyl.Budget.PacketEstimate`, `Weyl.Budget.packetCost`, `Weyl.TheoremC`):

1. **§13.1 Positive Measure Subtraction (`positive_measure_subtraction`, Eq. 13.1)**:
   For finite measures `μ_good ≤ μ_tot` on `ℝ`, the nonnegative remainder `μ_rest = μ_tot - μ_good`
   satisfies `μ_good + μ_rest = μ_tot`, is finite, and splits every `μ_tot`-integrable pairing
   `∫ f ∂μ_tot = (∫ f ∂μ_good) + (∫ f ∂μ_rest)`.

2. **§13.3 & §17.2 Uniform Kernel-to-Interval Mass Lemma (`interval_mass_of_kernel_bound`,
   lines 1931–1934, 2770–2774)**:
   For any nonnegative kernel `k` with `k x ≥ c₀ > 0` on `|x| ≤ r` and rescaled `k_T x = T * k (T * x)`:
   `μ.real (Icc (u₀ - r / T) (u₀ + r / T)) ≤ (1 / (c₀ * T)) * ∫ u, k_T (u₀ - u) ∂μ`.

3. **§13.3 & §17.2 Uniform Sharp Step-Error Tauberian Bound (`tauberian_step_error_bound`,
   Eq. 13.3 & Eq. 17.4)**:
   For ANY finite Borel measure `μ` on `ℝ` and ANY measurable step-error kernel `E` with
   quadratic decay `|E v| ≤ C_E / (1 + T |v|)²`, if every `r / T`-ball in the `δ₀`-band around
   `u₀` has mass `≤ M / T`, then:
   `∫ u, |E (u₀ - u)| ∂μ ≤ C_E * (3 + 2 / r²) * (M / T) + (C_E / (1 + T * δ₀)²) * μ.real univ`
   with a `T`-independent explicit constant!

4. **§13.3 Theorem C Final Packet-Cost Assembly (`packetEstimate_of_tauberian_decomp`,
   lines 1961–1975)**:
   Directly converts the three-term positive-subtraction remainder estimate (excluded phase volume,
   good-set mean reciprocal observation time, and `loss t`) into `Weyl.Budget.PacketEstimate Ω β R`
   (ready to feed straight into `Weyl.theoremC_of_packets`!).

5. **§17.3–17.4 Local Spectral Function Reductions (`bilinear_abs_split_bound`,
   `local_law_of_good_bad_split`, `weighted_law_of_collar_bound`, lines 2851–2898)**:
   - Exact Cauchy–Schwarz split inequality for `f = f_g + f_r` against a spectral cutoff operator `J`;
   - Sending `η ↓ 0` at fixed `T`, then `T → ∞` to obtain `o(t^(d - 1))` local Weyl law;
   - Collar-cutoff upgrade from compactly supported interior weights to all smooth weights up to
     the boundary via the uniform collar bound `limsup |R_φ(t)| / t^(d - 1) ≤ C₀ ∫_Ω φ dx`.
-/

noncomputable section

namespace Weyl.AuxBridge.TauberianStep

open Set Filter MeasureTheory Asymptotics Metric BigOperators
open scoped RealInnerProductSpace Topology ENNReal

/-! ## Part 1: Section 13.1 — Positive Measure Resolution Subtraction -/

section MeasureSubtraction

/-- **Section 13.1 Eq. (13.1) Positive Measure Subtraction (lines 1877–1884)**:
Given finite nonnegative Borel measures `μ_good ≤ μ_tot` on `ℝ`, the remainder measure
`μ_rest := μ_tot - μ_good` is nonnegative, finite, satisfies `μ_good + μ_rest = μ_tot`, and
decomposes every `μ_tot`-integrable pairing cleanly:
`∫ x, f x ∂μ_tot = (∫ x, f x ∂μ_good) + (∫ x, f x ∂μ_rest)`. -/
theorem positive_measure_subtraction {μ_tot μ_good : Measure ℝ} [IsFiniteMeasure μ_tot]
    (hle : μ_good ≤ μ_tot) :
    let μ_rest : Measure ℝ := μ_tot - μ_good
    (μ_good + μ_rest = μ_tot) ∧
    (IsFiniteMeasure μ_good) ∧
    (IsFiniteMeasure μ_rest) ∧
    (∀ f : ℝ → ℝ, Integrable f μ_tot →
      (∫ x, f x ∂μ_tot) = (∫ x, f x ∂μ_good) + (∫ x, f x ∂μ_rest)) := by
  intro μ_rest
  have hfin_good : IsFiniteMeasure μ_good := isFiniteMeasure_of_le μ_tot hle
  have hfin_rest : IsFiniteMeasure μ_rest := isFiniteMeasure_of_le μ_tot Measure.sub_le
  have hadd : μ_good + μ_rest = μ_tot := by
    rw [add_comm]
    exact Measure.sub_add_cancel_of_le hle
  refine ⟨hadd, hfin_good, hfin_rest, fun f hf => ?_⟩
  have hfg : Integrable f μ_good := hf.mono_measure hle
  have hfr : Integrable f μ_rest := hf.mono_measure Measure.sub_le
  conv_lhs => rw [← hadd]
  exact integral_add_measure hfg hfr

end MeasureSubtraction

/-! ## Part 2: Sections 13.3 & 17.2 — Uniform Kernel-to-Interval & Sharp Step-Error Bounds -/

section SharpTauberian

/-- **Sections 13.3 & 17.2 Kernel-to-Interval Mass Bound (lines 1931–1934, 2770–2774)**:
If `k : ℝ → ℝ` is nonnegative everywhere and satisfies `k x ≥ c₀ > 0` for `|x| ≤ r` (`r > 0`),
then for any `T > 0`, `u₀ : ℝ`, and nonnegative measure `μ` on `ℝ` for which
`u ↦ T * k (T * (u₀ - u))` is `μ`-integrable:
`μ.real (Icc (u₀ - r / T) (u₀ + r / T)) ≤ (1 / (c₀ * T)) * ∫ u, T * k (T * (u₀ - u)) ∂μ`. -/
theorem interval_mass_of_kernel_bound {μ : Measure ℝ} {k : ℝ → ℝ}
    {c₀ r T : ℝ} (hc₀ : 0 < c₀) (hT : 0 < T)
    (hk_nonneg : ∀ x : ℝ, 0 ≤ k x)
    (hk_pos : ∀ x : ℝ, |x| ≤ r → c₀ ≤ k x)
    (u₀ : ℝ)
    (hint : Integrable (fun u : ℝ => T * k (T * (u₀ - u))) μ) :
    μ.real (Icc (u₀ - r / T) (u₀ + r / T)) ≤
      (1 / (c₀ * T)) * ∫ u, T * k (T * (u₀ - u)) ∂μ := by
  let S : Set ℝ := Icc (u₀ - r / T) (u₀ + r / T)
  have hS_meas : MeasurableSet S := measurableSet_Icc
  have hcT : 0 < c₀ * T := mul_pos hc₀ hT
  have hS_fin : μ S < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    -- Wait: if `μ S = ⊤`, then `∫ u in S, c₀ * T ∂μ = ∞`, contradicting `Integrable`!
    -- Even simpler: compare `ENNReal.ofReal (c₀ * T) * μ S ≤ ∫⁻ u, ENNReal.ofReal (T * k (T * (u₀ - u))) ∂μ < ⊤`!
    have hlint : ∫⁻ u, ENNReal.ofReal (T * k (T * (u₀ - u))) ∂μ < ⊤ :=
      hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun u => mul_nonneg hT.le (hk_nonneg _)) |>.mp
        hint.hasFiniteIntegral
    have hlow : ENNReal.ofReal (c₀ * T) * μ S ≤ ∫⁻ u, ENNReal.ofReal (T * k (T * (u₀ - u))) ∂μ := by
      calc ENNReal.ofReal (c₀ * T) * μ S
          = ∫⁻ _u in S, ENNReal.ofReal (c₀ * T) ∂μ := (setLIntegral_const S _).symm
        _ ≤ ∫⁻ u in S, ENNReal.ofReal (T * k (T * (u₀ - u))) ∂μ := by
              refine setLIntegral_mono' hS_meas fun u hu => ENNReal.ofReal_le_ofReal ?_
              have habs : |T * (u₀ - u)| ≤ r := by
                rw [abs_mul, abs_of_pos hT, ← le_div_iff₀' hT, abs_le]
                exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
              calc c₀ * T = T * c₀ := mul_comm _ _
                _ ≤ T * k (T * (u₀ - u)) := mul_le_mul_of_nonneg_left (hk_pos _ habs) hT.le
        _ ≤ ∫⁻ u, ENNReal.ofReal (T * k (T * (u₀ - u))) ∂μ := setLIntegral_le_lintegral _ _
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hcT).ne'] at hlow
    exact not_top_lt (hlow.trans_lt hlint)
  have h1 : (c₀ * T) * μ.real S ≤ ∫ u in S, T * k (T * (u₀ - u)) ∂μ := by
    have hconst : (c₀ * T) * μ.real S = ∫ _u in S, (c₀ * T) ∂μ := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [hconst]
    refine setIntegral_mono_on (integrableOn_const hS_fin.ne) hint.integrableOn hS_meas fun u hu => ?_
    have habs : |T * (u₀ - u)| ≤ r := by
      rw [abs_mul, abs_of_pos hT, ← le_div_iff₀' hT, abs_le]
      exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
    calc c₀ * T = T * c₀ := mul_comm _ _
      _ ≤ T * k (T * (u₀ - u)) := mul_le_mul_of_nonneg_left (hk_pos _ habs) hT.le
  have h2 : (∫ u in S, T * k (T * (u₀ - u)) ∂μ) ≤ ∫ u, T * k (T * (u₀ - u)) ∂μ :=
    setIntegral_le_integral hint (Eventually.of_forall fun u => mul_nonneg hT.le (hk_nonneg _))
  rw [one_div_mul_eq_div, le_div_iff₀' hcT]
  exact h1.trans h2

/-- Helper: elementary finite telescoping bound
`∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (1 + (n : ℝ) * r) ^ 2 ≤ 1 + 1 / r ^ 2` for every `r > 0`. -/
private theorem sum_inv_one_add_mul_sq_le {r : ℝ} (hr : 0 < r) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (1 + (n : ℝ) * r) ^ 2) ≤ 1 + 1 / r ^ 2 := by
  cases N with
  | zero =>
    have h0 : Finset.Icc 1 0 = ∅ := by decide
    rw [h0, Finset.sum_empty]
    positivity
  | succ m =>
    have hsplit : Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hfirst : (1 : ℝ) / (1 + (1 : ℝ) * r) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    have htail : (∑ n ∈ Finset.Icc 2 (m + 1), (1 : ℝ) / (1 + (n : ℝ) * r) ^ 2) ≤ 1 / r ^ 2 := by
      have hterm : ∀ n ∈ Finset.Icc 2 (m + 1),
          (1 : ℝ) / (1 + (n : ℝ) * r) ^ 2 ≤
            (1 / r ^ 2) * (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by
        intro n hn
        have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hnm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
        have hdiff : (1 : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) =
            1 / (((n - 1 : ℕ) : ℝ) * (n : ℝ)) := by
          have hsub : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
          field_simp
          linarith
        rw [hdiff, one_div_mul_one_div]
        refine one_div_le_one_div_of_le (by positivity) ?_
        have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
        have hmul_le : ((n - 1 : ℕ) : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ 2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_right hle hn_pos.le
        have hsq : r ^ 2 * (((n - 1 : ℕ) : ℝ) * (n : ℝ)) ≤ ((n : ℝ) * r) ^ 2 := by
          rw [mul_pow]; nlinarith [sq_nonneg r]
        nlinarith [mul_nonneg hn_pos.le hr.le]
      have htele : ∀ k : ℕ,
          (∑ n ∈ Finset.Icc 2 (k + 1), (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ))) =
            1 - 1 / ((k + 1 : ℕ) : ℝ) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have hins : Finset.Icc 2 (k + 2) = insert (k + 2) (Finset.Icc 2 (k + 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hins, Finset.sum_insert (by simp), ih]
          have hsub : k + 2 - 1 = k + 1 := by omega
          rw [hsub]
          ring
      calc (∑ n ∈ Finset.Icc 2 (m + 1), (1 : ℝ) / (1 + (n : ℝ) * r) ^ 2)
          ≤ ∑ n ∈ Finset.Icc 2 (m + 1), (1 / r ^ 2) * (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) :=
              Finset.sum_le_sum hterm
        _ = (1 / r ^ 2) * ∑ n ∈ Finset.Icc 2 (m + 1), (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) :=
              (Finset.mul_sum _ _ _).symm
        _ = (1 / r ^ 2) * (1 - 1 / ((m + 1 : ℕ) : ℝ)) := by rw [htele m]
        _ ≤ (1 / r ^ 2) * 1 := mul_le_mul_of_nonneg_left (by
              have : (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) := by positivity
              linarith) (by positivity)
        _ = 1 / r ^ 2 := mul_one _
    simpa only [Nat.cast_one] using add_le_add hfirst htail

/-- **Sections 13.3 & 17.2 Uniform Sharp Step-Error Tauberian Bound (Eq. 13.3 & Eq. 17.4)**:
Let `μ` be ANY finite Borel measure on `ℝ` (`[IsFiniteMeasure μ]`), `T > 0`, `r > 0`, `δ₀ > 0`,
`C_E ≥ 0`, `M ≥ 0`, and let `E : ℝ → ℝ` be a measurable step-error kernel satisfying
`|E v| ≤ C_E / (1 + T |v|)²` for all `v : ℝ`.
If every `r / T`-ball centered in the band `|x - u₀| ≤ δ₀ + 2 * r / T` has `μ`-mass `≤ M / T`,
then:
**`∫ u, |E (u₀ - u)| ∂μ ≤ C_E * (3 + 2 / r ^ 2) * (M / T) + (C_E / (1 + T * δ₀) ^ 2) * μ.real univ`**! -/
theorem tauberian_step_error_bound {μ : Measure ℝ} [IsFiniteMeasure μ]
    {E : ℝ → ℝ} (hE_meas : StronglyMeasurable E)
    {u₀ T r δ₀ C_E M : ℝ} (hT : 0 < T) (hr : 0 < r) (hδ₀ : 0 < δ₀) (hCE : 0 ≤ C_E) (hM : 0 ≤ M)
    (hE : ∀ v : ℝ, |E v| ≤ C_E / (1 + T * |v|) ^ 2)
    (hband : ∀ x : ℝ, |x - u₀| ≤ δ₀ + 2 * (r / T) → μ.real (Icc (x - r / T) (x + r / T)) ≤ M / T) :
    (∫ u, |E (u₀ - u)| ∂μ) ≤
      C_E * (3 + 2 / r ^ 2) * (M / T) + (C_E / (1 + T * δ₀) ^ 2) * μ.real univ := by
  have hE_int : Integrable (fun u : ℝ => |E (u₀ - u)|) μ := by
    refine Integrable.mono' (integrable_const C_E)
      (hE_meas.comp_measurable (measurable_const.sub measurable_id)).norm.aestronglyMeasurable
      (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_abs]
    refine (hE (u₀ - u)).trans ?_
    have hge1 : 1 ≤ (1 + T * |u₀ - u|) ^ 2 := by
      have : 0 ≤ T * |u₀ - u| := mul_nonneg hT.le (abs_nonneg _)
      nlinarith
    exact div_le_self hCE hge1
  let B : Set ℝ := Icc (u₀ - δ₀) (u₀ + δ₀)
  have hB_meas : MeasurableSet B := measurableSet_Icc
  have hsplit : (∫ u, |E (u₀ - u)| ∂μ) =
      (∫ u in B, |E (u₀ - u)| ∂μ) + (∫ u in Bᶜ, |E (u₀ - u)| ∂μ) :=
    (integral_add_compl hB_meas hE_int).symm
  rw [hsplit]
  -- Bound the tail `Bᶜ`: for `u ∈ Bᶜ`, `|u₀ - u| ≥ δ₀`, so `|E (u₀ - u)| ≤ C_E / (1 + T * δ₀)²`!
  have htail : (∫ u in Bᶜ, |E (u₀ - u)| ∂μ) ≤ (C_E / (1 + T * δ₀) ^ 2) * μ.real univ := by
    have hpt : ∀ u ∈ Bᶜ, |E (u₀ - u)| ≤ C_E / (1 + T * δ₀) ^ 2 := by
      intro u hu
      have hgt : δ₀ < |u₀ - u| := by
        simp only [B, mem_compl_iff, mem_Icc, not_and_or, not_le] at hu
        rcases hu with h1 | h2
        · rw [abs_of_pos (by linarith)]; linarith
        · rw [abs_of_neg (by linarith)]; linarith
      refine (hE (u₀ - u)).trans (div_le_div_of_nonneg_left hCE (by positivity) ?_)
      have hmul : T * δ₀ ≤ T * |u₀ - u| := mul_le_mul_of_nonneg_left hgt.le hT.le
      nlinarith [mul_nonneg hT.le hδ₀.le]
    calc (∫ u in Bᶜ, |E (u₀ - u)| ∂μ)
        ≤ ∫ _u in Bᶜ, (C_E / (1 + T * δ₀) ^ 2) ∂μ :=
            setIntegral_mono_on hE_int.integrableOn (integrableOn_const (measure_ne_top μ _))
              hB_meas.compl hpt
      _ = (C_E / (1 + T * δ₀) ^ 2) * μ.real Bᶜ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ (C_E / (1 + T * δ₀) ^ 2) * μ.real univ :=
            mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _)) (by positivity)
  -- Bound the band `B` by covering it with `2 N + 1` intervals of width `2 r / T`!
  let N : ℕ := Nat.floor (T * δ₀ / (2 * r)) + 1
  let h : ℝ := r / T
  have hh : 0 < h := div_pos hr hT
  have hN_cover : δ₀ < (2 * (N : ℝ) + 1) * h := by
    have hlt : T * δ₀ / (2 * r) < (N : ℝ) := by
      dsimp only [N]
      exact_mod_cast Nat.lt_floor_add_one (T * δ₀ / (2 * r))
    have hmul : T * δ₀ < (N : ℝ) * (2 * r) := (div_lt_iff₀ (by positivity)).mp hlt
    have h2 : δ₀ < 2 * (N : ℝ) * h := by
      dsimp only [h]
      rw [mul_div_assoc', lt_div_iff₀ hT]
      linarith
    linarith
  have hN_center : ∀ n : ℕ, n ≤ N → 2 * (n : ℝ) * h ≤ δ₀ + 2 * h := by
    intro n hn
    cases n with
    | zero => simp; positivity
    | succ k =>
      have hk_le : k ≤ Nat.floor (T * δ₀ / (2 * r)) := by dsimp only [N] at hn; omega
      have hk_real : (k : ℝ) ≤ T * δ₀ / (2 * r) :=
        le_trans (by exact_mod_cast hk_le) (Nat.floor_le (by positivity))
      have hmul : (k : ℝ) * (2 * r) ≤ T * δ₀ := (le_div_iff₀ (by positivity)).mp hk_real
      have h2k : 2 * (k : ℝ) * h ≤ δ₀ := by
        dsimp only [h]
        rw [mul_div_assoc', div_le_iff₀ hT]
        linarith
      push_cast
      linarith
  let slab (k : ℤ) : Set ℝ := Icc (u₀ + (2 * (k : ℝ) - 1) * h) (u₀ + (2 * (k : ℝ) + 1) * h)
  have hslab_eq : ∀ k : ℤ, slab k = Icc ((u₀ + 2 * (k : ℝ) * h) - h) ((u₀ + 2 * (k : ℝ) * h) + h) := by
    intro k; dsimp only [slab]; congr 1 <;> ring
  have hcover : B ⊆ ⋃ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), slab k := by
    intro u hu
    -- Choose `k = round ((u - u₀) / (2 * h))` via `Int.floor ((u - u₀) / (2 * h) + 1 / 2)`!
    let k : ℤ := Int.floor ((u - u₀) / (2 * h) + 1 / 2)
    have hk_lo : (k : ℝ) ≤ (u - u₀) / (2 * h) + 1 / 2 := Int.floor_le _
    have hk_hi : (u - u₀) / (2 * h) + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hu_in : u ∈ slab k := by
      dsimp only [slab, mem_Icc]
      have h2h : 0 < 2 * h := by positivity
      have h1 : ((k : ℝ) - 1 / 2) * (2 * h) ≤ u - u₀ := by
        have := (le_div_iff₀ h2h).mp (by linarith : (k : ℝ) - 1 / 2 ≤ (u - u₀) / (2 * h))
        linarith
      have h2 : u - u₀ ≤ ((k : ℝ) + 1 / 2) * (2 * h) := by
        have := (div_le_iff₀ h2h).mp (by linarith : (u - u₀) / (2 * h) ≤ (k : ℝ) + 1 / 2)
        linarith
      exact ⟨by linarith, by linarith⟩
    have hk_bound : k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      rw [Finset.mem_Icc]
      have habs_u : |u - u₀| ≤ δ₀ := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have h2h : 0 < 2 * h := by positivity
      have hupper_k : (k : ℝ) < (N : ℝ) + 1 := by
        have hdiv : (u - u₀) / (2 * h) < (N : ℝ) + 1 / 2 := by
          rw [div_lt_iff₀ h2h]; linarith [hu.2, hN_cover]
        linarith
      have hlower_k : -((N : ℝ) + 1) < (k : ℝ) := by
        have hdiv : -((N : ℝ) + 1 / 2) < (u - u₀) / (2 * h) := by
          rw [lt_div_iff₀ h2h]; linarith [hu.1, hN_cover]
        linarith
      constructor
      · have hcast : (-(N : ℤ) - 1 : ℤ) < k := by exact_mod_cast (by linarith : (-((N : ℝ) + 1)) < (k : ℝ))
        omega
      · have hcast : k < ((N : ℤ) + 1 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < (N : ℝ) + 1)
        omega
    exact mem_biUnion hk_bound hu_in
  -- Bound the integral over each slab `k ∈ [-N, N]`!
  have hslab_int : ∀ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      (∫ u in slab k, |E (u₀ - u)| ∂μ) ≤
        (if k = 0 then C_E else C_E / (1 + (Int.natAbs k : ℝ) * r) ^ 2) * (M / T) := by
    intro k hk
    have hkN : Int.natAbs k ≤ N := by
      rw [Finset.mem_Icc] at hk
      omega
    have hcenter : |(u₀ + 2 * (k : ℝ) * h) - u₀| ≤ δ₀ + 2 * h := by
      have habs : |(u₀ + 2 * (k : ℝ) * h) - u₀| = 2 * (Int.natAbs k : ℝ) * h := by
        have hsub : (u₀ + 2 * (k : ℝ) * h) - u₀ = 2 * (k : ℝ) * h := by ring
        rw [hsub, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hh]
        have hkabs : |(k : ℝ)| = (Int.natAbs k : ℝ) := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
        rw [hkabs]
      rw [habs]
      exact hN_center (Int.natAbs k) hkN
    have hmass : μ.real (slab k) ≤ M / T := by
      rw [hslab_eq k]
      exact hband _ hcenter
    by_cases hk0 : k = 0
    · simp only [hk0, ite_true]
      calc (∫ u in slab 0, |E (u₀ - u)| ∂μ)
          ≤ ∫ _u in slab 0, C_E ∂μ :=
              setIntegral_mono_on hE_int.integrableOn (integrableOn_const (measure_ne_top μ _))
                measurableSet_Icc fun u _ => (hE (u₀ - u)).trans (div_le_self hCE (by
                  have : 0 ≤ T * |u₀ - u| := mul_nonneg hT.le (abs_nonneg _); nlinarith))
        _ = C_E * μ.real (slab 0) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ C_E * (M / T) := mul_le_mul_of_nonneg_left (by simpa [hk0] using hmass) hCE
    · simp only [hk0, ite_false]
      have hna_pos : 1 ≤ Int.natAbs k := Int.natAbs_pos.mpr hk0
      have hpt : ∀ u ∈ slab k, |E (u₀ - u)| ≤ C_E / (1 + (Int.natAbs k : ℝ) * r) ^ 2 := by
        intro u hu
        have hdist : (Int.natAbs k : ℝ) * r ≤ T * |u₀ - u| := by
          have hge_h : (Int.natAbs k : ℝ) * h ≤ |u₀ - u| := by
            rcases lt_or_gt_of_ne hk0 with hneg | hpos
            · have hk_eq : (k : ℝ) = -(Int.natAbs k : ℝ) := by
                have : (k : ℤ) = -(Int.natAbs k : ℤ) := by omega
                exact_mod_cast this
              have hu2 : u ≤ u₀ - (2 * (Int.natAbs k : ℝ) - 1) * h := by
                have := hu.2; rw [hk_eq] at this; linarith
              have h1 : (Int.natAbs k : ℝ) * h ≤ u₀ - u := by
                have hge1 : (1 : ℝ) ≤ (Int.natAbs k : ℝ) := by exact_mod_cast hna_pos
                nlinarith
              rw [abs_of_nonneg (by nlinarith [show (0 : ℝ) ≤ (Int.natAbs k : ℝ) by positivity])]
              exact h1
            · have hk_eq : (k : ℝ) = (Int.natAbs k : ℝ) := by
                rw [← Int.cast_natCast]
                exact congrArg Int.cast (Int.natAbs_of_nonneg hpos.le).symm
              have hu1 : u₀ + (2 * (Int.natAbs k : ℝ) - 1) * h ≤ u := by
                have := hu.1; rw [hk_eq] at this; linarith
              have h1 : (Int.natAbs k : ℝ) * h ≤ u - u₀ := by
                have hge1 : (1 : ℝ) ≤ (Int.natAbs k : ℝ) := by exact_mod_cast hna_pos
                nlinarith
              rw [abs_sub_comm, abs_of_nonneg (by nlinarith [show (0 : ℝ) ≤ (Int.natAbs k : ℝ) by positivity])]
              exact h1
          have hTh : T * h = r := mul_div_cancel₀ r hT.ne'
          calc (Int.natAbs k : ℝ) * r = T * ((Int.natAbs k : ℝ) * h) := by rw [← hTh]; ring
            _ ≤ T * |u₀ - u| := mul_le_mul_of_nonneg_left hge_h hT.le
        refine (hE (u₀ - u)).trans (div_le_div_of_nonneg_left hCE (by positivity) ?_)
        nlinarith [show (0 : ℝ) ≤ (Int.natAbs k : ℝ) * r by positivity]
      calc (∫ u in slab k, |E (u₀ - u)| ∂μ)
          ≤ ∫ _u in slab k, (C_E / (1 + (Int.natAbs k : ℝ) * r) ^ 2) ∂μ :=
              setIntegral_mono_on hE_int.integrableOn (integrableOn_const (measure_ne_top μ _))
                measurableSet_Icc hpt
        _ = (C_E / (1 + (Int.natAbs k : ℝ) * r) ^ 2) * μ.real (slab k) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ (C_E / (1 + (Int.natAbs k : ℝ) * r) ^ 2) * (M / T) :=
              mul_le_mul_of_nonneg_left hmass (by positivity)
  -- Sum over the finite cover `Finset.Icc (-N) N`!
  have hband_bound : (∫ u in B, |E (u₀ - u)| ∂μ) ≤ C_E * (3 + 2 / r ^ 2) * (M / T) := by
    have hsub_int : (∫ u in B, |E (u₀ - u)| ∂μ) ≤
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ∫ u in slab k, |E (u₀ - u)| ∂μ := by
      have hpt_ind : ∀ u : ℝ, B.indicator (fun u => |E (u₀ - u)|) u ≤
          ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (slab k).indicator (fun u => |E (u₀ - u)|) u := by
        intro u
        by_cases huB : u ∈ B
        · rw [indicator_of_mem huB]
          obtain ⟨k₀, hk₀_mem, hu_k₀⟩ := mem_iUnion₂.mp (hcover huB)
          calc |E (u₀ - u)| = (slab k₀).indicator (fun u => |E (u₀ - u)|) u :=
                (indicator_of_mem hu_k₀ (fun u => |E (u₀ - u)|)).symm
            _ ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (slab k).indicator (fun u => |E (u₀ - u)|) u :=
                Finset.single_le_sum (f := fun k => (slab k).indicator (fun u => |E (u₀ - u)|) u)
                  (fun k _ => indicator_nonneg (fun _ _ => abs_nonneg _) u) hk₀_mem
        · rw [indicator_of_notMem huB]
          exact Finset.sum_nonneg fun k _ => indicator_nonneg (fun _ _ => abs_nonneg _) u
      rw [← integral_indicator hB_meas]
      have hsum_int : (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ∫ u in slab k, |E (u₀ - u)| ∂μ) =
          ∫ u, ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (slab k).indicator (fun u => |E (u₀ - u)|) u ∂μ := by
        rw [integral_finsetSum _ (fun k _ => hE_int.indicator measurableSet_Icc)]
        refine Finset.sum_congr rfl fun k _ => (integral_indicator measurableSet_Icc).symm
      rw [hsum_int]
      exact integral_mono (hE_int.indicator hB_meas)
        (integrable_finsetSum _ fun k _ => hE_int.indicator measurableSet_Icc) hpt_ind
    refine hsub_int.trans ((Finset.sum_le_sum hslab_int).trans ?_)
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hM hT.le)
    -- Split `Finset.Icc (-N) N` into `{0}`, `{1..N}`, and `{-N..-1}`!
    have hpart :
        (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          if k = 0 then C_E else C_E / (1 + (Int.natAbs k : ℝ) * r) ^ 2) =
        C_E + 2 * (C_E * ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (1 + (n : ℝ) * r) ^ 2) := by
      have hdisj1 : Disjoint ({0} : Finset ℤ) ((Finset.Icc 1 N).image (fun n : ℕ => (n : ℤ))) := by
        rw [Finset.disjoint_singleton_left, Finset.mem_image]
        rintro ⟨n, hn, h0⟩
        have := (Finset.mem_Icc.mp hn).1
        omega
      have hdisj2 : Disjoint ({0} ∪ (Finset.Icc 1 N).image (fun n : ℕ => (n : ℤ)))
          ((Finset.Icc 1 N).image (fun n : ℕ => -(n : ℤ))) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_image] at hx2
        obtain ⟨m, hm, rfl⟩ := hx2
        have hm1 := (Finset.mem_Icc.mp hm).1
        rw [Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hx1
        rcases hx1 with h0 | ⟨n, hn, hnm⟩
        · omega
        · have hn1 := (Finset.mem_Icc.mp hn).1; omega
      have hunion : Finset.Icc (-(N : ℤ)) (N : ℤ) =
          ({0} ∪ (Finset.Icc 1 N).image (fun n : ℕ => (n : ℤ))) ∪
            (Finset.Icc 1 N).image (fun n : ℕ => -(n : ℤ)) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton, Finset.mem_image]
        constructor
        · intro ⟨hlo, hhi⟩
          rcases lt_trichotomy k 0 with hlt | rfl | hgt
          · right; exact ⟨Int.natAbs k, ⟨by omega, by omega⟩, by omega⟩
          · left; left; rfl
          · left; right; exact ⟨Int.natAbs k, ⟨by omega, by omega⟩, by omega⟩
        · rintro ((rfl | ⟨n, ⟨hn1, hnN⟩, rfl⟩) | ⟨n, ⟨hn1, hnN⟩, rfl⟩) <;> omega
      rw [hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton,
        Finset.sum_image (fun a _ b _ h => by omega),
        Finset.sum_image (fun a _ b _ h => by omega)]
      simp only [ite_true]
      have hpos_sum :
          (∑ n ∈ Finset.Icc 1 N, if (n : ℤ) = 0 then C_E else C_E / (1 + (Int.natAbs (n : ℤ) : ℝ) * r) ^ 2) =
          C_E * ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (1 + (n : ℝ) * r) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
        simp [hn0, div_eq_mul_inv]
      have hneg_sum :
          (∑ n ∈ Finset.Icc 1 N, if -(n : ℤ) = 0 then C_E else C_E / (1 + (Int.natAbs (-(n : ℤ)) : ℝ) * r) ^ 2) =
          C_E * ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (1 + (n : ℝ) * r) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
        simp [hn0, div_eq_mul_inv]
      rw [hpos_sum, hneg_sum]
      ring
    rw [hpart]
    have htele := mul_le_mul_of_nonneg_left (sum_inv_one_add_mul_sq_le hr N) hCE
    calc C_E + 2 * (C_E * ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (1 + (n : ℝ) * r) ^ 2)
        ≤ C_E + 2 * (C_E * (1 + 1 / r ^ 2)) := by linarith
      _ = C_E * (3 + 2 / r ^ 2) := by ring
  linarith

end SharpTauberian

/-! ## Part 3: Section 13.3 — Direct Assembly to `Weyl.Budget.PacketEstimate` -/

section TheoremCAssembly

/-- **Section 13.3 Packet-Cost Assembly (lines 1961–1975)**:
Converts the three-term Tauberian positive-subtraction bound at scale `h = t⁻¹`:
`|R t| ≤ t^(d-1) * (A₁ * vol(goodᶜ) + A₂ * ∫_{good} duration⁻¹ + A₃ * loss t)`
directly into **`Weyl.Budget.PacketEstimate Ω β R`** (which feeds directly into
`Weyl.theoremC_of_packets` to yield `Weyl.TheoremC`)! -/
theorem packetEstimate_of_tauberian_decomp {d : ℕ} {Ω : Set (V d)} {β : ℝ} {R : ℝ → ℝ}
    (hbound : ∃ (u A₁ A₂ A₃ a : ℝ) (m : ℕ), 0 < u ∧ 0 < A₁ ∧ 0 < A₂ ∧ 0 < A₃ ∧ 0 < a ∧
      ∀ᶠ t in atTop, ∀ L : ℕ, m ≤ L → (L : ℝ) ≤ a * Real.log t →
        |R t| ≤ t ^ (d - 1) *
          (A₁ * (liouville Ω).real (Budget.good Ω (2 + diam Ω) u L (t ^ (-β)))ᶜ +
           A₂ * (∫ z in Budget.good Ω (2 + diam Ω) u L (t ^ (-β)),
             1 / Budget.duration Ω L (t ^ (-β)) z ∂liouville Ω) +
           A₃ * Budget.loss t)) :
    Budget.PacketEstimate Ω β R := by
  obtain ⟨u, A₁, A₂, A₃, a, m, hu, hA₁, hA₂, hA₃, ha, hev⟩ := hbound
  let A : ℝ := max A₁ (max A₂ A₃)
  have hA : 0 < A := lt_of_lt_of_le hA₁ (le_max_left _ _)
  refine ⟨u, A, a, m, hu, hA, ha, ?_⟩
  filter_upwards [hev, eventually_ge_atTop (1 : ℝ)] with t ht ht1 L hm hL
  have ht_pos : 0 < t := by linarith
  have htd_pos : 0 < t ^ (d - 1) := pow_pos ht_pos _
  unfold normalized Budget.packetCost
  rw [div_le_iff₀ htd_pos]
  refine (ht L hm hL).trans ?_
  have h1 : 0 ≤ (liouville Ω).real (Budget.good Ω (2 + diam Ω) u L (t ^ (-β)))ᶜ := measureReal_nonneg
  have h2 : 0 ≤ ∫ z in Budget.good Ω (2 + diam Ω) u L (t ^ (-β)),
      1 / Budget.duration Ω L (t ^ (-β)) z ∂liouville Ω :=
    integral_nonneg fun z => one_div_nonneg.mpr (Budget.duration_nonneg Ω L (t ^ (-β)) z)
  have h3 : 0 ≤ Budget.loss t := by
    unfold Budget.loss
    positivity
  have hA1 : A₁ ≤ A := le_max_left _ _
  have hA2 : A₂ ≤ A := le_trans (le_max_left _ _) (le_max_right _ _)
  have hA3 : A₃ ≤ A := le_trans (le_max_right _ _) (le_max_right _ _)
  calc t ^ (d - 1) *
        (A₁ * (liouville Ω).real (Budget.good Ω (2 + diam Ω) u L (t ^ (-β)))ᶜ +
          A₂ * (∫ z in Budget.good Ω (2 + diam Ω) u L (t ^ (-β)),
            1 / Budget.duration Ω L (t ^ (-β)) z ∂liouville Ω) +
          A₃ * Budget.loss t)
      ≤ t ^ (d - 1) *
        (A * ((liouville Ω).real (Budget.good Ω (2 + diam Ω) u L (t ^ (-β)))ᶜ +
          (∫ z in Budget.good Ω (2 + diam Ω) u L (t ^ (-β)),
            1 / Budget.duration Ω L (t ^ (-β)) z ∂liouville Ω) +
          Budget.loss t)) := mul_le_mul_of_nonneg_left (by nlinarith) htd_pos.le
    _ = A * ((liouville Ω).real (Budget.good Ω (2 + diam Ω) u L (t ^ (-β)))ᶜ +
          (∫ z in Budget.good Ω (2 + diam Ω) u L (t ^ (-β)),
            1 / Budget.duration Ω L (t ^ (-β)) z ∂liouville Ω) +
          Budget.loss t) * t ^ (d - 1) := by ring

end TheoremCAssembly

/-! ## Part 4: Sections 17.3–17.4 — Pointwise Local Law Split & Collar-Cutoff Integration -/

section LocalSpectralReduction

/-- **Section 17.3 Cauchy–Schwarz Split Inequality (lines 2858–2862)**:
For any complex pairing `Q_fg` of `f_g + f_r` against a spectral cutoff `J` satisfying
`|Q(f_g + f_r)| ≤ |Q(f_g)| + |Q_cross| + |Q(f_r)|` with `|Q_cross| ≤ 2 * √(M_g * M_r)` and
`|Q(f_g)| ≤ C_g / T`, `M_g ≤ C_s`, `M_r ≤ C_s * η`, `|Q(f_r)| ≤ C_s * η`:
**|Q(f_g + f_r)| ≤ C_g / T + 2 * C_s * √η + C_s * η**! -/
theorem bilinear_abs_split_bound {qTotal qG qCross qR mG mR C_g C_s T η : ℝ}
    (hCs : 0 ≤ C_s) (hmR : 0 ≤ mR)
    (htri : |qTotal| ≤ |qG| + |qCross| + |qR|)
    (hcs : |qCross| ≤ 2 * Real.sqrt (mG * mR))
    (hqG : |qG| ≤ C_g / T) (hmG_le : mG ≤ C_s) (hmR_le : mR ≤ C_s * η) (hqR : |qR| ≤ C_s * η) :
    |qTotal| ≤ C_g / T + 2 * C_s * Real.sqrt η + C_s * η := by
  have hprod : mG * mR ≤ C_s ^ 2 * η := by
    calc mG * mR ≤ C_s * (C_s * η) := mul_le_mul hmG_le hmR_le hmR hCs
      _ = C_s ^ 2 * η := by ring
  have hsqrt : Real.sqrt (mG * mR) ≤ C_s * Real.sqrt η := by
    calc Real.sqrt (mG * mR) ≤ Real.sqrt (C_s ^ 2 * η) := Real.sqrt_le_sqrt hprod
      _ = Real.sqrt (C_s ^ 2) * Real.sqrt η := Real.sqrt_mul (sq_nonneg C_s) η
      _ = C_s * Real.sqrt η := by rw [Real.sqrt_sq hCs]
  linarith

/-- **Section 17.3 Sending `η ↓ 0` then `T → ∞` Gives Little-Oh Local Law (lines 2862–2866)**:
If `r : ℝ → ℝ` satisfies for every `T ≥ 1` and `η > 0` an eventual bound
`|r t| / t ^ (d - 1) ≤ C₁ / T + C₂ * (√η + η)` (with `C₂ ≥ 0` and `C₁, C₂` independent of `T, η`),
then **`r =o[atTop] (fun t => t ^ (d - 1))`**! -/
theorem local_law_of_good_bad_split {d : ℕ} {r : ℝ → ℝ} {C₁ C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (hsplit : ∀ T : ℝ, 1 ≤ T → ∀ η : ℝ, 0 < η →
      ∀ᶠ t in atTop, |r t| / t ^ (d - 1) ≤ C₁ / T + C₂ * (Real.sqrt η + η)) :
    r =o[atTop] (fun t : ℝ => t ^ (d - 1)) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  let T : ℝ := max 1 (2 * (|C₁| + 1) / ε)
  have hT1 : 1 ≤ T := le_max_left _ _
  have hT_pos : 0 < T := by linarith
  have hC1T : C₁ / T ≤ ε / 2 := by
    have hle : 2 * (|C₁| + 1) / ε ≤ T := le_max_right _ _
    have hmul := (div_le_iff₀ hε).mp hle
    have hC1_le : C₁ ≤ |C₁| := le_abs_self C₁
    rw [div_le_iff₀ hT_pos]
    linarith
  let α : ℝ := min 1 (ε / (4 * (C₂ + 1)))
  have hα_pos : 0 < α := lt_min zero_lt_one (by positivity)
  have hα_le1 : α ≤ 1 := min_le_left _ _
  let η : ℝ := α ^ 2
  have hη_pos : 0 < η := sq_pos_of_pos hα_pos
  have hC2η : C₂ * (Real.sqrt η + η) ≤ ε / 2 := by
    have hsq : Real.sqrt η = α := Real.sqrt_sq hα_pos.le
    have hα2 : η ≤ α := by dsimp only [η]; nlinarith
    have hα_bd : α ≤ ε / (4 * (C₂ + 1)) := min_le_right _ _
    have hmul : α * (4 * (C₂ + 1)) ≤ ε := (le_div_iff₀ (by positivity)).mp hα_bd
    rw [hsq]
    nlinarith
  filter_upwards [hsplit T hT1 η hη_pos, eventually_ge_atTop (1 : ℝ)] with t ht ht1
  have htd_pos : 0 < t ^ (d - 1) := pow_pos (by linarith) _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos htd_pos]
  have hle : |r t| / t ^ (d - 1) ≤ ε := by linarith
  exact (div_le_iff₀ htd_pos).mp hle

/-- **Section 17.4 Collar-Cutoff Upgrade to Boundary-Smooth Weights (lines 2875–2898)**:
Let `R : (V d → ℝ) → ℝ → ℝ` be an additive remainder functional (`R (ψ₁ + ψ₂) t = R ψ₁ t + R ψ₂ t`).
Suppose a smooth weight `ψ : V d → ℝ` can be decomposed for every `ε > 0` as `ψ = ψ_int + φ` where:
1. `R ψ_int =o[atTop] (fun t => t ^ (d - 1))` (interior dominated convergence);
2. `∀ᶠ t in atTop, |R φ t| / t ^ (d - 1) ≤ C₀ * ε` (uniform collar bound, Eq. 17.6).
Then **`R ψ =o[atTop] (fun t => t ^ (d - 1))`**! -/
theorem weighted_law_of_collar_bound {d : ℕ} {R : (V d → ℝ) → ℝ → ℝ}
    (hadd : ∀ ψ₁ ψ₂ t, R (ψ₁ + ψ₂) t = R ψ₁ t + R ψ₂ t)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (ψ : V d → ℝ)
    (hdecomp : ∀ ε : ℝ, 0 < ε → ∃ ψ_int φ : V d → ℝ,
      ψ = ψ_int + φ ∧
      R ψ_int =o[atTop] (fun t : ℝ => t ^ (d - 1)) ∧
      ∀ᶠ t in atTop, |R φ t| / t ^ (d - 1) ≤ C₀ * ε) :
    R ψ =o[atTop] (fun t : ℝ => t ^ (d - 1)) := by
  rw [Asymptotics.isLittleO_iff]
  intro η hη
  let ε : ℝ := η / (2 * (C₀ + 1))
  have hε : 0 < ε := by positivity
  have hC₀ε : C₀ * ε ≤ η / 2 := by
    dsimp only [ε]
    have hle : C₀ / (C₀ + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    calc C₀ * (η / (2 * (C₀ + 1))) = (C₀ / (C₀ + 1)) * (η / 2) := by field_simp
      _ ≤ 1 * (η / 2) := mul_le_mul_of_nonneg_right hle (by linarith)
      _ = η / 2 := one_mul _
  obtain ⟨ψ_int, φ, hψ, hint, hcol⟩ := hdecomp ε hε
  filter_upwards [(Asymptotics.isLittleO_iff.mp hint) (by linarith : 0 < η / 2), hcol,
    eventually_ge_atTop (1 : ℝ)] with t ht_int ht_col ht1
  have htd_pos : 0 < t ^ (d - 1) := pow_pos (by linarith) _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos htd_pos] at ht_int ⊢
  have hcol' : |R φ t| ≤ (C₀ * ε) * t ^ (d - 1) := (div_le_iff₀ htd_pos).mp ht_col
  rw [hψ, hadd]
  calc |R ψ_int t + R φ t| ≤ |R ψ_int t| + |R φ t| := abs_add_le _ _
    _ ≤ (η / 2) * t ^ (d - 1) + (C₀ * ε) * t ^ (d - 1) := add_le_add ht_int hcol'
    _ ≤ η * t ^ (d - 1) := by nlinarith

end LocalSpectralReduction

end Weyl.AuxBridge.TauberianStep
