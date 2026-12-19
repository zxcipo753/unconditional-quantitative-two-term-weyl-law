module

public import TwoTermWeylLawLean.Upgrade58.Schatten

@[expose] public section

noncomputable section

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm

open Set Filter MeasureTheory Asymptotics Metric BigOperators
open scoped Topology ComplexConjugate

/-! # Laplace resolution and separated reference bands in §13.4 -/
private lemma comp_sum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} [Fintype ι] (A : H →ₗ[ℂ] H) (B : ι → H →ₗ[ℂ] H) :
    A ∘ₗ (∑ i, B i) = ∑ i, A ∘ₗ B i := by
  ext x
  simp [LinearMap.sum_apply]

/-- Exact Laplace integral for the spectral gap `(s² - ν)⁻¹` (lines 2261–2267):
for `s² > R² ≥ ν`, `∫_{t > 0} e^{-t (s² - R²)} e^{t (ν - R²)} dt = (s² - ν)⁻¹`. -/
theorem laplace_spectral_gap_integral {s R ν : ℝ} (hgap : 0 < s ^ 2 - ν) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-t * (s ^ 2 - R ^ 2)) * Real.exp (t * (ν - R ^ 2)) =
      (s ^ 2 - ν)⁻¹ := by
  have hfun : (fun t : ℝ => Real.exp (-t * (s ^ 2 - R ^ 2)) * Real.exp (t * (ν - R ^ 2))) =
      (fun t : ℝ => Real.exp (-(s ^ 2 - ν) * t)) := by
    ext t
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hfun]
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hgap), mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]

/-- Spectral band data for a separated reference band `F` (`s_i > R`) and low-mode projection `P₁`
(`ν_j ≤ R²`) coupled via the boundary form identity `(s_i² - ν_j) ⟨g_i, f_j⟩ = -⟨Γ g_i, S₁ Γ f_j⟩`
(lines 2258–2268). -/
structure SeparatedBandData (H B : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
    (R : ℝ) where
  n₀ : ℕ
  n₁ : ℕ
  g : Fin n₀ → H
  f : Fin n₁ → H
  hg_orth : Orthonormal ℂ g
  hf_orth : Orthonormal ℂ f
  s : Fin n₀ → ℝ
  ν : Fin n₁ → ℝ
  hs_gt : ∀ i, R < s i
  hν_le : ∀ j, ν j ≤ R ^ 2
  Γ : H →ₗ[ℂ] B
  S₁ : B →ₗ[ℂ] B
  M : ℝ
  hM_nn : 0 ≤ M
  hS₁_bound : ∀ y : B, ‖S₁ y‖ ≤ M * ‖y‖
  hform : ∀ i j, (((s i) ^ 2 - ν j : ℝ) : ℂ) * inner ℂ (g i) (f j) =
    -inner ℂ (Γ (g i)) (S₁ (Γ (f j)))

/-- The rank-`n₀` band projection `F` onto `span {g_i}` and rank-`n₁` low-mode projection `P₁`
onto `span {f_j}` determine the cross block `F ∘ P₁ : H →ₗ[ℂ] H`. -/
def SeparatedBandData.crossBlock {H B : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
    {R : ℝ} (D : SeparatedBandData H B R) : H →ₗ[ℂ] H :=
  ∑ i : Fin D.n₀, ∑ j : Fin D.n₁,
    (inner ℂ (D.g i) (D.f j)) •
      ((LinearMap.toSpanSingleton ℂ H (D.g i)).comp (innerSL ℂ (D.f j)).toLinearMap)

/-- The time-dependent Laplace integrand operator `K(t) : H →ₗ[ℂ] H` from line 2262:
`K(t) = -(Γ F e^{-t(A₀ - R²)})^* S₁ (Γ e^{t(A₁ - R²)} P₁)`. -/
def SeparatedBandData.laplaceLeft {H B : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
    {R : ℝ} (D : SeparatedBandData H B R) (t : ℝ) : H →ₗ[ℂ] B :=
  ∑ i : Fin D.n₀,
    ((Real.exp (-t * ((D.s i) ^ 2 - R ^ 2)) : ℝ) : ℂ) •
      ((LinearMap.toSpanSingleton ℂ B (D.Γ (D.g i))).comp (innerSL ℂ (D.g i)).toLinearMap)

def SeparatedBandData.laplaceRight {H B : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
    {R : ℝ} (D : SeparatedBandData H B R) (t : ℝ) : H →ₗ[ℂ] B :=
  ∑ j : Fin D.n₁,
    ((Real.exp (t * (D.ν j - R ^ 2)) : ℝ) : ℂ) •
      ((LinearMap.toSpanSingleton ℂ B (D.Γ (D.f j))).comp (innerSL ℂ (D.f j)).toLinearMap)

/-- **Exact Laplace Trace Identity (lines 2261–2267)**:
For ANY operator `U : H →ₗ[ℂ] H`, the trace pairing `Re Tr(U^* (F P₁))` equals the Laplace
integral `-∫_0^∞ Re Tr(U^* (laplaceLeft t)^* S₁ (laplaceRight t)) dt`! -/
theorem SeparatedBandData.laplace_formula {H B : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
    {R : ℝ} (hR : 0 ≤ R) (D : SeparatedBandData H B R) (U : H →ₗ[ℂ] H) :
    IntegrableOn (fun t : ℝ =>
      (LinearMap.trace ℂ H
        (LinearMap.adjoint U ∘ₗ
          (-(LinearMap.adjoint (D.laplaceLeft t) ∘ₗ (D.S₁ ∘ₗ D.laplaceRight t))))).re)
      (Ioi 0) volume ∧
    (LinearMap.trace ℂ H (LinearMap.adjoint U ∘ₗ D.crossBlock)).re =
      ∫ t in Ioi (0 : ℝ),
        (LinearMap.trace ℂ H
          (LinearMap.adjoint U ∘ₗ
            (-(LinearMap.adjoint (D.laplaceLeft t) ∘ₗ (D.S₁ ∘ₗ D.laplaceRight t))))).re := by
  have hgap_pos : ∀ i j, 0 < (D.s i) ^ 2 - D.ν j := fun i j => by
    have hsi : R < D.s i := D.hs_gt i
    have hsq : R ^ 2 < (D.s i) ^ 2 := by nlinarith
    linarith [D.hν_le j]
  -- Evaluate the trace of a rank-one map `x ↦ inner v x • u`: `Tr = inner v u`!
  have htr_rank1 : ∀ u v : H,
      LinearMap.trace ℂ H
        (LinearMap.adjoint U ∘ₗ
          ((LinearMap.toSpanSingleton ℂ H u).comp (innerSL ℂ v).toLinearMap)) =
        inner ℂ (U v) u := by
    intro u v
    let b := stdOrthonormalBasis ℂ H
    rw [trace_eq_sum_inner_orthonormal b]
    have hsum : ∑ k, inner ℂ (b k) ((LinearMap.adjoint U ∘ₗ
        ((LinearMap.toSpanSingleton ℂ H u).comp (innerSL ℂ v).toLinearMap)) (b k)) =
        ∑ k, inner ℂ v (b k) * inner ℂ (U (b k)) u := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
        LinearMap.toSpanSingleton_apply, map_smul, inner_smul_right,
        LinearMap.adjoint_inner_right]
    rw [hsum]
    conv_rhs => rw [← b.sum_repr v]
    rw [map_sum, sum_inner]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, inner_smul_left, OrthonormalBasis.repr_apply_apply, inner_conj_symm]
  -- LHS expansion: `∑_{i, j} Re(⟨g_i, f_j⟩ ⟨U f_j, g_i⟩)`
  have hLHS : (LinearMap.trace ℂ H (LinearMap.adjoint U ∘ₗ D.crossBlock)).re =
      ∑ i : Fin D.n₀, ∑ j : Fin D.n₁,
        (inner ℂ (D.g i) (D.f j) * inner ℂ (U (D.f j)) (D.g i)).re := by
    unfold SeparatedBandData.crossBlock
    simp only [comp_sum, LinearMap.comp_smul, map_sum, map_smul, smul_eq_mul,
      Complex.re_sum, htr_rank1]
  -- Integrand expansion at time `t`:
  have hRHS_pt : ∀ t : ℝ,
      (LinearMap.trace ℂ H
        (LinearMap.adjoint U ∘ₗ
          (-(LinearMap.adjoint (D.laplaceLeft t) ∘ₗ (D.S₁ ∘ₗ D.laplaceRight t))))).re =
      ∑ i : Fin D.n₀, ∑ j : Fin D.n₁,
        (Real.exp (-t * ((D.s i) ^ 2 - R ^ 2)) * Real.exp (t * (D.ν j - R ^ 2))) *
          ((-inner ℂ (D.Γ (D.g i)) (D.S₁ (D.Γ (D.f j)))) * inner ℂ (U (D.f j)) (D.g i)).re := by
    intro t
    -- Express `adjoint (laplaceLeft t)` explicitly:
    have hadjL : LinearMap.adjoint (D.laplaceLeft t) =
        ∑ i : Fin D.n₀,
          ((Real.exp (-t * ((D.s i) ^ 2 - R ^ 2)) : ℝ) : ℂ) •
            ((LinearMap.toSpanSingleton ℂ H (D.g i)).comp (innerSL ℂ (D.Γ (D.g i))).toLinearMap) := by
      ext y
      refine ext_inner_left ℂ fun x => ?_
      rw [LinearMap.adjoint_inner_right]
      simp only [SeparatedBandData.laplaceLeft, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
        LinearMap.toSpanSingleton_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_conj_symm]
      ring
    have hprod : -(LinearMap.adjoint (D.laplaceLeft t) ∘ₗ (D.S₁ ∘ₗ D.laplaceRight t)) =
        ∑ i : Fin D.n₀, ∑ j : Fin D.n₁,
          (((Real.exp (-t * ((D.s i) ^ 2 - R ^ 2)) * Real.exp (t * (D.ν j - R ^ 2)) : ℝ) : ℂ) *
            (-inner ℂ (D.Γ (D.g i)) (D.S₁ (D.Γ (D.f j))))) •
            ((LinearMap.toSpanSingleton ℂ H (D.g i)).comp (innerSL ℂ (D.f j)).toLinearMap) := by
      ext x
      rw [hadjL]
      simp only [SeparatedBandData.laplaceRight, LinearMap.neg_apply, LinearMap.comp_apply,
        LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
        innerSL_apply_apply, LinearMap.toSpanSingleton_apply]
      simp only [map_sum, map_smul, inner_sum, inner_smul_right, Finset.sum_smul,
        Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [Complex.ofReal_mul, smul_smul, ← neg_smul]
      congr 1
      ring
    rw [hprod]
    simp only [comp_sum, LinearMap.comp_smul, map_sum, map_smul, smul_eq_mul,
      Complex.re_sum, htr_rank1]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  simp_rw [hRHS_pt]
  have hint_term : ∀ i j, IntegrableOn (fun t : ℝ =>
      (Real.exp (-t * ((D.s i) ^ 2 - R ^ 2)) * Real.exp (t * (D.ν j - R ^ 2))) *
        ((-inner ℂ (D.Γ (D.g i)) (D.S₁ (D.Γ (D.f j)))) * inner ℂ (U (D.f j)) (D.g i)).re)
      (Ioi 0) volume := by
    intro i j
    have hfun : (fun t : ℝ => Real.exp (-t * ((D.s i) ^ 2 - R ^ 2)) *
        Real.exp (t * (D.ν j - R ^ 2))) =
        (fun t : ℝ => Real.exp (-((D.s i) ^ 2 - D.ν j) * t)) := by
      ext t; rw [← Real.exp_add]; congr 1; ring
    simp_rw [congrFun hfun]
    exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (hgap_pos i j)) 0).mul_const _
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_term i j, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_term i j]
  rw [hLHS]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint_term i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_mul_const, laplace_spectral_gap_integral (hgap_pos i j)]
  have hgf : inner ℂ (D.g i) (D.f j) =
      ((((D.s i) ^ 2 - D.ν j)⁻¹ : ℝ) : ℂ) * (-inner ℂ (D.Γ (D.g i)) (D.S₁ (D.Γ (D.f j)))) := by
    have hf := D.hform i j
    rw [← hf, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (hgap_pos i j).ne',
      Complex.ofReal_one, one_mul]
  rw [hgf, mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Hilbert–Schmidt norm bound for `laplaceLeft t` with spectral gap `gap > 0`. -/
lemma SeparatedBandData.hsNorm_laplaceLeft_le {H B : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
    {R : ℝ} (D : SeparatedBandData H B R) {gap : ℝ}
    (hgap : ∀ i, gap ≤ (D.s i) ^ 2 - R ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    hsNorm (D.laplaceLeft t) ≤
      Real.exp (-t * gap) * Real.sqrt (∑ i : Fin D.n₀, ‖D.Γ (D.g i)‖ ^ 2) := by
  -- Compute `hsNorm (laplaceLeft t)² = ∑_i e^{-2 t (s_i² - R²)} ‖Γ g_i‖²` directly!
  let b := stdOrthonormalBasis ℂ H
  have hsq : (hsNorm (D.laplaceLeft t)) ^ 2 =
      ∑ i : Fin D.n₀, (Real.exp (-t * ((D.s i) ^ 2 - R ^ 2))) ^ 2 * ‖D.Γ (D.g i)‖ ^ 2 := by
    rw [hsNorm_sq_eq_sum_norm_sq b]
    -- Expand `∑_k ‖L (b k)‖² = ∑_k ⟨L b_k, L b_k⟩` and swap sums using `hg_orth`!
    have hinner_eq : ∀ k, (‖D.laplaceLeft t (b k)‖ ^ 2 : ℝ) =
        (∑ i : Fin D.n₀, ∑ i' : Fin D.n₀,
          (((Real.exp (-t * ((D.s i) ^ 2 - R ^ 2)) * Real.exp (-t * ((D.s i') ^ 2 - R ^ 2)) : ℝ) : ℂ) *
            inner ℂ (D.g i') (b k) * inner ℂ (b k) (D.g i) *
            inner ℂ (D.Γ (D.g i)) (D.Γ (D.g i')))).re := by
      intro k
      have h1 : inner ℂ (D.laplaceLeft t (b k)) (D.laplaceLeft t (b k)) =
          ∑ i : Fin D.n₀, ∑ i' : Fin D.n₀,
            (((Real.exp (-t * ((D.s i) ^ 2 - R ^ 2)) * Real.exp (-t * ((D.s i') ^ 2 - R ^ 2)) : ℝ) : ℂ) *
              inner ℂ (D.g i') (b k) * inner ℂ (b k) (D.g i) *
              inner ℂ (D.Γ (D.g i)) (D.Γ (D.g i'))) := by
        simp only [SeparatedBandData.laplaceLeft, LinearMap.sum_apply, LinearMap.smul_apply,
          LinearMap.comp_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
          LinearMap.toSpanSingleton_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
          Complex.conj_ofReal, Complex.ofReal_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
        rw [inner_conj_symm]
        ring
      have hre := congrArg Complex.re h1
      rw [inner_self_eq_norm_sq_to_K] at hre
      simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re] at hre
      exact hre
    simp_rw [hinner_eq]
    rw [← Complex.re_sum, Finset.sum_comm]
    have hparseval : ∀ i i' : Fin D.n₀,
        ∑ k, inner ℂ (D.g i') (b k) * inner ℂ (b k) (D.g i) = inner ℂ (D.g i') (D.g i) := by
      intro i i'
      conv_rhs => rw [← b.sum_repr (D.g i)]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [inner_smul_right, OrthonormalBasis.repr_apply_apply, mul_comm]
    have htot : ∑ i : Fin D.n₀, ∑ k, ∑ i' : Fin D.n₀,
          (((Real.exp (-t * ((D.s i) ^ 2 - R ^ 2)) * Real.exp (-t * ((D.s i') ^ 2 - R ^ 2)) : ℝ) : ℂ) *
            inner ℂ (D.g i') (b k) * inner ℂ (b k) (D.g i) *
            inner ℂ (D.Γ (D.g i)) (D.Γ (D.g i'))) =
        ∑ i : Fin D.n₀,
          (((Real.exp (-t * ((D.s i) ^ 2 - R ^ 2))) ^ 2 * ‖D.Γ (D.g i)‖ ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm, Finset.sum_eq_single i]
      · simp_rw [show ∀ k,
          (((Real.exp (-t * ((D.s i) ^ 2 - R ^ 2)) * Real.exp (-t * ((D.s i) ^ 2 - R ^ 2)) : ℝ) : ℂ) *
            inner ℂ (D.g i) (b k) * inner ℂ (b k) (D.g i) *
            inner ℂ (D.Γ (D.g i)) (D.Γ (D.g i))) =
          (((Real.exp (-t * ((D.s i) ^ 2 - R ^ 2)) * Real.exp (-t * ((D.s i) ^ 2 - R ^ 2)) : ℝ) : ℂ) *
            inner ℂ (D.Γ (D.g i)) (D.Γ (D.g i))) *
            (inner ℂ (D.g i) (b k) * inner ℂ (b k) (D.g i)) by intro k; ring]
        rw [← Finset.mul_sum, hparseval i i]
        have hgi : inner ℂ (D.g i) (D.g i) = 1 := by
          rw [inner_self_eq_norm_sq_to_K, D.hg_orth.1 i]; simp
        rw [hgi, mul_one, inner_self_eq_norm_sq_to_K]
        simp only [Complex.coe_algebraMap, sq, Complex.ofReal_mul]
      · intro i' _ hi'
        simp_rw [show ∀ k,
          (((Real.exp (-t * ((D.s i) ^ 2 - R ^ 2)) * Real.exp (-t * ((D.s i') ^ 2 - R ^ 2)) : ℝ) : ℂ) *
            inner ℂ (D.g i') (b k) * inner ℂ (b k) (D.g i) *
            inner ℂ (D.Γ (D.g i)) (D.Γ (D.g i'))) =
          (((Real.exp (-t * ((D.s i) ^ 2 - R ^ 2)) * Real.exp (-t * ((D.s i') ^ 2 - R ^ 2)) : ℝ) : ℂ) *
            inner ℂ (D.Γ (D.g i)) (D.Γ (D.g i'))) *
            (inner ℂ (D.g i') (b k) * inner ℂ (b k) (D.g i)) by intro k; ring]
        rw [← Finset.mul_sum, hparseval i i', D.hg_orth.2 hi', mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [htot, Complex.re_sum]
    simp only [Complex.ofReal_re]
  have hle : (hsNorm (D.laplaceLeft t)) ^ 2 ≤
      (Real.exp (-t * gap) * Real.sqrt (∑ i : Fin D.n₀, ‖D.Γ (D.g i)‖ ^ 2)) ^ 2 := by
    rw [hsq, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hexp : Real.exp (-t * ((D.s i) ^ 2 - R ^ 2)) ≤ Real.exp (-t * gap) :=
      Real.exp_le_exp.mpr (by nlinarith [hgap i])
    have hexp_sq : (Real.exp (-t * ((D.s i) ^ 2 - R ^ 2))) ^ 2 ≤ (Real.exp (-t * gap)) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos _).le hexp 2
    exact mul_le_mul_of_nonneg_right hexp_sq (sq_nonneg _)
  nlinarith [hsNorm_nonneg (D.laplaceLeft t),
    mul_nonneg (Real.exp_pos (-t * gap)).le (Real.sqrt_nonneg (∑ i : Fin D.n₀, ‖D.Γ (D.g i)‖ ^ 2))]

/-- Hilbert–Schmidt norm bound for `laplaceRight t` (since `ν_j ≤ R²`, `e^{t(ν_j - R²)} ≤ 1`). -/
lemma SeparatedBandData.hsNorm_laplaceRight_le {H B : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
    {R : ℝ} (D : SeparatedBandData H B R) {t : ℝ} (ht : 0 ≤ t) :
    hsNorm (D.laplaceRight t) ≤ Real.sqrt (∑ j : Fin D.n₁, ‖D.Γ (D.f j)‖ ^ 2) := by
  let b := stdOrthonormalBasis ℂ H
  have hsq : (hsNorm (D.laplaceRight t)) ^ 2 =
      ∑ j : Fin D.n₁, (Real.exp (t * (D.ν j - R ^ 2))) ^ 2 * ‖D.Γ (D.f j)‖ ^ 2 := by
    rw [hsNorm_sq_eq_sum_norm_sq b]
    have hinner_eq : ∀ k, (‖D.laplaceRight t (b k)‖ ^ 2 : ℝ) =
        (∑ j : Fin D.n₁, ∑ j' : Fin D.n₁,
          (((Real.exp (t * (D.ν j - R ^ 2)) * Real.exp (t * (D.ν j' - R ^ 2)) : ℝ) : ℂ) *
            inner ℂ (D.f j') (b k) * inner ℂ (b k) (D.f j) *
            inner ℂ (D.Γ (D.f j)) (D.Γ (D.f j')))).re := by
      intro k
      have h1 : inner ℂ (D.laplaceRight t (b k)) (D.laplaceRight t (b k)) =
          ∑ j : Fin D.n₁, ∑ j' : Fin D.n₁,
            (((Real.exp (t * (D.ν j - R ^ 2)) * Real.exp (t * (D.ν j' - R ^ 2)) : ℝ) : ℂ) *
              inner ℂ (D.f j') (b k) * inner ℂ (b k) (D.f j) *
              inner ℂ (D.Γ (D.f j)) (D.Γ (D.f j'))) := by
        simp only [SeparatedBandData.laplaceRight, LinearMap.sum_apply, LinearMap.smul_apply,
          LinearMap.comp_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
          LinearMap.toSpanSingleton_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
          Complex.conj_ofReal, Complex.ofReal_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
        rw [inner_conj_symm]
        ring
      have hre := congrArg Complex.re h1
      rw [inner_self_eq_norm_sq_to_K] at hre
      simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re] at hre
      exact hre
    simp_rw [hinner_eq]
    rw [← Complex.re_sum, Finset.sum_comm]
    have hparseval : ∀ j j' : Fin D.n₁,
        ∑ k, inner ℂ (D.f j') (b k) * inner ℂ (b k) (D.f j) = inner ℂ (D.f j') (D.f j) := by
      intro j j'
      conv_rhs => rw [← b.sum_repr (D.f j)]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [inner_smul_right, OrthonormalBasis.repr_apply_apply, mul_comm]
    have htot : ∑ j : Fin D.n₁, ∑ k, ∑ j' : Fin D.n₁,
          (((Real.exp (t * (D.ν j - R ^ 2)) * Real.exp (t * (D.ν j' - R ^ 2)) : ℝ) : ℂ) *
            inner ℂ (D.f j') (b k) * inner ℂ (b k) (D.f j) *
            inner ℂ (D.Γ (D.f j)) (D.Γ (D.f j'))) =
        ∑ j : Fin D.n₁,
          (((Real.exp (t * (D.ν j - R ^ 2))) ^ 2 * ‖D.Γ (D.f j)‖ ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm, Finset.sum_eq_single j]
      · simp_rw [show ∀ k,
          (((Real.exp (t * (D.ν j - R ^ 2)) * Real.exp (t * (D.ν j - R ^ 2)) : ℝ) : ℂ) *
            inner ℂ (D.f j) (b k) * inner ℂ (b k) (D.f j) *
            inner ℂ (D.Γ (D.f j)) (D.Γ (D.f j))) =
          (((Real.exp (t * (D.ν j - R ^ 2)) * Real.exp (t * (D.ν j - R ^ 2)) : ℝ) : ℂ) *
            inner ℂ (D.Γ (D.f j)) (D.Γ (D.f j))) *
            (inner ℂ (D.f j) (b k) * inner ℂ (b k) (D.f j)) by intro k; ring]
        rw [← Finset.mul_sum, hparseval j j]
        have hfj : inner ℂ (D.f j) (D.f j) = 1 := by
          rw [inner_self_eq_norm_sq_to_K, D.hf_orth.1 j]; simp
        rw [hfj, mul_one, inner_self_eq_norm_sq_to_K]
        simp only [Complex.coe_algebraMap, sq, Complex.ofReal_mul]
      · intro j' _ hj'
        simp_rw [show ∀ k,
          (((Real.exp (t * (D.ν j - R ^ 2)) * Real.exp (t * (D.ν j' - R ^ 2)) : ℝ) : ℂ) *
            inner ℂ (D.f j') (b k) * inner ℂ (b k) (D.f j) *
            inner ℂ (D.Γ (D.f j)) (D.Γ (D.f j'))) =
          (((Real.exp (t * (D.ν j - R ^ 2)) * Real.exp (t * (D.ν j' - R ^ 2)) : ℝ) : ℂ) *
            inner ℂ (D.Γ (D.f j)) (D.Γ (D.f j'))) *
            (inner ℂ (D.f j') (b k) * inner ℂ (b k) (D.f j)) by intro k; ring]
        rw [← Finset.mul_sum, hparseval j j', D.hf_orth.2 hj', mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [htot, Complex.re_sum]
    simp only [Complex.ofReal_re]
  have hle : (hsNorm (D.laplaceRight t)) ^ 2 ≤ ∑ j : Fin D.n₁, ‖D.Γ (D.f j)‖ ^ 2 := by
    rw [hsq]
    refine Finset.sum_le_sum fun j _ => ?_
    have hexp : Real.exp (t * (D.ν j - R ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr (D.hν_le j)))
    have hsq1 : (Real.exp (t * (D.ν j - R ^ 2))) ^ 2 ≤ 1 := by nlinarith [Real.exp_pos (t * (D.ν j - R ^ 2))]
    calc (Real.exp (t * (D.ν j - R ^ 2))) ^ 2 * ‖D.Γ (D.f j)‖ ^ 2
        ≤ 1 * ‖D.Γ (D.f j)‖ ^ 2 := mul_le_mul_of_nonneg_right hsq1 (sq_nonneg _)
      _ = ‖D.Γ (D.f j)‖ ^ 2 := one_mul _
  exact Real.le_sqrt_of_sq_le hle

/-- **Section 13.4 Near-Band Hilbert–Schmidt Trace-Norm Bound (lines 2268–2274)**:
On a dyadic reference band `s_i ∈ (R + v, R + 2v]` (`v > 0`, `R > 0`), the spectral gap is
`≥ 2 R v`, giving:
`‖F P₁‖_{S_1} ≤ M * √(∑ ‖Γ g_i‖²) * √(∑ ‖Γ f_j‖²) / (2 R v)`! -/
theorem near_band_traceNorm_bound {H B : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
    {R v : ℝ} (hR : 0 < R) (hv : 0 < v) (D : SeparatedBandData H B R)
    (hband : ∀ i, R + v ≤ D.s i) :
    traceNorm D.crossBlock ≤
      D.M * (Real.sqrt (∑ i : Fin D.n₀, ‖D.Γ (D.g i)‖ ^ 2) *
        Real.sqrt (∑ j : Fin D.n₁, ‖D.Γ (D.f j)‖ ^ 2)) / (2 * R * v) := by
  have hgap : ∀ i, 2 * R * v ≤ (D.s i) ^ 2 - R ^ 2 := fun i => by
    have h1 := hband i
    nlinarith [sq_nonneg v]
  have hgap_pos : 0 < 2 * R * v := by positivity
  obtain ⟨U, hU, htr⟩ := exists_contraction_re_trace_eq_traceNorm D.crossBlock
  rw [← htr, (D.laplace_formula hR.le U).2]
  set C₀ : ℝ := D.M * (Real.sqrt (∑ i : Fin D.n₀, ‖D.Γ (D.g i)‖ ^ 2) *
      Real.sqrt (∑ j : Fin D.n₁, ‖D.Γ (D.f j)‖ ^ 2))
  have hpt : ∀ t ∈ Ioi (0 : ℝ),
      (LinearMap.trace ℂ H
        (LinearMap.adjoint U ∘ₗ
          (-(LinearMap.adjoint (D.laplaceLeft t) ∘ₗ (D.S₁ ∘ₗ D.laplaceRight t))))).re ≤
        C₀ * Real.exp (-(2 * R * v) * t) := by
    intro t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    calc (LinearMap.trace ℂ H
            (LinearMap.adjoint U ∘ₗ
              (-(LinearMap.adjoint (D.laplaceLeft t) ∘ₗ (D.S₁ ∘ₗ D.laplaceRight t))))).re
        ≤ traceNorm (-(LinearMap.adjoint (D.laplaceLeft t) ∘ₗ (D.S₁ ∘ₗ D.laplaceRight t))) :=
            re_trace_adjoint_comp_le_traceNorm _ U hU
      _ = traceNorm (LinearMap.adjoint (D.laplaceLeft t) ∘ₗ (D.S₁ ∘ₗ D.laplaceRight t)) :=
            traceNorm_neg _
      _ ≤ hsNorm (LinearMap.adjoint (D.laplaceLeft t)) * hsNorm (D.S₁ ∘ₗ D.laplaceRight t) :=
            traceNorm_comp_le_hs_mul_hs _ _
      _ ≤ (Real.exp (-t * (2 * R * v)) * Real.sqrt (∑ i, ‖D.Γ (D.g i)‖ ^ 2)) *
            (D.M * Real.sqrt (∑ j, ‖D.Γ (D.f j)‖ ^ 2)) := by
          have hL_adj : hsNorm (LinearMap.adjoint (D.laplaceLeft t)) = hsNorm (D.laplaceLeft t) := by
            unfold hsNorm
            rw [LinearMap.adjoint_adjoint, trace_comp_comm]
          have hR_op : hsNorm (D.S₁ ∘ₗ D.laplaceRight t) ≤ D.M * hsNorm (D.laplaceRight t) := by
            let b := stdOrthonormalBasis ℂ H
            have hsq : (hsNorm (D.S₁ ∘ₗ D.laplaceRight t)) ^ 2 ≤
                (D.M * hsNorm (D.laplaceRight t)) ^ 2 := by
              rw [hsNorm_sq_eq_sum_norm_sq b, mul_pow, hsNorm_sq_eq_sum_norm_sq b, Finset.mul_sum]
              refine Finset.sum_le_sum fun k _ => ?_
              simp only [LinearMap.comp_apply]
              have hk := D.hS₁_bound (D.laplaceRight t (b k))
              nlinarith [norm_nonneg (D.S₁ (D.laplaceRight t (b k))),
                norm_nonneg (D.laplaceRight t (b k)), D.hM_nn]
            nlinarith [hsNorm_nonneg (D.S₁ ∘ₗ D.laplaceRight t),
              mul_nonneg D.hM_nn (hsNorm_nonneg (D.laplaceRight t))]
          rw [hL_adj]
          exact mul_le_mul (D.hsNorm_laplaceLeft_le hgap ht0)
            (hR_op.trans (mul_le_mul_of_nonneg_left (D.hsNorm_laplaceRight_le ht0) D.hM_nn))
            (hsNorm_nonneg _) (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))
      _ = C₀ * Real.exp (-(2 * R * v) * t) := by dsimp only [C₀]; ring_nf
  -- Integrate `C₀ * exp(-(2 R v) t)` over `Ioi 0`!
  have hint_RHS : IntegrableOn (fun t : ℝ => C₀ * Real.exp (-(2 * R * v) * t)) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hgap_pos) 0).const_mul C₀
  have hint_LHS := (D.laplace_formula hR.le U).1
  have hint_le : ∫ t in Ioi (0 : ℝ),
        (LinearMap.trace ℂ H
          (LinearMap.adjoint U ∘ₗ
            (-(LinearMap.adjoint (D.laplaceLeft t) ∘ₗ (D.S₁ ∘ₗ D.laplaceRight t))))).re ≤
      ∫ t in Ioi (0 : ℝ), C₀ * Real.exp (-(2 * R * v) * t) :=
    setIntegral_mono_on hint_LHS hint_RHS measurableSet_Ioi hpt
  rw [integral_const_mul] at hint_le
  have hexp_int : ∫ t in Ioi (0 : ℝ), Real.exp (-(2 * R * v) * t) = (2 * R * v)⁻¹ := by
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hgap_pos), mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]
  rw [hexp_int, ← div_eq_mul_inv] at hint_le
  exact hint_le

/-- **Section 13.4 Far-Band Multiplicative Trace Bound (lines 2276–2282)**:
For `v > R > 0`, using the multiplicative trace operator bound `‖Γ F‖_op ≤ C_tr * √v` (instead of
Hilbert–Schmidt!) together with `‖Γ P₁‖_{S_1} ≤ √(n₁) * √(∑ ‖Γ f_j‖²)` and spectral gap `≥ v²`:
`‖F P₁‖_{S_1} ≤ M * C_tr * √(n₁) * √(∑ ‖Γ f_j‖²) / v^(3/2)` — completely avoiding any
high-dimensional divergence for ALL `d ≥ 2`! -/
theorem far_band_traceNorm_bound {H B : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
    {R v C_tr : ℝ} (hR : 0 < R) (hv : 0 < v) (hCtr : 0 ≤ C_tr)
    (D : SeparatedBandData H B R)
    (hband : ∀ i, R + v ≤ D.s i)
    (hmult_trace : ∀ c : Fin D.n₀ → ℂ,
      ‖D.Γ (∑ i, c i • D.g i)‖ ≤ C_tr * Real.sqrt v * Real.sqrt (∑ i, ‖c i‖ ^ 2)) :
    traceNorm D.crossBlock ≤
      D.M * C_tr * Real.sqrt (D.n₁ : ℝ) * Real.sqrt (∑ j : Fin D.n₁, ‖D.Γ (D.f j)‖ ^ 2) *
        v ^ (-(3 : ℝ) / 2) := by
  have hgap : ∀ i, v ^ 2 ≤ (D.s i) ^ 2 - R ^ 2 := fun i => by
    have h1 := hband i
    nlinarith [mul_pos hR hv]
  have hv2_pos : 0 < v ^ 2 := sq_pos_of_pos hv
  -- Operator norm bound `‖laplaceLeft t x‖ ≤ C_tr * √v * e^{-v² t} * ‖x‖`!
  have hL_op : ∀ t ≥ 0, ∀ x : H,
      ‖D.laplaceLeft t x‖ ≤ C_tr * Real.sqrt v * Real.exp (-t * v ^ 2) * ‖x‖ := by
    intro t ht x
    let c : Fin D.n₀ → ℂ := fun i =>
      ((Real.exp (-t * ((D.s i) ^ 2 - R ^ 2)) : ℝ) : ℂ) * inner ℂ (D.g i) x
    have hLx : D.laplaceLeft t x = D.Γ (∑ i, c i • D.g i) := by
      simp only [SeparatedBandData.laplaceLeft, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
        LinearMap.toSpanSingleton_apply, map_sum, map_smul, c, smul_smul]
    rw [hLx]
    have h1 := hmult_trace c
    have hc_sum : ∑ i : Fin D.n₀, ‖c i‖ ^ 2 ≤ (Real.exp (-t * v ^ 2)) ^ 2 * ‖x‖ ^ 2 := by
      have hbessel : ∑ i : Fin D.n₀, ‖inner ℂ (D.g i) x‖ ^ 2 ≤ ‖x‖ ^ 2 :=
        D.hg_orth.sum_inner_products_le x
      calc ∑ i : Fin D.n₀, ‖c i‖ ^ 2
          = ∑ i : Fin D.n₀, (Real.exp (-t * ((D.s i) ^ 2 - R ^ 2))) ^ 2 * ‖inner ℂ (D.g i) x‖ ^ 2 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [c, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
        _ ≤ ∑ i : Fin D.n₀, (Real.exp (-t * v ^ 2)) ^ 2 * ‖inner ℂ (D.g i) x‖ ^ 2 := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hexp := Real.exp_le_exp.mpr (show -t * ((D.s i) ^ 2 - R ^ 2) ≤ -t * v ^ 2 by
                nlinarith [hgap i])
              exact mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (Real.exp_pos _).le hexp 2) (sq_nonneg _)
        _ = (Real.exp (-t * v ^ 2)) ^ 2 * ∑ i : Fin D.n₀, ‖inner ℂ (D.g i) x‖ ^ 2 := by
              rw [← Finset.mul_sum]
        _ ≤ (Real.exp (-t * v ^ 2)) ^ 2 * ‖x‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hbessel (sq_nonneg _)
    have hsqrt_le : Real.sqrt (∑ i, ‖c i‖ ^ 2) ≤ Real.exp (-t * v ^ 2) * ‖x‖ := by
      calc Real.sqrt (∑ i, ‖c i‖ ^ 2)
          ≤ Real.sqrt ((Real.exp (-t * v ^ 2) * ‖x‖) ^ 2) := by
              rw [mul_pow]; exact Real.sqrt_le_sqrt hc_sum
        _ = Real.exp (-t * v ^ 2) * ‖x‖ :=
              Real.sqrt_sq (mul_nonneg (Real.exp_pos _).le (norm_nonneg x))
    calc ‖D.Γ (∑ i, c i • D.g i)‖
        ≤ C_tr * Real.sqrt v * Real.sqrt (∑ i, ‖c i‖ ^ 2) := h1
      _ ≤ C_tr * Real.sqrt v * (Real.exp (-t * v ^ 2) * ‖x‖) :=
            mul_le_mul_of_nonneg_left hsqrt_le (mul_nonneg hCtr (Real.sqrt_nonneg v))
      _ = C_tr * Real.sqrt v * Real.exp (-t * v ^ 2) * ‖x‖ := by ring
  -- Trace-norm bound on `laplaceRight t`: factor through `P₁` of rank `n₁`!
  -- `laplaceRight t = laplaceRight t ∘ P₁`, and `‖P₁‖_{S_2} = √n₁`!
  let P₁ : H →ₗ[ℂ] H :=
    ∑ j : Fin D.n₁, (LinearMap.toSpanSingleton ℂ H (D.f j)).comp (innerSL ℂ (D.f j)).toLinearMap
  have hR_factor : ∀ t : ℝ, D.laplaceRight t = D.laplaceRight t ∘ₗ P₁ := by
    intro t
    ext x
    simp only [SeparatedBandData.laplaceRight, P₁, LinearMap.comp_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
      LinearMap.toSpanSingleton_apply, inner_sum, inner_smul_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    rw [Finset.sum_eq_single j]
    · have hfj : inner ℂ (D.f j) (D.f j) = 1 := by
        rw [inner_self_eq_norm_sq_to_K, D.hf_orth.1 j]; simp
      rw [hfj, mul_one]
    · intro j' _ hj'
      rw [D.hf_orth.2 (Ne.symm hj'), mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hP1_hs : hsNorm P₁ = Real.sqrt (D.n₁ : ℝ) := by
    let b := stdOrthonormalBasis ℂ H
    rw [hsNorm_eq_sqrt_sum_norm_sq b]
    congr 1
    have hinner_eq : ∀ k, (‖P₁ (b k)‖ ^ 2 : ℝ) = ∑ j : Fin D.n₁, ‖inner ℂ (D.f j) (b k)‖ ^ 2 := by
      intro k
      have h1 : inner ℂ (P₁ (b k)) (P₁ (b k)) =
          ∑ j : Fin D.n₁, ((‖inner ℂ (D.f j) (b k)‖ ^ 2 : ℝ) : ℂ) := by
        simp only [P₁, LinearMap.sum_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
          innerSL_apply_apply, LinearMap.toSpanSingleton_apply, sum_inner, inner_sum,
          inner_smul_left, inner_smul_right, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single j]
        · have hfj : inner ℂ (D.f j) (D.f j) = 1 := by
            rw [inner_self_eq_norm_sq_to_K, D.hf_orth.1 j]; simp
          rw [hfj, mul_one, mul_comm, Complex.conj_mul', Complex.ofReal_pow]
        · intro j' _ hj'
          rw [D.hf_orth.2 hj', mul_zero, mul_zero]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      have hre := congrArg Complex.re h1
      rw [inner_self_eq_norm_sq_to_K, Complex.re_sum] at hre
      simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re] at hre
      exact hre
    simp_rw [hinner_eq]
    rw [Finset.sum_comm]
    calc ∑ j : Fin D.n₁, ∑ k, ‖inner ℂ (D.f j) (b k)‖ ^ 2
        = ∑ j : Fin D.n₁, ‖D.f j‖ ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have hp := b.sum_sq_norm_inner_right (D.f j)
            simpa [norm_inner_symm] using hp
      _ = ∑ _j : Fin D.n₁, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun j _ => by rw [D.hf_orth.1 j, one_pow]
      _ = (D.n₁ : ℝ) := by simp
  have hR_tr : ∀ t ≥ 0, traceNorm (D.laplaceRight t) ≤
      Real.sqrt (D.n₁ : ℝ) * Real.sqrt (∑ j : Fin D.n₁, ‖D.Γ (D.f j)‖ ^ 2) := by
    intro t ht
    rw [hR_factor t]
    calc traceNorm (D.laplaceRight t ∘ₗ P₁)
        ≤ hsNorm (D.laplaceRight t) * hsNorm P₁ := traceNorm_comp_le_hs_mul_hs _ _
      _ = Real.sqrt (D.n₁ : ℝ) * hsNorm (D.laplaceRight t) := by rw [hP1_hs, mul_comm]
      _ ≤ Real.sqrt (D.n₁ : ℝ) * Real.sqrt (∑ j, ‖D.Γ (D.f j)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (D.hsNorm_laplaceRight_le ht) (Real.sqrt_nonneg _)
  -- Now bound `traceNorm D.crossBlock` via the Laplace integral!
  obtain ⟨U, hU, htr⟩ := exists_contraction_re_trace_eq_traceNorm D.crossBlock
  rw [← htr, (D.laplace_formula hR.le U).2]
  set C₁ : ℝ := D.M * C_tr * Real.sqrt v * Real.sqrt (D.n₁ : ℝ) *
      Real.sqrt (∑ j : Fin D.n₁, ‖D.Γ (D.f j)‖ ^ 2)
  have hpt_tn : ∀ t ≥ 0,
      traceNorm (-(LinearMap.adjoint (D.laplaceLeft t) ∘ₗ (D.S₁ ∘ₗ D.laplaceRight t))) ≤
        C₁ * Real.exp (-(v ^ 2) * t) := by
    intro t ht
    rw [traceNorm_neg]
    have hLadj_op := adjoint_norm_le (by positivity) (D.laplaceLeft t) (hL_op t ht)
    calc traceNorm (LinearMap.adjoint (D.laplaceLeft t) ∘ₗ (D.S₁ ∘ₗ D.laplaceRight t))
        ≤ (C_tr * Real.sqrt v * Real.exp (-t * v ^ 2)) *
            traceNorm (D.S₁ ∘ₗ D.laplaceRight t) :=
            traceNorm_comp_le_op_mul _ _ (by positivity) hLadj_op
      _ ≤ (C_tr * Real.sqrt v * Real.exp (-t * v ^ 2)) *
            (D.M * traceNorm (D.laplaceRight t)) :=
            mul_le_mul_of_nonneg_left
              (traceNorm_comp_le_op_mul D.S₁ (D.laplaceRight t) D.hM_nn D.hS₁_bound)
              (by positivity)
      _ ≤ (C_tr * Real.sqrt v * Real.exp (-t * v ^ 2)) *
            (D.M * (Real.sqrt (D.n₁ : ℝ) * Real.sqrt (∑ j, ‖D.Γ (D.f j)‖ ^ 2))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hR_tr t ht) D.hM_nn) (by positivity)
      _ = C₁ * Real.exp (-(v ^ 2) * t) := by dsimp only [C₁]; ring_nf
  have hpt : ∀ t ∈ Ioi (0 : ℝ),
      (LinearMap.trace ℂ H
        (LinearMap.adjoint U ∘ₗ
          (-(LinearMap.adjoint (D.laplaceLeft t) ∘ₗ (D.S₁ ∘ₗ D.laplaceRight t))))).re ≤
        C₁ * Real.exp (-(v ^ 2) * t) := fun t ht =>
    (re_trace_adjoint_comp_le_traceNorm _ U hU).trans (hpt_tn t ht.le)
  have hint_RHS : IntegrableOn (fun t : ℝ => C₁ * Real.exp (-(v ^ 2) * t)) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hv2_pos) 0).const_mul C₁
  have hint_LHS := (D.laplace_formula hR.le U).1
  have hint_le := setIntegral_mono_on hint_LHS hint_RHS measurableSet_Ioi hpt
  rw [integral_const_mul] at hint_le
  have hexp_int : ∫ t in Ioi (0 : ℝ), Real.exp (-(v ^ 2) * t) = (v ^ 2)⁻¹ := by
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hv2_pos), mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]
  rw [hexp_int] at hint_le
  have hv_pow : Real.sqrt v * (v ^ 2)⁻¹ = v ^ (-(3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast v 2, ← Real.rpow_neg hv.le, ← Real.rpow_add hv]
    congr 1; norm_num
  calc ∫ t in Ioi (0 : ℝ),
        (LinearMap.trace ℂ H
          (LinearMap.adjoint U ∘ₗ
            (-(LinearMap.adjoint (D.laplaceLeft t) ∘ₗ (D.S₁ ∘ₗ D.laplaceRight t))))).re
      ≤ C₁ * (v ^ 2)⁻¹ := hint_le
    _ = D.M * C_tr * Real.sqrt (D.n₁ : ℝ) * Real.sqrt (∑ j : Fin D.n₁, ‖D.Γ (D.f j)‖ ^ 2) *
          (Real.sqrt v * (v ^ 2)⁻¹) := by dsimp only [C₁]; ring
    _ = D.M * C_tr * Real.sqrt (D.n₁ : ℝ) * Real.sqrt (∑ j : Fin D.n₁, ‖D.Γ (D.f j)‖ ^ 2) *
          v ^ (-(3 : ℝ) / 2) := by rw [hv_pow]


end Weyl.Upgrade58.NonlocalRobinTraceNorm
