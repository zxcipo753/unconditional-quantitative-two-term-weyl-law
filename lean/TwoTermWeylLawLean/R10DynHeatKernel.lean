module

public import TwoTermWeylLawLean.R10DynResBase
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric BigOperators
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate RealInnerProductSpace

namespace Weyl.Dyn

open Dirichlet Boundary GaussDiv

variable {d n : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d}

private theorem contDiff_deriv_infty' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → F} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (deriv g) := by
  have heq : deriv g = fun x => fderiv ℝ g x 1 := funext fun _ => rfl
  rw [heq]
  exact (hg.fderiv_right (by simp)).clm_apply contDiff_const

private theorem contDiff_iteratedDeriv_infty' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → F} (hg : ContDiff ℝ ∞ g) (r : ℕ) : ContDiff ℝ ∞ (iteratedDeriv r g) := by
  induction r with
  | zero => simpa [iteratedDeriv_zero] using hg
  | succ r ih => rw [iteratedDeriv_succ]; exact contDiff_deriv_infty' ih

/-! ## Section 1: Complex heat semigroup `cHeatOp`, HS bound, and exact Duhamel identity -/

/-- Complex heat spectral multiplier `exp(-α * μ_j)`. -/
def cHeatMul (S : Spectrum d) (α : ℂ) (j : ℕ) : ℂ :=
  Complex.exp (-α * (S.μ j : ℂ))

theorem norm_cHeatMul (S : Spectrum d) (α : ℂ) (j : ℕ) :
    ‖cHeatMul S α j‖ = Real.exp (-α.re * S.μ j) := by
  unfold cHeatMul
  rw [Complex.norm_exp]
  congr 1
  simp

theorem norm_cHeatMul_le_one (hS : BasisFor Ω D 0 S) {α : ℂ} (hα : 0 ≤ α.re) (j : ℕ) :
    ‖cHeatMul S α j‖ ≤ 1 := by
  rw [norm_cHeatMul]
  exact Real.exp_le_one_iff.mpr (by nlinarith [eigenvalue_nonneg_partition hS j])

theorem cHeatMul_zero (S : Spectrum d) (j : ℕ) : cHeatMul S 0 j = 1 := by
  simp [cHeatMul]

theorem cHeatMul_add (S : Spectrum d) (α₁ α₂ : ℂ) (j : ℕ) :
    cHeatMul S (α₁ + α₂) j = cHeatMul S α₁ j * cHeatMul S α₂ j := by
  unfold cHeatMul
  rw [← Complex.exp_add]
  congr 1; ring

theorem cHeatMul_conj (S : Spectrum d) (α : ℂ) (j : ℕ) :
    cHeatMul S (conj α) j = conj (cHeatMul S α j) := by
  unfold cHeatMul
  rw [← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal]

/-- Complex heat semigroup `e^{-α A}` on `Space Ω` for `0 ≤ α.re`. -/
def cHeatOp (hS : BasisFor Ω D 0 S) (α : ℂ) (hα : 0 ≤ α.re) : Space Ω →L[ℂ] Space Ω :=
  specMulOp hS (cHeatMul S α) 1 zero_le_one (norm_cHeatMul_le_one hS hα)

theorem coeff_cHeatOp (hS : BasisFor Ω D 0 S) {α : ℂ} (hα : 0 ≤ α.re) (u : Space Ω) (j : ℕ) :
    coeff hS (cHeatOp hS α hα u) j = cHeatMul S α j * coeff hS u j :=
  coeff_specMulOp hS _ _ _ _ u j

theorem opNorm_cHeatOp_le (hS : BasisFor Ω D 0 S) {α : ℂ} (hα : 0 ≤ α.re) :
    ‖cHeatOp hS α hα‖ ≤ 1 :=
  opNorm_specMulOp_le hS _ _ _ _

theorem cHeatOp_zero (hS : BasisFor Ω D 0 S) :
    cHeatOp hS 0 (by simp) = ContinuousLinearMap.id ℂ (Space Ω) := by
  refine ContinuousLinearMap.ext fun u => ?_
  apply (hilbertBasis hS).repr.injective
  ext j
  change coeff hS (cHeatOp hS 0 _ u) j = coeff hS u j
  rw [coeff_cHeatOp, cHeatMul_zero, one_mul]

theorem cHeatOp_add (hS : BasisFor Ω D 0 S) {α₁ α₂ : ℂ} (h₁ : 0 ≤ α₁.re) (h₂ : 0 ≤ α₂.re) :
    cHeatOp hS (α₁ + α₂) (by rw [Complex.add_re]; linarith) =
      (cHeatOp hS α₁ h₁).comp (cHeatOp hS α₂ h₂) := by
  refine ContinuousLinearMap.ext fun u => ?_
  apply (hilbertBasis hS).repr.injective
  ext j
  change coeff hS (cHeatOp hS (α₁ + α₂) _ u) j = coeff hS (cHeatOp hS α₁ h₁ (cHeatOp hS α₂ h₂ u)) j
  rw [coeff_cHeatOp, coeff_cHeatOp, coeff_cHeatOp, cHeatMul_add, mul_assoc]

theorem cHeatOp_adjoint (hS : BasisFor Ω D 0 S) {α : ℂ} (hα : 0 ≤ α.re) :
    (cHeatOp hS α hα).adjoint = cHeatOp hS (conj α) (by simpa using hα) := by
  refine ContinuousLinearMap.ext fun u => ?_
  apply (hilbertBasis hS).repr.injective
  ext j
  change coeff hS ((cHeatOp hS α hα).adjoint u) j = coeff hS (cHeatOp hS (conj α) _ u) j
  rw [coeff_eq_inner, ContinuousLinearMap.adjoint_inner_right, coeff_cHeatOp, coeff_eq_inner]
  have hmode : cHeatOp hS α hα (modeVec hS j) = cHeatMul S α j • modeVec hS j := by
    apply (hilbertBasis hS).repr.injective
    ext i
    change coeff hS (cHeatOp hS α hα (modeVec hS j)) i = coeff hS (cHeatMul S α j • modeVec hS j) i
    rw [coeff_cHeatOp, coeff_eq_inner, coeff_eq_inner, inner_smul_right]
    have ho := (orthonormal_iff_ite.mp (modeVec_orthonormal hS)) i j
    change cHeatMul S α i * inner ℂ (modeVec hS i) (modeVec hS j) =
      cHeatMul S α j * inner ℂ (modeVec hS i) (modeVec hS j)
    rw [ho]
    split_ifs with hij
    · subst hij; rfl
    · simp
  rw [hmode, inner_smul_left, cHeatMul_conj]

/-- Elementary bound: for every `m : ℕ` and `x ≥ 0`, `exp(-x) ≤ (3 * m!) / (1 + x)^m`! -/
theorem exp_neg_le_const_div_pow (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ (3 * (Nat.factorial m : ℝ)) / (1 + x) ^ m := by
  have hfac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ 1 + x by linarith) (m + 1)
  have hsingle : (1 + x) ^ m / (Nat.factorial m : ℝ) ≤ Real.exp (1 + x) :=
    (Finset.single_le_sum (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self m))).trans hsum
  have h1 : (1 + x) ^ m ≤ (Nat.factorial m : ℝ) * Real.exp (1 + x) := by
    have := (div_le_iff₀ hfac_pos).mp hsingle; linarith
  have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have h2 : Real.exp (1 + x) ≤ 3 * Real.exp x := by
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_right he3 (Real.exp_pos x).le
  have h3 : (1 + x) ^ m ≤ (3 * (Nat.factorial m : ℝ)) * Real.exp x := by
    calc (1 + x) ^ m ≤ (Nat.factorial m : ℝ) * Real.exp (1 + x) := h1
      _ ≤ (Nat.factorial m : ℝ) * (3 * Real.exp x) := mul_le_mul_of_nonneg_left h2 hfac_pos.le
      _ = (3 * (Nat.factorial m : ℝ)) * Real.exp x := by ring
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (1 + x) ^ m), Real.exp_neg,
    mul_comm, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos x)]
  exact h3

/-- Hilbert-Schmidt norm bound for the complex heat semigroup `cHeatOp hS α` when `0 < α.re ≤ 1`:
`hsNormSq hS (cHeatOp hS α _) ≤ C_d * B * (α.re) ^ (-d / 2)`! -/
theorem cHeatOp_isHS_bound (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω D : Set (V d)} {S : Spectrum d} (_hΩ : Domain Ω) (_hD : Partition Ω D)
        (hS : BasisFor Ω D 0 S) {B : ℝ},
        0 < B → (∀ r : ℝ, 0 ≤ r → count S.μ .closed 1 r ≤ B * (1 + r) ^ d) →
        ∀ {α : ℂ} (hα_pos : 0 < α.re), α.re ≤ 1 →
          IsHS hS (cHeatOp hS α hα_pos.le) ∧
            hsNormSq hS (cHeatOp hS α hα_pos.le) ≤ C * B * (α.re) ^ (-(d : ℝ) / 2) := by
  obtain ⟨C0, hC0_pos, hres⟩ := resNegOnePow_isHS_bound d d hd (by omega)
  let K : ℝ := (3 * (Nat.factorial d : ℝ)) ^ 2
  refine ⟨K * C0, by positivity, fun {Ω D S} hΩ hD hS {B} hB hgrowth {α} hα_pos hα_le1 => ?_⟩
  let h : ℝ := Real.sqrt α.re
  have hh_pos : 0 < h := Real.sqrt_pos.mpr hα_pos
  have hh_le1 : h ≤ 1 := by
    rw [show h = Real.sqrt α.re from rfl, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hα_le1
  have hh_sq : h ^ 2 = α.re := Real.sq_sqrt hα_pos.le
  obtain ⟨hhs_res, hres_bd⟩ := hres hΩ hD hS hB hgrowth hh_pos hh_le1
  have hnorm_heat : ∀ j : ℕ, ‖cHeatOp hS α hα_pos.le (modeVec hS j)‖ ^ 2 =
      (Real.exp (-α.re * S.μ j)) ^ 2 := fun j => by
    rw [← tsum_coeff_sq hS]
    have hcoeff : ∀ i, ‖coeff hS (cHeatOp hS α hα_pos.le (modeVec hS j)) i‖ ^ 2 =
        if i = j then ‖cHeatMul S α j‖ ^ 2 else 0 := fun i => by
      rw [coeff_cHeatOp, coeff_eq_inner]
      have ho := (orthonormal_iff_ite.mp (modeVec_orthonormal hS)) i j
      rw [ho]
      split_ifs with hij
      · subst hij; simp
      · simp
    simp_rw [hcoeff, tsum_ite_eq, norm_cHeatMul]
  have hnorm_res : ∀ j : ℕ, ‖resNegOnePow h hS d (modeVec hS j)‖ ^ 2 =
      ((1 + α.re * S.μ j) ^ d)⁻¹ ^ 2 := fun j => by
    rw [← tsum_coeff_sq hS]
    have hcoeff : ∀ i, ‖coeff hS (resNegOnePow h hS d (modeVec hS j)) i‖ ^ 2 =
        if i = j then ‖resMul h S (-1 : ℂ) d j‖ ^ 2 else 0 := fun i => by
      rw [coeff_resNegOnePow, coeff_eq_inner]
      have ho := (orthonormal_iff_ite.mp (modeVec_orthonormal hS)) i j
      rw [ho]
      split_ifs with hij
      · subst hij; simp
      · simp
    simp_rw [hcoeff, tsum_ite_eq]
    unfold resMul
    rw [norm_pow, norm_inv, hh_sq]
    have hnn : 0 ≤ 1 + α.re * S.μ j := by
      linarith [mul_nonneg hα_pos.le (eigenvalue_nonneg_partition hS j)]
    have hval : ((α.re * S.μ j : ℝ) : ℂ) - (-1 : ℂ) = ((1 + α.re * S.μ j : ℝ) : ℂ) := by
      push_cast; ring
    rw [hval, Complex.norm_real, Real.norm_of_nonneg hnn, inv_pow]
  have hpt : ∀ j : ℕ, ‖cHeatOp hS α hα_pos.le (modeVec hS j)‖ ^ 2 ≤
      K * ‖resNegOnePow h hS d (modeVec hS j)‖ ^ 2 := fun j => by
    rw [hnorm_heat j, hnorm_res j]
    have h1 := exp_neg_le_const_div_pow d (mul_nonneg hα_pos.le (eigenvalue_nonneg_partition hS j))
    have h1' : Real.exp (-α.re * S.μ j) ≤ (3 * (Nat.factorial d : ℝ)) * ((1 + α.re * S.μ j) ^ d)⁻¹ := by
      simpa [neg_mul, div_eq_mul_inv] using h1
    have hsq := pow_le_pow_left₀ (Real.exp_pos _).le h1' 2
    rwa [mul_pow] at hsq
  have hsumm : IsHS hS (cHeatOp hS α hα_pos.le) :=
    (hhs_res.mul_left K).of_nonneg_of_le (fun _ => sq_nonneg _) hpt
  refine ⟨hsumm, ?_⟩
  have hpow_eq : h ^ (-(d : ℝ)) = α.re ^ (-(d : ℝ) / 2) := by
    dsimp only [h]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hα_pos.le]
    congr 1; ring
  calc hsNormSq hS (cHeatOp hS α hα_pos.le)
      ≤ ∑' j, K * ‖resNegOnePow h hS d (modeVec hS j)‖ ^ 2 :=
        hsumm.tsum_le_tsum hpt (hhs_res.mul_left K)
    _ = K * hsNormSq hS (resNegOnePow h hS d) := tsum_mul_left
    _ ≤ K * (C0 * B * h ^ (-(d : ℝ))) := mul_le_mul_of_nonneg_left hres_bd (by positivity)
    _ = (K * C0) * B * α.re ^ (-(d : ℝ) / 2) := by rw [hpow_eq]; ring

/-- Exact mode-by-mode complex heat Duhamel identity on `[δ₀, 1]` for any smooth family
`u : ℝ → Func d` satisfying `PartitionBC Ω D (u s)`. -/
theorem duhamel_cHeat_mode (hΩ : Domain Ω) (hD : Partition Ω D) (hS : BasisFor Ω D 0 S)
    {α : ℂ} (_hα : 0 ≤ α.re) {δ₀ : ℝ} (hδ₀ : δ₀ ≤ 1)
    (u ut : ℝ → Func d)
    (hu_smooth : ∀ s ∈ Icc δ₀ 1, ContDiff ℝ ∞ (u s))
    (hu_bc : ∀ s ∈ Icc δ₀ 1, PartitionBC Ω D (u s))
    (hut_mem : ∀ s ∈ Icc δ₀ 1, MemLp (ut s) 2 (dx Ω))
    (hpair_deriv : ∀ j : ℕ, ∀ s ∈ Icc δ₀ 1,
      HasDerivAt (fun r => pair Ω (u r) (S.φ j).f) (pair Ω (ut s) (S.φ j).f) s)
    (hres_cont : ∀ j : ℕ, ContinuousOn
      (fun s => pair Ω (fun x => ut s x - α * lap (u s) x) (S.φ j).f) (Icc δ₀ 1))
    (j : ℕ) :
    pair Ω (u 1) (S.φ j).f - cHeatMul S (((1 - δ₀ : ℝ) : ℂ) * α) j * pair Ω (u δ₀) (S.φ j).f =
      ∫ s in δ₀..1, cHeatMul S (((1 - s : ℝ) : ℂ) * α) j *
        pair Ω (fun x => ut s x - α * lap (u s) x) (S.φ j).f := by
  let g : ℝ → ℂ := fun s => cHeatMul S (((1 - s : ℝ) : ℂ) * α) j * pair Ω (u s) (S.φ j).f
  let f : ℝ → ℂ := fun s => cHeatMul S (((1 - s : ℝ) : ℂ) * α) j *
    pair Ω (fun x => ut s x - α * lap (u s) x) (S.φ j).f
  have hg_deriv : ∀ s ∈ Icc δ₀ 1, HasDerivAt g (f s) s := by
    intro s hs
    have hexp_d : HasDerivAt (fun r : ℝ => cHeatMul S (((1 - r : ℝ) : ℂ) * α) j)
        (cHeatMul S (((1 - s : ℝ) : ℂ) * α) j * (α * (S.μ j : ℂ))) s := by
      unfold cHeatMul
      have hlin : HasDerivAt (fun r : ℝ => -(((1 - r : ℝ) : ℂ) * α) * (S.μ j : ℂ))
          (α * (S.μ j : ℂ)) s := by
        have h1 : HasDerivAt (fun r : ℝ => ((1 - r : ℝ) : ℂ)) (-1 : ℂ) s := by
          have hd : HasDerivAt (fun r : ℝ => (1 : ℝ) - r) (-1 : ℝ) s :=
            ((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)).congr_deriv (by ring)
          have h2 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hd
          exact h2.congr_deriv (by simp)
        have h2 := ((h1.mul_const α).neg).mul_const (S.μ j : ℂ)
        refine h2.congr_deriv ?_; ring
      exact hlin.cexp
    have hprod := hexp_d.mul (hpair_deriv j s hs)
    refine hprod.congr_deriv ?_
    have hlap_mem := bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 (smooth_lap (hu_smooth s hs)).continuous
    have hi1 : Integrable (fun x => ut s x * conj ((S.φ j).f x)) (dx Ω) :=
      (hut_mem s hs).integrable_mul (hS.1 j).1.1.1.star
    have hi2 : Integrable (fun x => α * (-lap (u s) x) * conj ((S.φ j).f x)) (dx Ω) :=
      ((hlap_mem.neg).const_mul α).integrable_mul (hS.1 j).1.1.1.star
    have hpair_res : pair Ω (fun x => ut s x - α * lap (u s) x) (S.φ j).f =
        pair Ω (ut s) (S.φ j).f + α * (S.μ j : ℂ) * pair Ω (u s) (S.φ j).f := by
      have hsplit : pair Ω (fun x => ut s x - α * lap (u s) x) (S.φ j).f =
          (∫ x, ut s x * conj ((S.φ j).f x) ∂dx Ω) +
          (∫ x, α * (-lap (u s) x) * conj ((S.φ j).f x) ∂dx Ω) := by
        unfold pair
        rw [← integral_add hi1 hi2]
        refine integral_congr_ae (Eventually.of_forall fun x => by ring)
      have h2 : (∫ x, α * (-lap (u s) x) * conj ((S.φ j).f x) ∂dx Ω) =
          α * pair Ω (fun x => -lap (u s) x) (S.φ j).f := by
        unfold pair; rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun x => by ring)
      rw [hsplit, h2, green_mode_partition hΩ hD hS (hu_smooth s hs) (hu_bc s hs) j]
      unfold pair; ring
    dsimp only [f]
    rw [hpair_res]; ring
  have hf_cont : ContinuousOn f (Icc δ₀ 1) := by
    have hce : Continuous fun s : ℝ => cHeatMul S (((1 - s : ℝ) : ℂ) * α) j := by
      unfold cHeatMul; fun_prop
    exact hce.continuousOn.mul (hres_cont j)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hδ₀
    (fun s hs => (hg_deriv s hs).continuousAt.continuousWithinAt)
    (fun s hs => hg_deriv s (Ioo_subset_Icc_self hs))
    (hf_cont.intervalIntegrable_of_Icc hδ₀)
  have hg1 : g 1 = pair Ω (u 1) (S.φ j).f := by
    simp [g, cHeatMul_zero]
  rw [← hg1]
  exact hftc.symm

/-! ## Section 2: Integral operators on `Space Ω`, Schur's test, and exact HS kernel trace -/

/-- Bounded multiplication operator `u ↦ ψ * u` on `Space Ω` for continuous `ψ : Func d`. -/
theorem mulOp_memLp (hΩ : Domain Ω) (ψ : Func d) (hψ : Continuous ψ) (u : Space Ω) :
    MemLp (fun x => ψ x * u x) 2 (dx Ω) := by
  obtain ⟨M₀, hM₀⟩ := hΩ.2.2.2.1.isCompact_closure.exists_bound_of_continuousOn hψ.continuousOn
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  refine ((Lp.memLp u).norm.const_mul M).mono'
    (hψ.aestronglyMeasurable.mul (Lp.stronglyMeasurable u).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((hM₀ x (subset_closure hx)).trans (le_max_left _ _)) (norm_nonneg _)

def mulOp (hΩ : Domain Ω) (ψ : Func d) (hψ : Continuous ψ) : Space Ω →L[ℂ] Space Ω := by
  have hcomp : IsCompact (closure Ω) := hΩ.2.2.2.1.isCompact_closure
  let M : ℝ := max (Classical.choose (hcomp.exists_bound_of_continuousOn hψ.continuousOn)) 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hψ_bd : ∀ x ∈ Ω, ‖ψ x‖ ≤ M := fun x hx =>
    (Classical.choose_spec (hcomp.exists_bound_of_continuousOn hψ.continuousOn) x (subset_closure hx)).trans
      (le_max_left _ _)
  let L : Space Ω →ₗ[ℂ] Space Ω :=
    { toFun := fun u => (mulOp_memLp hΩ ψ hψ u).toLp (fun x => ψ x * u x)
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [(mulOp_memLp hΩ ψ hψ (u + v)).coeFn_toLp,
          (mulOp_memLp hΩ ψ hψ u).coeFn_toLp, (mulOp_memLp hΩ ψ hψ v).coeFn_toLp,
          Lp.coeFn_add u v, Lp.coeFn_add ((mulOp_memLp hΩ ψ hψ u).toLp _) ((mulOp_memLp hΩ ψ hψ v).toLp _)]
          with x h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, mul_add]
      map_smul' := fun c u => by
        apply Lp.ext
        simp only [RingHom.id_apply]
        filter_upwards [(mulOp_memLp hΩ ψ hψ (c • u)).coeFn_toLp, (mulOp_memLp hΩ ψ hψ u).coeFn_toLp,
          Lp.coeFn_smul c u, Lp.coeFn_smul c ((mulOp_memLp hΩ ψ hψ u).toLp _)] with x h1 h2 h3 h4
        rw [h1, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring }
  exact LinearMap.mkContinuous L M (fun u => by
    change ‖(mulOp_memLp hΩ ψ hψ u).toLp (fun x => ψ x * u x)‖ ≤ M * ‖u‖
    have hsq : ‖(mulOp_memLp hΩ ψ hψ u).toLp (fun x => ψ x * u x)‖ ^ 2 ≤ (M * ‖u‖) ^ 2 := by
      rw [← L2_sq, mul_pow, ← L2_sq, ← integral_const_mul]
      refine integral_mono_ae ((Lp.memLp _).norm.integrable_sq)
        (((Lp.memLp u).norm.integrable_sq).const_mul (M ^ 2)) ?_
      filter_upwards [(mulOp_memLp hΩ ψ hψ u).coeFn_toLp, ae_restrict_mem hΩ.2.2.1.measurableSet] with x hx hxm
      rw [hx, norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hψ_bd x hxm) 2) (sq_nonneg _)
    exact le_of_sq_le_sq hsq (mul_nonneg hM_nn (norm_nonneg u)))

theorem mulOp_ae (hΩ : Domain Ω) (ψ : Func d) (hψ : Continuous ψ) (u : Space Ω) :
    (mulOp hΩ ψ hψ u : Func d) =ᵐ[dx Ω] fun x => ψ x * u x :=
  (mulOp_memLp hΩ ψ hψ u).coeFn_toLp

theorem opNorm_mulOp_le (hΩ : Domain Ω) {ψ : Func d} (hψ : Continuous ψ) {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ x ∈ Ω, ‖ψ x‖ ≤ C) :
    ‖mulOp hΩ ψ hψ‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun u => ?_
  have hsq : ‖mulOp hΩ ψ hψ u‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
    rw [← L2_sq, mul_pow, ← L2_sq, ← integral_const_mul]
    refine integral_mono_ae ((Lp.memLp _).norm.integrable_sq)
      (((Lp.memLp u).norm.integrable_sq).const_mul (C ^ 2)) ?_
    filter_upwards [mulOp_ae hΩ ψ hψ u, ae_restrict_mem hΩ.2.2.1.measurableSet] with x hx hxm
    rw [hx, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hbd x hxm) 2) (sq_nonneg _)
  exact le_of_sq_le_sq hsq (mul_nonneg hC (norm_nonneg u))

theorem integralOp_memLp (hΩ : Domain Ω) {K : V d → V d → ℂ}
    (hK_meas : Measurable (Function.uncurry K))
    {B_K : ℝ} (hBK : 0 ≤ B_K) (hK_bd : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖K x y‖ ≤ B_K) (u : Space Ω) :
    MemLp (fun y => ∫ x, K x y * u x ∂dx Ω) 2 (dx Ω) := by
  have := finite_dx hΩ.2.2.2.1
  let V_Ω : ℝ := (dx Ω).real univ
  have hV_nn : 0 ≤ V_Ω := measureReal_nonneg
  have hK_int : ∀ y ∈ Ω, Integrable (fun x => K x y * u x) (dx Ω) := fun y hy => by
    refine (((Lp.memLp u).integrable (by norm_num)).norm.const_mul B_K).mono'
      ((hK_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable.mul
        (Lp.stronglyMeasurable u).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hK_bd x hx y hy) (norm_nonneg _)
  have hsm : StronglyMeasurable fun y => ∫ x, K x y * u x ∂dx Ω := by
    have hm : Measurable fun p : V d × V d => K p.2 p.1 * u p.2 :=
      (hK_meas.comp measurable_swap).mul ((Lp.stronglyMeasurable u).measurable.comp measurable_snd)
    exact hm.stronglyMeasurable.integral_prod_right
  have hcs : (∫ x, ‖u x‖ ∂dx Ω) ≤ Real.sqrt V_Ω * ‖u‖ := by
    have hsq : (∫ x, ‖u x‖ ∂dx Ω) ^ 2 ≤ V_Ω * ‖u‖ ^ 2 := by
      have hint1 : Integrable (fun x => ‖u x‖) (dx Ω) := ((Lp.memLp u).integrable (by norm_num)).norm
      have hint2 : Integrable (fun x => ‖u x‖ ^ 2) (dx Ω) := (Lp.memLp u).norm.integrable_sq
      by_cases hV0 : V_Ω = 0
      · have hzero : dx Ω = 0 := by
          have h1 : (dx Ω univ).toReal = 0 := hV0
          rw [ENNReal.toReal_eq_zero_iff] at h1
          rcases h1 with h0 | htop
          · exact Measure.measure_univ_eq_zero.mp h0
          · exact False.elim (measure_ne_top (dx Ω) univ htop)
        simp [hzero, hV0]
      · have hVp : 0 < V_Ω := lt_of_le_of_ne hV_nn (Ne.symm hV0)
        let c : ℝ := (∫ x, ‖u x‖ ∂dx Ω) / V_Ω
        have hq : 0 ≤ ∫ x, (c - ‖u x‖) ^ 2 ∂dx Ω := integral_nonneg fun _ => sq_nonneg _
        have hi_c : Integrable (fun _ : V d => c ^ 2) (dx Ω) := integrable_const _
        have hi_lin : Integrable (fun x : V d => (2 * c) * ‖u x‖) (dx Ω) := hint1.const_mul (2 * c)
        have hexp : (∫ x, (c - ‖u x‖) ^ 2 ∂dx Ω) =
            c ^ 2 * V_Ω - 2 * c * (∫ x, ‖u x‖ ∂dx Ω) + ‖u‖ ^ 2 := by
          have heq : (fun x => (c - ‖u x‖) ^ 2) = fun x => (c ^ 2 - (2 * c) * ‖u x‖) + ‖u x‖ ^ 2 := by
            ext x; ring
          have hi_sub : Integrable (fun x : V d => c ^ 2 - (2 * c) * ‖u x‖) (dx Ω) := hi_c.sub hi_lin
          rw [heq, integral_add hi_sub hint2, integral_sub hi_c hi_lin,
            integral_const, smul_eq_mul, integral_const_mul, L2_sq]
          change V_Ω * c ^ 2 - 2 * c * (∫ x, ‖u x‖ ∂dx Ω) + ‖u‖ ^ 2 = _
          ring
        rw [hexp] at hq
        have hmul := mul_nonneg hVp.le hq
        have halg : V_Ω * (c ^ 2 * V_Ω - 2 * c * (∫ x, ‖u x‖ ∂dx Ω) + ‖u‖ ^ 2) =
            V_Ω * ‖u‖ ^ 2 - (∫ x, ‖u x‖ ∂dx Ω) ^ 2 := by
          dsimp only [c]; field_simp [hVp.ne']; ring
        linarith
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hV_nn]
    exact hsq
  have hpt : ∀ y ∈ Ω, ‖∫ x, K x y * u x ∂dx Ω‖ ≤ B_K * Real.sqrt V_Ω * ‖u‖ := fun y hy => by
    calc ‖∫ x, K x y * u x ∂dx Ω‖
        ≤ ∫ x, ‖K x y * u x‖ ∂dx Ω := norm_integral_le_integral_norm _
      _ ≤ ∫ x, B_K * ‖u x‖ ∂dx Ω := by
          refine integral_mono_ae (hK_int y hy).norm
            (((Lp.memLp u).integrable (by norm_num)).norm.const_mul B_K) ?_
          filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with x hx
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hK_bd x hx y hy) (norm_nonneg _)
      _ = B_K * ∫ x, ‖u x‖ ∂dx Ω := integral_const_mul _ _
      _ ≤ B_K * (Real.sqrt V_Ω * ‖u‖) := mul_le_mul_of_nonneg_left hcs hBK
      _ = B_K * Real.sqrt V_Ω * ‖u‖ := by ring
  exact MemLp.of_bound hsm.aestronglyMeasurable (B_K * Real.sqrt V_Ω * ‖u‖)
    ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono hpt)

/-- Integral operator `(K_op f)(y) = ∫ x, K x y * f x ∂dx Ω` for a bounded measurable kernel `K` on `Ω × Ω`,
together with its Schur `L² → L²` operator norm bound and exact Hilbert-Schmidt norm! -/
def integralOp (hΩ : Domain Ω) {K : V d → V d → ℂ}
    (hK_meas : Measurable (Function.uncurry K))
    {B_K : ℝ} (hBK : 0 ≤ B_K) (hK_bd : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖K x y‖ ≤ B_K) :
    Space Ω →L[ℂ] Space Ω := by
  have := finite_dx hΩ.2.2.2.1
  let V_Ω : ℝ := (dx Ω).real univ
  have hV_nn : 0 ≤ V_Ω := measureReal_nonneg
  have hK_int : ∀ (u : Space Ω) (y : V d), y ∈ Ω → Integrable (fun x => K x y * u x) (dx Ω) := fun u y hy => by
    refine (((Lp.memLp u).integrable (by norm_num)).norm.const_mul B_K).mono'
      ((hK_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable.mul
        (Lp.stronglyMeasurable u).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hK_bd x hx y hy) (norm_nonneg _)
  let L : Space Ω →ₗ[ℂ] Space Ω :=
    { toFun := fun u => (integralOp_memLp hΩ hK_meas hBK hK_bd u).toLp (fun y => ∫ x, K x y * u x ∂dx Ω)
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [(integralOp_memLp hΩ hK_meas hBK hK_bd (u + v)).coeFn_toLp,
          (integralOp_memLp hΩ hK_meas hBK hK_bd u).coeFn_toLp,
          (integralOp_memLp hΩ hK_meas hBK hK_bd v).coeFn_toLp,
          Lp.coeFn_add ((integralOp_memLp hΩ hK_meas hBK hK_bd u).toLp _)
            ((integralOp_memLp hΩ hK_meas hBK hK_bd v).toLp _),
          ae_restrict_mem hΩ.2.2.1.measurableSet] with y h1 h2 h3 h4 hy
        rw [h1, h4, Pi.add_apply, h2, h3, ← integral_add (hK_int u y hy) (hK_int v y hy)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add u v] with x hx
        rw [hx, Pi.add_apply, mul_add]
      map_smul' := fun c u => by
        apply Lp.ext
        simp only [RingHom.id_apply]
        filter_upwards [(integralOp_memLp hΩ hK_meas hBK hK_bd (c • u)).coeFn_toLp,
          (integralOp_memLp hΩ hK_meas hBK hK_bd u).coeFn_toLp,
          Lp.coeFn_smul c ((integralOp_memLp hΩ hK_meas hBK hK_bd u).toLp _),
          ae_restrict_mem hΩ.2.2.1.measurableSet] with y h1 h2 h3 hy
        rw [h1, h3, Pi.smul_apply, h2, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c u] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul]; ring }
  exact LinearMap.mkContinuous L (B_K * V_Ω) (fun u => by
    change ‖(integralOp_memLp hΩ hK_meas hBK hK_bd u).toLp (fun y => ∫ x, K x y * u x ∂dx Ω)‖ ≤ B_K * V_Ω * ‖u‖
    have hcs : (∫ x, ‖u x‖ ∂dx Ω) ≤ Real.sqrt V_Ω * ‖u‖ := by
      have hsq' : (∫ x, ‖u x‖ ∂dx Ω) ^ 2 ≤ V_Ω * ‖u‖ ^ 2 := by
        have hint1 : Integrable (fun x => ‖u x‖) (dx Ω) := ((Lp.memLp u).integrable (by norm_num)).norm
        have hint2 : Integrable (fun x => ‖u x‖ ^ 2) (dx Ω) := (Lp.memLp u).norm.integrable_sq
        by_cases hV0 : V_Ω = 0
        · have hzero : dx Ω = 0 := by
            have h1 : (dx Ω univ).toReal = 0 := hV0
            rw [ENNReal.toReal_eq_zero_iff] at h1
            rcases h1 with h0 | htop
            · exact Measure.measure_univ_eq_zero.mp h0
            · exact False.elim (measure_ne_top (dx Ω) univ htop)
          simp [hzero, hV0]
        · have hVp : 0 < V_Ω := lt_of_le_of_ne hV_nn (Ne.symm hV0)
          let c : ℝ := (∫ x, ‖u x‖ ∂dx Ω) / V_Ω
          have hq : 0 ≤ ∫ x, (c - ‖u x‖) ^ 2 ∂dx Ω := integral_nonneg fun _ => sq_nonneg _
          have hi_c : Integrable (fun _ : V d => c ^ 2) (dx Ω) := integrable_const _
          have hi_lin : Integrable (fun x : V d => (2 * c) * ‖u x‖) (dx Ω) := hint1.const_mul (2 * c)
          have hexp : (∫ x, (c - ‖u x‖) ^ 2 ∂dx Ω) =
              c ^ 2 * V_Ω - 2 * c * (∫ x, ‖u x‖ ∂dx Ω) + ‖u‖ ^ 2 := by
            have heq : (fun x => (c - ‖u x‖) ^ 2) = fun x => (c ^ 2 - (2 * c) * ‖u x‖) + ‖u x‖ ^ 2 := by
              ext x; ring
            have hi_sub : Integrable (fun x : V d => c ^ 2 - (2 * c) * ‖u x‖) (dx Ω) := hi_c.sub hi_lin
            rw [heq, integral_add hi_sub hint2, integral_sub hi_c hi_lin,
              integral_const, smul_eq_mul, integral_const_mul, L2_sq]
            change V_Ω * c ^ 2 - 2 * c * (∫ x, ‖u x‖ ∂dx Ω) + ‖u‖ ^ 2 = _
            ring
          rw [hexp] at hq
          have hmul := mul_nonneg hVp.le hq
          have halg : V_Ω * (c ^ 2 * V_Ω - 2 * c * (∫ x, ‖u x‖ ∂dx Ω) + ‖u‖ ^ 2) =
              V_Ω * ‖u‖ ^ 2 - (∫ x, ‖u x‖ ∂dx Ω) ^ 2 := by
            dsimp only [c]; field_simp [hVp.ne']; ring
          linarith
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt hV_nn]
      exact hsq'
    have hpt : ∀ y ∈ Ω, ‖∫ x, K x y * u x ∂dx Ω‖ ^ 2 ≤ (B_K * Real.sqrt V_Ω * ‖u‖) ^ 2 := fun y hy => by
      have h1 : ‖∫ x, K x y * u x ∂dx Ω‖ ≤ B_K * Real.sqrt V_Ω * ‖u‖ :=
        calc ‖∫ x, K x y * u x ∂dx Ω‖
            ≤ ∫ x, ‖K x y * u x‖ ∂dx Ω := norm_integral_le_integral_norm _
          _ ≤ ∫ x, B_K * ‖u x‖ ∂dx Ω := by
              refine integral_mono_ae (hK_int u y hy).norm
                (((Lp.memLp u).integrable (by norm_num)).norm.const_mul B_K) ?_
              filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with x hx
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_right (hK_bd x hx y hy) (norm_nonneg _)
          _ = B_K * ∫ x, ‖u x‖ ∂dx Ω := integral_const_mul _ _
          _ ≤ B_K * (Real.sqrt V_Ω * ‖u‖) := mul_le_mul_of_nonneg_left hcs hBK
          _ = B_K * Real.sqrt V_Ω * ‖u‖ := by ring
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hsq : ‖(integralOp_memLp hΩ hK_meas hBK hK_bd u).toLp (fun y => ∫ x, K x y * u x ∂dx Ω)‖ ^ 2 ≤
        (B_K * V_Ω * ‖u‖) ^ 2 := by
      rw [← L2_sq]
      calc (∫ y, ‖(integralOp_memLp hΩ hK_meas hBK hK_bd u).toLp (fun y => ∫ x, K x y * u x ∂dx Ω) y‖ ^ 2 ∂dx Ω)
          ≤ ∫ _y, (B_K * Real.sqrt V_Ω * ‖u‖) ^ 2 ∂dx Ω := by
            refine integral_mono_ae ((Lp.memLp _).norm.integrable_sq) (integrable_const _) ?_
            filter_upwards [(integralOp_memLp hΩ hK_meas hBK hK_bd u).coeFn_toLp,
              ae_restrict_mem hΩ.2.2.1.measurableSet] with y hy hym
            rw [hy]; exact hpt y hym
        _ = V_Ω * (B_K * Real.sqrt V_Ω * ‖u‖) ^ 2 := by rw [integral_const, smul_eq_mul]
        _ = (B_K * V_Ω * ‖u‖) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hV_nn]; ring
    exact le_of_sq_le_sq hsq (by positivity))

theorem integralOp_ae (hΩ : Domain Ω) {K : V d → V d → ℂ}
    (hK_meas : Measurable (Function.uncurry K))
    {B_K : ℝ} (hBK : 0 ≤ B_K) (hK_bd : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖K x y‖ ≤ B_K) (u : Space Ω) :
    (integralOp hΩ hK_meas hBK hK_bd u : Func d) =ᵐ[dx Ω] fun y => ∫ x, K x y * u x ∂dx Ω :=
  (integralOp_memLp hΩ hK_meas hBK hK_bd u).coeFn_toLp

/-- **Schur's Test** on `Space Ω`: if `∫_Ω ‖K x y‖ dy ≤ M₁` for all `x ∈ Ω` and
`∫_Ω ‖K x y‖ dx ≤ M₂` for all `y ∈ Ω`, then `‖integralOp K‖ ≤ √(M₁ * M₂)`! -/
theorem opNorm_integralOp_le_schur (hΩ : Domain Ω) {K : V d → V d → ℂ}
    (hK_meas : Measurable (Function.uncurry K))
    {B_K M₁ M₂ : ℝ} (hBK : 0 ≤ B_K) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hK_bd : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖K x y‖ ≤ B_K)
    (hrow : ∀ x ∈ Ω, (∫ y, ‖K x y‖ ∂dx Ω) ≤ M₁)
    (hcol : ∀ y ∈ Ω, (∫ x, ‖K x y‖ ∂dx Ω) ≤ M₂) :
    ‖integralOp hΩ hK_meas hBK hK_bd‖ ≤ Real.sqrt (M₁ * M₂) := by
  have := finite_dx hΩ.2.2.2.1
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun u => ?_
  have hsq : ‖integralOp hΩ hK_meas hBK hK_bd u‖ ^ 2 ≤ (Real.sqrt (M₁ * M₂) * ‖u‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hM₁ hM₂), ← L2_sq]
    -- Pointwise Cauchy-Schwarz: ‖∫ K(x,y) u(x) dx‖² ≤ (∫ ‖K(x,y)‖ dx) * (∫ ‖K(x,y)‖ ‖u(x)‖² dx)
    have hpt : ∀ y ∈ Ω, ‖∫ x, K x y * u x ∂dx Ω‖ ^ 2 ≤ M₂ * ∫ x, ‖K x y‖ * ‖u x‖ ^ 2 ∂dx Ω := fun y hy => by
      have hK_y : Integrable (fun x => ‖K x y‖) (dx Ω) :=
        (integrable_const B_K).mono'
          (hK_meas.comp (measurable_id.prodMk measurable_const)).norm.aestronglyMeasurable
          ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun x hx => by
            rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hK_bd x hx y hy)
      have hKu2 : Integrable (fun x => ‖K x y‖ * ‖u x‖ ^ 2) (dx Ω) :=
        ((Lp.memLp u).norm.integrable_sq.const_mul B_K).mono'
          ((hK_meas.comp (measurable_id.prodMk measurable_const)).norm.aestronglyMeasurable.mul
            ((Lp.memLp u).norm.aestronglyMeasurable.pow 2))
          ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun x hx => by
            rw [Real.norm_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_right (hK_bd x hx y hy) (sq_nonneg _))
      have hKu1 : Integrable (fun x => ‖K x y‖ * ‖u x‖) (dx Ω) :=
        (((Lp.memLp u).integrable (by norm_num)).norm.const_mul B_K).mono'
          ((hK_meas.comp (measurable_id.prodMk measurable_const)).norm.aestronglyMeasurable.mul
            (Lp.memLp u).norm.aestronglyMeasurable)
          ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun x hx => by
            rw [Real.norm_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_right (hK_bd x hx y hy) (norm_nonneg _))
      have hcs : (∫ x, ‖K x y‖ * ‖u x‖ ∂dx Ω) ^ 2 ≤
          (∫ x, ‖K x y‖ ∂dx Ω) * (∫ x, ‖K x y‖ * ‖u x‖ ^ 2 ∂dx Ω) := by
        let A := ∫ x, ‖K x y‖ ∂dx Ω
        let B := ∫ x, ‖K x y‖ * ‖u x‖ ∂dx Ω
        let C := ∫ x, ‖K x y‖ * ‖u x‖ ^ 2 ∂dx Ω
        have hA_nn : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
        by_cases hA0 : A = 0
        · have hae0 : (fun x => ‖K x y‖) =ᵐ[dx Ω] 0 :=
            (integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _) hK_y).mp hA0
          have hB0 : B = 0 := integral_eq_zero_of_ae (hae0.mono fun x hx => by
            dsimp only [Pi.zero_apply] at hx ⊢; rw [hx, zero_mul])
          change B ^ 2 ≤ A * C
          rw [hA0, hB0]; norm_num
        · have hAp : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
          let t : ℝ := B / A
          have hq : 0 ≤ ∫ x, ‖K x y‖ * (t - ‖u x‖) ^ 2 ∂dx Ω :=
            integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)
          have hi_a : Integrable (fun x => t ^ 2 * ‖K x y‖) (dx Ω) := hK_y.const_mul (t ^ 2)
          have hi_b : Integrable (fun x => (2 * t) * (‖K x y‖ * ‖u x‖)) (dx Ω) := hKu1.const_mul (2 * t)
          have hexp : (∫ x, ‖K x y‖ * (t - ‖u x‖) ^ 2 ∂dx Ω) = t ^ 2 * A - 2 * t * B + C := by
            have heq : (fun x => ‖K x y‖ * (t - ‖u x‖) ^ 2) =
                fun x => (t ^ 2 * ‖K x y‖ - (2 * t) * (‖K x y‖ * ‖u x‖)) + ‖K x y‖ * ‖u x‖ ^ 2 := by
              ext x; ring
            have hi_sub : Integrable (fun x => t ^ 2 * ‖K x y‖ - (2 * t) * (‖K x y‖ * ‖u x‖)) (dx Ω) := hi_a.sub hi_b
            rw [heq, integral_add hi_sub hKu2, integral_sub hi_a hi_b,
              integral_const_mul, integral_const_mul]
          rw [hexp] at hq
          have hmul := mul_nonneg hAp.le hq
          have halg : A * (t ^ 2 * A - 2 * t * B + C) = A * C - B ^ 2 := by
            dsimp only [t]; field_simp [hAp.ne']; ring
          linarith
      have hnorm_le : ‖∫ x, K x y * u x ∂dx Ω‖ ≤ ∫ x, ‖K x y‖ * ‖u x‖ ∂dx Ω :=
        (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall fun x => norm_mul _ _))
      calc ‖∫ x, K x y * u x ∂dx Ω‖ ^ 2
          ≤ (∫ x, ‖K x y‖ * ‖u x‖ ∂dx Ω) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
        _ ≤ (∫ x, ‖K x y‖ ∂dx Ω) * (∫ x, ‖K x y‖ * ‖u x‖ ^ 2 ∂dx Ω) := hcs
        _ ≤ M₂ * (∫ x, ‖K x y‖ * ‖u x‖ ^ 2 ∂dx Ω) :=
            mul_le_mul_of_nonneg_right (hcol y hy) (integral_nonneg fun _ => by positivity)
    -- Tonelli swap in (y, x)
    have hprod_int : Integrable (Function.uncurry fun y x : V d => ‖K x y‖ * ‖u x‖ ^ 2)
        ((dx Ω).prod (dx Ω)) := by
      have hm : Measurable (Function.uncurry fun y x : V d => ‖K x y‖ * ‖u x‖ ^ 2) :=
        (hK_meas.comp measurable_swap).norm.mul (((Lp.stronglyMeasurable u).measurable.comp measurable_snd).norm.pow_const 2)
      have hdom : Integrable (fun p : V d × V d => B_K * ‖u p.2‖ ^ 2) ((dx Ω).prod (dx Ω)) :=
        ((integrable_const (1 : ℝ)).mul_prod ((Lp.memLp u).norm.integrable_sq.const_mul B_K)).congr
          (Eventually.of_forall fun p => by simp)
      refine hdom.mono' hm.aestronglyMeasurable ?_
      have hprod_ae : ∀ᵐ p : V d × V d ∂(dx Ω).prod (dx Ω), p.1 ∈ Ω ∧ p.2 ∈ Ω := by
        have h1 : (dx Ω).prod (dx Ω) = ((volume : Measure (V d)).prod volume).restrict (Ω ×ˢ Ω) := by
          unfold dx; rw [Measure.prod_restrict]
        rw [h1]
        exact ae_restrict_mem (hΩ.2.2.1.measurableSet.prod hΩ.2.2.1.measurableSet)
      filter_upwards [hprod_ae] with p hp
      rw [Function.uncurry, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (hK_bd p.2 hp.2 p.1 hp.1) (sq_nonneg _)
    calc (∫ y, ‖integralOp hΩ hK_meas hBK hK_bd u y‖ ^ 2 ∂dx Ω)
        ≤ ∫ y, M₂ * (∫ x, ‖K x y‖ * ‖u x‖ ^ 2 ∂dx Ω) ∂dx Ω := by
          refine integral_mono_ae ((Lp.memLp _).norm.integrable_sq)
            (hprod_int.integral_prod_left.const_mul M₂) ?_
          filter_upwards [integralOp_ae hΩ hK_meas hBK hK_bd u,
            ae_restrict_mem hΩ.2.2.1.measurableSet] with y hy hym
          rw [hy]; exact hpt y hym
      _ = M₂ * ∫ y, ∫ x, ‖K x y‖ * ‖u x‖ ^ 2 ∂dx Ω ∂dx Ω := integral_const_mul _ _
      _ = M₂ * ∫ x, ∫ y, ‖K x y‖ * ‖u x‖ ^ 2 ∂dx Ω ∂dx Ω := by rw [integral_integral_swap hprod_int]
      _ = M₂ * ∫ x, (∫ y, ‖K x y‖ ∂dx Ω) * ‖u x‖ ^ 2 ∂dx Ω := by
          congr 1; exact integral_congr_ae (Eventually.of_forall fun x => integral_mul_const _ _)
      _ ≤ M₂ * ∫ x, M₁ * ‖u x‖ ^ 2 ∂dx Ω := by
          refine mul_le_mul_of_nonneg_left ?_ hM₂
          refine integral_mono_ae
            (hprod_int.swap.integral_prod_left.congr (Eventually.of_forall fun x => by
              change (∫ y, ‖K x y‖ * ‖u x‖ ^ 2 ∂dx Ω) = (∫ y, ‖K x y‖ ∂dx Ω) * ‖u x‖ ^ 2
              exact integral_mul_const _ _))
            ((Lp.memLp u).norm.integrable_sq.const_mul M₁) ?_
          filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with x hx
          exact mul_le_mul_of_nonneg_right (hrow x hx) (sq_nonneg _)
      _ = M₁ * M₂ * ‖u‖ ^ 2 := by rw [integral_const_mul, L2_sq]; ring
  exact le_of_sq_le_sq hsq (by positivity)

/-- Exact Hilbert-Schmidt norm of an integral operator on `Space Ω`:
`hsNormSq hS (integralOp K) = ∫ y, ∫ x, ‖K x y‖² ∂dx Ω ∂dx Ω`! -/
theorem integralOp_isHS (hΩ : Domain Ω) (hS : BasisFor Ω D σ S) {K : V d → V d → ℂ}
    (hK_meas : Measurable (Function.uncurry K))
    {B_K : ℝ} (hBK : 0 ≤ B_K) (hK_bd : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖K x y‖ ≤ B_K) :
    IsHS hS (integralOp hΩ hK_meas hBK hK_bd) ∧
      hsNormSq hS (integralOp hΩ hK_meas hBK hK_bd) = ∫ y, ∫ x, ‖K x y‖ ^ 2 ∂dx Ω ∂dx Ω := by
  have := finite_dx hΩ.2.2.2.1
  let T := integralOp hΩ hK_meas hBK hK_bd
  -- For each y ∈ Ω, define g_y ∈ Space Ω by g_y(x) = conj (K x y) so (T e_j)(y) = conj (coeff hS g_y j)
  have hg_mem : ∀ y ∈ Ω, MemLp (fun x => conj (K x y)) 2 (dx Ω) := fun y hy =>
    MemLp.of_bound
      (Complex.continuous_conj.measurable.comp (hK_meas.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
      B_K ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun x hx => by
        rw [Complex.norm_conj]; exact hK_bd x hx y hy)
  have hpt_sum : ∀ y ∈ Ω,
      (∑' j, ENNReal.ofReal (‖∫ x, K x y * modeVec hS j x ∂dx Ω‖ ^ 2)) =
        ENNReal.ofReal (∫ x, ‖K x y‖ ^ 2 ∂dx Ω) := fun y hy => by
    let g : Space Ω := (hg_mem y hy).toLp (fun x => conj (K x y))
    have hterm : ∀ j, ‖∫ x, K x y * modeVec hS j x ∂dx Ω‖ ^ 2 = ‖coeff hS g j‖ ^ 2 := fun j => by
      rw [coeff_eq_inner, inner_pair, pair_congr (hg_mem y hy).coeFn_toLp EventuallyEq.rfl]
      unfold pair
      have hconj : (∫ x, conj (K x y) * conj (modeVec hS j x) ∂dx Ω) =
          conj (∫ x, K x y * modeVec hS j x ∂dx Ω) := by
        rw [← integral_conj]
        exact integral_congr_ae (Eventually.of_forall fun x => by simp)
      rw [hconj, Complex.norm_conj]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (summable_coeff_sq hS g),
      tsum_coeff_sq hS, ← L2_sq]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [(hg_mem y hy).coeFn_toLp] with x hx
    rw [hx, Complex.norm_conj]
  have hprod_int : Integrable (fun p : V d × V d => ‖K p.2 p.1‖ ^ 2) ((dx Ω).prod (dx Ω)) := by
    have hm : Measurable fun p : V d × V d => ‖K p.2 p.1‖ ^ 2 :=
      ((hK_meas.comp measurable_swap).norm).pow_const 2
    refine (integrable_const (B_K ^ 2)).mono' hm.aestronglyMeasurable ?_
    have hprod_ae : ∀ᵐ p : V d × V d ∂(dx Ω).prod (dx Ω), p.1 ∈ Ω ∧ p.2 ∈ Ω := by
      have h1 : (dx Ω).prod (dx Ω) = ((volume : Measure (V d)).prod volume).restrict (Ω ×ˢ Ω) := by
        unfold dx; rw [Measure.prod_restrict]
      rw [h1]; exact ae_restrict_mem (hΩ.2.2.1.measurableSet.prod hΩ.2.2.1.measurableSet)
    filter_upwards [hprod_ae] with p hp
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hK_bd p.2 hp.2 p.1 hp.1) 2
  have htsum_l : (∑' j, ENNReal.ofReal (‖T (modeVec hS j)‖ ^ 2)) =
      ENNReal.ofReal (∫ y, ∫ x, ‖K x y‖ ^ 2 ∂dx Ω ∂dx Ω) := by
    have hj_eq : ∀ j, ENNReal.ofReal (‖T (modeVec hS j)‖ ^ 2) =
        ∫⁻ y, ENNReal.ofReal (‖∫ x, K x y * modeVec hS j x ∂dx Ω‖ ^ 2) ∂dx Ω := fun j => by
      rw [← L2_sq, ofReal_integral_eq_lintegral_ofReal ((Lp.memLp _).norm.integrable_sq)
        (Eventually.of_forall fun _ => sq_nonneg _)]
      refine lintegral_congr_ae ?_
      filter_upwards [integralOp_ae hΩ hK_meas hBK hK_bd (modeVec hS j)] with y hy
      rw [hy]
    simp_rw [hj_eq]
    rw [← lintegral_tsum fun j => by
      have hm : Measurable fun p : V d × V d => K p.2 p.1 * modeVec hS j p.2 :=
        (hK_meas.comp measurable_swap).mul ((Lp.stronglyMeasurable (modeVec hS j)).measurable.comp measurable_snd)
      exact ((hm.stronglyMeasurable.integral_prod_right.measurable.norm.pow_const 2).ennreal_ofReal).aemeasurable]
    have h1 : (∫⁻ y, ∑' j, ENNReal.ofReal (‖∫ x, K x y * modeVec hS j x ∂dx Ω‖ ^ 2) ∂dx Ω) =
        ∫⁻ y, ENNReal.ofReal (∫ x, ‖K x y‖ ^ 2 ∂dx Ω) ∂dx Ω :=
      lintegral_congr_ae ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono hpt_sum)
    rw [h1, ← ofReal_integral_eq_lintegral_ofReal hprod_int.integral_prod_left
      (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)]
  have hne : (∑' j, ENNReal.ofReal (‖T (modeVec hS j)‖ ^ 2)) ≠ ⊤ := by
    rw [htsum_l]; exact ENNReal.ofReal_ne_top
  have hsumm : IsHS hS T :=
    (ENNReal.summable_toReal hne).congr fun j => ENNReal.toReal_ofReal (sq_nonneg _)
  refine ⟨hsumm, ?_⟩
  unfold hsNormSq
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsumm] at htsum_l
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)).mp htsum_l

/-- Exact trace of `T₁^* M_ψ T₂` for two bounded measurable integral operators `T₁, T₂`:
`∑' j, inner ℂ (T₁ e_j) (M_ψ (T₂ e_j)) = ∫ y, ψ y * (∫ x, conj (K₁ x y) * K₂ x y ∂dx Ω) ∂dx Ω`! -/
theorem trace_integralOp_mul (hΩ : Domain Ω) (hS : BasisFor Ω D σ S)
    {ψ : Func d} (hψ : Continuous ψ)
    {K₁ K₂ : V d → V d → ℂ}
    (hK₁_meas : Measurable (Function.uncurry K₁)) (hK₂_meas : Measurable (Function.uncurry K₂))
    {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hK₁_bd : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖K₁ x y‖ ≤ B₁) (hK₂_bd : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖K₂ x y‖ ≤ B₂) :
    let T₁ := integralOp hΩ hK₁_meas hB₁ hK₁_bd
    let T₂ := integralOp hΩ hK₂_meas hB₂ hK₂_bd
    let Mψ := mulOp hΩ ψ hψ
    (∑' j, inner ℂ (T₁ (modeVec hS j)) (Mψ (T₂ (modeVec hS j)))) =
      ∫ y, ψ y * (∫ x, conj (K₁ x y) * K₂ x y ∂dx Ω) ∂dx Ω := by
  intro T₁ T₂ Mψ
  have := finite_dx hΩ.2.2.2.1
  obtain ⟨Cψ_raw, hCψ_raw⟩ := hΩ.2.2.2.1.isCompact_closure.exists_bound_of_continuousOn hψ.continuousOn
  let Cψ : ℝ := max Cψ_raw 0
  have hCψ_nn : 0 ≤ Cψ := le_max_right _ _
  have hψ_bd : ∀ y ∈ Ω, ‖ψ y‖ ≤ Cψ := fun y hy => (hCψ_raw y (subset_closure hy)).trans (le_max_left _ _)
  -- Rewrite each term as an integral over y ∈ Ω
  have hterm_eq : ∀ j : ℕ,
      inner ℂ (T₁ (modeVec hS j)) (Mψ (T₂ (modeVec hS j))) =
        ∫ y, ψ y * (conj (∫ x, K₁ x y * modeVec hS j x ∂dx Ω) * (∫ x, K₂ x y * modeVec hS j x ∂dx Ω)) ∂dx Ω := by
    intro j
    rw [inner_pair]
    unfold pair
    refine integral_congr_ae ?_
    filter_upwards [mulOp_ae hΩ ψ hψ (T₂ (modeVec hS j)),
      integralOp_ae hΩ hK₁_meas hB₁ hK₁_bd (modeVec hS j),
      integralOp_ae hΩ hK₂_meas hB₂ hK₂_bd (modeVec hS j)] with y hM h1 h2
    rw [hM, h1, h2]; ring
  simp_rw [hterm_eq]
  -- Pointwise Parseval identity at each y ∈ Ω
  have hpt_parseval : ∀ y ∈ Ω,
      (∑' j, ψ y * (conj (∫ x, K₁ x y * modeVec hS j x ∂dx Ω) * (∫ x, K₂ x y * modeVec hS j x ∂dx Ω))) =
        ψ y * (∫ x, conj (K₁ x y) * K₂ x y ∂dx Ω) := fun y hy => by
    rw [tsum_mul_left]
    congr 1
    have hg1 : MemLp (fun x => conj (K₁ x y)) 2 (dx Ω) :=
      MemLp.of_bound
        (Complex.continuous_conj.measurable.comp (hK₁_meas.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
        B₁ ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun x hx => by
          rw [Complex.norm_conj]; exact hK₁_bd x hx y hy)
    have hg2 : MemLp (fun x => conj (K₂ x y)) 2 (dx Ω) :=
      MemLp.of_bound
        (Complex.continuous_conj.measurable.comp (hK₂_meas.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
        B₂ ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun x hx => by
          rw [Complex.norm_conj]; exact hK₂_bd x hx y hy)
    let u₁ : Space Ω := hg1.toLp _
    let u₂ : Space Ω := hg2.toLp _
    have hc1 : ∀ j, conj (∫ x, K₁ x y * modeVec hS j x ∂dx Ω) = coeff hS u₁ j := fun j => by
      rw [coeff_eq_inner, inner_pair, pair_congr hg1.coeFn_toLp EventuallyEq.rfl]
      unfold pair; rw [← integral_conj]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp)
    have hc2 : ∀ j, (∫ x, K₂ x y * modeVec hS j x ∂dx Ω) = conj (coeff hS u₂ j) := fun j => by
      rw [coeff_eq_inner, inner_pair, pair_congr hg2.coeFn_toLp EventuallyEq.rfl]
      unfold pair; rw [← integral_conj]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp)
    have hparseval : (∑' j, coeff hS u₁ j * conj (coeff hS u₂ j)) = inner ℂ u₂ u₁ := by
      have hrepr := (hilbertBasis hS).repr.inner_map_map u₂ u₁
      rw [← hrepr]
      have hsum := lp.hasSum_inner (𝕜 := ℂ) (G := fun _ : ℕ => ℂ)
        ((hilbertBasis hS).repr u₂) ((hilbertBasis hS).repr u₁)
      exact hsum.tsum_eq
    simp_rw [hc1, hc2, hparseval]
    rw [inner_pair, pair_congr hg1.coeFn_toLp hg2.coeFn_toLp]
    unfold pair
    exact integral_congr_ae (Eventually.of_forall fun x => by simp)
  -- Justify Fubini swap between ∑' j and ∫ y via integral_tsum_of_summable_integral_norm
  have h1_hs := integralOp_isHS hΩ hS hK₁_meas hB₁ hK₁_bd
  have h2_hs := integralOp_isHS hΩ hS hK₂_meas hB₂ hK₂_bd
  have hint_j : ∀ j : ℕ, Integrable (fun y =>
      ψ y * (conj (∫ x, K₁ x y * modeVec hS j x ∂dx Ω) * (∫ x, K₂ x y * modeVec hS j x ∂dx Ω))) (dx Ω) := fun j => by
    have h1 := ((Lp.memLp (Mψ (T₂ (modeVec hS j)))).integrable_mul (Lp.memLp (T₁ (modeVec hS j))).star)
    refine h1.congr ?_
    filter_upwards [mulOp_ae hΩ ψ hψ (T₂ (modeVec hS j)),
      integralOp_ae hΩ hK₁_meas hB₁ hK₁_bd (modeVec hS j),
      integralOp_ae hΩ hK₂_meas hB₂ hK₂_bd (modeVec hS j)] with y hM ha hb
    dsimp only [Pi.mul_apply, Pi.star_apply, RCLike.star_def]
    rw [hM, ha, hb]; ring
  have hsumm_norm : Summable fun j => ∫ y,
      ‖ψ y * (conj (∫ x, K₁ x y * modeVec hS j x ∂dx Ω) * (∫ x, K₂ x y * modeVec hS j x ∂dx Ω))‖ ∂dx Ω := by
    have hle : ∀ j, (∫ y, ‖ψ y * (conj (∫ x, K₁ x y * modeVec hS j x ∂dx Ω) *
          (∫ x, K₂ x y * modeVec hS j x ∂dx Ω))‖ ∂dx Ω) ≤
        (Cψ / 2) * (‖T₁ (modeVec hS j)‖ ^ 2 + ‖T₂ (modeVec hS j)‖ ^ 2) := fun j => by
      have hdom : Integrable (fun y => (Cψ / 2) * (‖T₁ (modeVec hS j) y‖ ^ 2 + ‖T₂ (modeVec hS j) y‖ ^ 2)) (dx Ω) :=
        (((Lp.memLp _).norm.integrable_sq).add ((Lp.memLp _).norm.integrable_sq)).const_mul _
      calc (∫ y, ‖ψ y * (conj (∫ x, K₁ x y * modeVec hS j x ∂dx Ω) * (∫ x, K₂ x y * modeVec hS j x ∂dx Ω))‖ ∂dx Ω)
          ≤ ∫ y, (Cψ / 2) * (‖T₁ (modeVec hS j) y‖ ^ 2 + ‖T₂ (modeVec hS j) y‖ ^ 2) ∂dx Ω := by
            refine integral_mono_ae (hint_j j).norm hdom ?_
            filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet,
              integralOp_ae hΩ hK₁_meas hB₁ hK₁_bd (modeVec hS j),
              integralOp_ae hΩ hK₂_meas hB₂ hK₂_bd (modeVec hS j)] with y hy ha hb
            rw [norm_mul, norm_mul, Complex.norm_conj, ← ha, ← hb]
            have hcs : ‖T₁ (modeVec hS j) y‖ * ‖T₂ (modeVec hS j) y‖ ≤
                (‖T₁ (modeVec hS j) y‖ ^ 2 + ‖T₂ (modeVec hS j) y‖ ^ 2) / 2 := by
              nlinarith [sq_nonneg (‖T₁ (modeVec hS j) y‖ - ‖T₂ (modeVec hS j) y‖)]
            calc ‖ψ y‖ * (‖T₁ (modeVec hS j) y‖ * ‖T₂ (modeVec hS j) y‖)
                ≤ Cψ * ((‖T₁ (modeVec hS j) y‖ ^ 2 + ‖T₂ (modeVec hS j) y‖ ^ 2) / 2) :=
                  mul_le_mul (hψ_bd y hy) hcs (by positivity) hCψ_nn
              _ = (Cψ / 2) * (‖T₁ (modeVec hS j) y‖ ^ 2 + ‖T₂ (modeVec hS j) y‖ ^ 2) := by ring
        _ = (Cψ / 2) * (‖T₁ (modeVec hS j)‖ ^ 2 + ‖T₂ (modeVec hS j)‖ ^ 2) := by
            rw [integral_const_mul, integral_add ((Lp.memLp _).norm.integrable_sq) ((Lp.memLp _).norm.integrable_sq),
              L2_sq, L2_sq]
    exact ((h1_hs.1.add h2_hs.1).mul_left (Cψ / 2)).of_nonneg_of_le
      (fun j => integral_nonneg fun _ => norm_nonneg _) hle
  rw [MeasureTheory.integral_tsum_of_summable_integral_norm hint_j hsumm_norm]
  exact integral_congr_ae ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono hpt_parseval)

/-! ## Section 3: Exact complex heat Gaussian `cGauss`, PDE, semigroup convolution & half-space integrals -/

/-- Exact `d`-dimensional complex heat kernel `G(α; z) = (4 π α)^{-d/2} exp(-‖z‖² / (4 α))`
for `0 < α.re`. -/
def cGauss (d : ℕ) (α : ℂ) (z : V d) : ℂ :=
  (4 * (Real.pi : ℂ) * α) ^ (-(d : ℂ) / 2) * Complex.exp (-((‖z‖ ^ 2 : ℝ) : ℂ) / (4 * α))

theorem cpow_neg_half_conj {w : ℂ} (hw : 0 < w.re) (s : ℝ) :
    conj (w ^ (s : ℂ)) = (conj w) ^ (s : ℂ) := by
  have harg : (conj w).arg = -w.arg := by
    rw [Complex.arg_conj]
    have hne : w.arg ≠ Real.pi := fun h => by
      have := Complex.arg_eq_pi_iff.mp h; linarith
    rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]
  have hw0 : w ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hw; linarith
  have hcw0 : conj w ≠ 0 := map_ne_zero_iff conj (starRingEnd ℂ).injective |>.mpr hw0
  rw [Complex.cpow_def_of_ne_zero hw0, Complex.cpow_def_of_ne_zero hcw0, ← Complex.exp_conj,
    map_mul, Complex.conj_ofReal]
  congr 1
  have hlog : conj (Complex.log w) = Complex.log (conj w) := by
    rw [Complex.log, Complex.log, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_I, Complex.norm_conj, harg]
    push_cast; ring
  rw [hlog]

theorem cGauss_conj (d : ℕ) {α : ℂ} (hα : 0 < α.re) (z : V d) :
    conj (cGauss d (conj α) z) = cGauss d α z := by
  unfold cGauss
  rw [map_mul, ← Complex.exp_conj]
  congr 1
  · have hre : 0 < (4 * (Real.pi : ℂ) * conj α).re := by
      have : (4 * (Real.pi : ℂ) * conj α).re = 4 * Real.pi * α.re := by simp [mul_assoc]
      rw [this]; positivity
    have hpow := cpow_neg_half_conj hre (-(d : ℝ) / 2)
    have harg_eq : (-(d : ℂ) / 2) = ((-(d : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [harg_eq, hpow]
    congr 1
    simp [map_ofNat, Complex.conj_ofReal]
  · congr 1
    simp [map_ofNat, Complex.conj_ofReal]

theorem norm_cGauss (d : ℕ) {α : ℂ} (_hα : 0 < α.re) (z : V d) :
    ‖cGauss d α z‖ = (4 * Real.pi * ‖α‖) ^ (-(d : ℝ) / 2) *
      Real.exp (-α.re * ‖z‖ ^ 2 / (4 * ‖α‖ ^ 2)) := by
  unfold cGauss
  rw [norm_mul, Complex.norm_exp]
  congr 1
  · have hs : (-(d : ℂ) / 2) = ((-(d : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hs, Complex.norm_cpow_real, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  · congr 1
    have h4re : (4 * α).re = 4 * α.re := by simp
    have hdiv : (-((‖z‖ ^ 2 : ℝ) : ℂ) / (4 * α)).re = -α.re * ‖z‖ ^ 2 / (4 * ‖α‖ ^ 2) := by
      rw [Complex.div_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im,
        neg_zero, zero_mul, zero_div, add_zero, h4re, Complex.normSq_mul, Complex.normSq_ofNat,
        Complex.normSq_eq_norm_sq]
      ring
    exact hdiv

/-- Exact `V d` complex Gaussian normalization: `∫ z : V d, cGauss d α z = 1` for `0 < α.re`. -/
theorem integral_cGauss_eq_one (d : ℕ) {α : ℂ} (hα : 0 < α.re) :
    (∫ z : V d, cGauss d α z) = 1 := by
  have hα0 : α ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hα; linarith
  let b : ℂ := (4 * α)⁻¹
  have hb_re : 0 < b.re := by
    dsimp only [b]
    have h4re : (4 * α).re = 4 * α.re := by simp
    rw [Complex.inv_re, h4re, Complex.normSq_mul, Complex.normSq_ofNat]
    have hns : 0 < Complex.normSq α := Complex.normSq_pos.mpr hα0
    positivity
  unfold cGauss
  rw [integral_const_mul]
  have hrew : (fun z : V d => Complex.exp (-((‖z‖ ^ 2 : ℝ) : ℂ) / (4 * α))) =
      fun z : V d => Complex.exp (-b * (‖z‖ : ℂ) ^ 2) := by
    ext z; congr 1; dsimp only [b]; push_cast; ring
  rw [hrew, GaussianFourier.integral_cexp_neg_mul_sq_norm hb_re, finrank_euclideanSpace_fin]
  have hdiv : (Real.pi : ℂ) / b = 4 * (Real.pi : ℂ) * α := by
    dsimp only [b]; rw [div_inv_eq_mul]; ring
  rw [hdiv]
  have hw0 : 4 * (Real.pi : ℂ) * α ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hα0
  rw [← Complex.cpow_add _ _ hw0]
  have h0 : -(d : ℂ) / 2 + (d : ℂ) / 2 = 0 := by ring
  rw [h0, Complex.cpow_zero]

/-- Exact complex heat semigroup convolution on `V d`:
`∫ y : V d, cGauss d α₁ (y - x) * cGauss d α₂ (z - y) = cGauss d (α₁ + α₂) (z - x)`. -/
theorem cGauss_conv (d : ℕ) {α₁ α₂ : ℂ} (h₁ : 0 < α₁.re) (h₂ : 0 < α₂.re) (x z : V d) :
    (∫ y : V d, cGauss d α₁ (y - x) * cGauss d α₂ (z - y)) = cGauss d (α₁ + α₂) (z - x) := by
  have hα₁0 : α₁ ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at h₁; linarith
  have hα₂0 : α₂ ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at h₂; linarith
  have hα12_re : 0 < (α₁ + α₂).re := by rw [Complex.add_re]; linarith
  have hα12_0 : α₁ + α₂ ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hα12_re; linarith
  let w : V d := z - x
  have htr : (∫ y : V d, cGauss d α₁ (y - x) * cGauss d α₂ (z - y)) =
      ∫ v : V d, cGauss d α₁ v * cGauss d α₂ (w - v) := by
    have h1 := (integral_add_left_eq_self (μ := volume)
      (fun y : V d => cGauss d α₁ (y - x) * cGauss d α₂ (z - y)) x).symm
    rw [h1]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only
    have hv1 : x + v - x = v := by abel
    have hv2 : z - (x + v) = w - v := by dsimp only [w]; abel
    rw [hv1, hv2]
  rw [htr]
  unfold cGauss
  have hpull : (∫ v : V d,
        ((4 * (Real.pi : ℂ) * α₁) ^ (-(d : ℂ) / 2) * Complex.exp (-((‖v‖ ^ 2 : ℝ) : ℂ) / (4 * α₁))) *
        ((4 * (Real.pi : ℂ) * α₂) ^ (-(d : ℂ) / 2) * Complex.exp (-((‖w - v‖ ^ 2 : ℝ) : ℂ) / (4 * α₂)))) =
      (4 * (Real.pi : ℂ) * α₁) ^ (-(d : ℂ) / 2) * (4 * (Real.pi : ℂ) * α₂) ^ (-(d : ℂ) / 2) *
        Complex.exp (-((‖w‖ ^ 2 : ℝ) : ℂ) / (4 * α₂)) *
        ∫ v : V d, Complex.exp (-((4 * α₁)⁻¹ + (4 * α₂)⁻¹) * (‖v‖ : ℂ) ^ 2 +
          ((2 * α₂)⁻¹) * ((inner ℝ w v : ℝ) : ℂ)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    have hnorm_sub : ‖w - v‖ ^ 2 = ‖w‖ ^ 2 - 2 * inner ℝ w v + ‖v‖ ^ 2 := norm_sub_sq_real w v
    have hexp_eq : Complex.exp (-((‖v‖ ^ 2 : ℝ) : ℂ) / (4 * α₁)) *
          Complex.exp (-((‖w - v‖ ^ 2 : ℝ) : ℂ) / (4 * α₂)) =
        Complex.exp (-((‖w‖ ^ 2 : ℝ) : ℂ) / (4 * α₂)) *
          Complex.exp (-((4 * α₁)⁻¹ + (4 * α₂)⁻¹) * (‖v‖ : ℂ) ^ 2 +
            (2 * α₂)⁻¹ * ((inner ℝ w v : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, hnorm_sub]
      congr 1
      push_cast
      field_simp [hα₁0, hα₂0]
      ring
    calc ((4 * (Real.pi : ℂ) * α₁) ^ (-(d : ℂ) / 2) * Complex.exp (-((‖v‖ ^ 2 : ℝ) : ℂ) / (4 * α₁))) *
          ((4 * (Real.pi : ℂ) * α₂) ^ (-(d : ℂ) / 2) * Complex.exp (-((‖w - v‖ ^ 2 : ℝ) : ℂ) / (4 * α₂)))
        = (4 * (Real.pi : ℂ) * α₁) ^ (-(d : ℂ) / 2) * (4 * (Real.pi : ℂ) * α₂) ^ (-(d : ℂ) / 2) *
          (Complex.exp (-((‖v‖ ^ 2 : ℝ) : ℂ) / (4 * α₁)) * Complex.exp (-((‖w - v‖ ^ 2 : ℝ) : ℂ) / (4 * α₂))) := by ring
      _ = _ := by rw [hexp_eq]; ring
  rw [hpull]
  let b : ℂ := (4 * α₁)⁻¹ + (4 * α₂)⁻¹
  have hb_re : 0 < b.re := by
    dsimp only [b]
    have h41 : (4 * α₁).re = 4 * α₁.re := by simp
    have h42 : (4 * α₂).re = 4 * α₂.re := by simp
    rw [Complex.add_re, Complex.inv_re, Complex.inv_re, h41, h42,
      Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofNat]
    have hns1 : 0 < Complex.normSq α₁ := Complex.normSq_pos.mpr hα₁0
    have hns2 : 0 < Complex.normSq α₂ := Complex.normSq_pos.mpr hα₂0
    positivity
  have hb_eq : b = (α₁ + α₂) / (4 * α₁ * α₂) := by
    dsimp only [b]; field_simp [hα₁0, hα₂0]; ring
  rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add hb_re (2 * α₂)⁻¹ w, finrank_euclideanSpace_fin]
  -- Combine exponentials
  have hexp_comb : Complex.exp (-((‖w‖ ^ 2 : ℝ) : ℂ) / (4 * α₂)) *
        Complex.exp (((2 * α₂)⁻¹) ^ 2 * (‖w‖ : ℂ) ^ 2 / (4 * b)) =
      Complex.exp (-((‖w‖ ^ 2 : ℝ) : ℂ) / (4 * (α₁ + α₂))) := by
    rw [← Complex.exp_add, hb_eq]
    congr 1
    push_cast
    field_simp [hα₁0, hα₂0, hα12_0]
    ring
  -- Combine complex powers (4 π α₁)^{-d/2} * (4 π α₂)^{-d/2} * (π / b)^{d/2} = (4 π (α₁ + α₂))^{-d/2}
  have hpow_comb : (4 * (Real.pi : ℂ) * α₁) ^ (-(d : ℂ) / 2) * (4 * (Real.pi : ℂ) * α₂) ^ (-(d : ℂ) / 2) *
        ((Real.pi : ℂ) / b) ^ ((d : ℂ) / 2) = (4 * (Real.pi : ℂ) * (α₁ + α₂)) ^ (-(d : ℂ) / 2) := by
    have hpi_b : (Real.pi : ℂ) / b = (4 * (Real.pi : ℂ) * α₁) * (4 * (Real.pi : ℂ) * α₂) /
        (4 * (Real.pi : ℂ) * (α₁ + α₂)) := by
      rw [hb_eq]
      have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hα₁0, hα₂0, hα12_0, hpi0]
    have harg_lt : ∀ {z : ℂ}, 0 < z.re → |z.arg| < Real.pi / 2 := fun {z} hz =>
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
    have hw1_re : 0 < (4 * (Real.pi : ℂ) * α₁).re := by
      have : (4 * (Real.pi : ℂ) * α₁).re = 4 * Real.pi * α₁.re := by simp [mul_assoc]
      rw [this]; positivity
    have hw2_re : 0 < (4 * (Real.pi : ℂ) * α₂).re := by
      have : (4 * (Real.pi : ℂ) * α₂).re = 4 * Real.pi * α₂.re := by simp [mul_assoc]
      rw [this]; positivity
    have hw12_re : 0 < (4 * (Real.pi : ℂ) * (α₁ + α₂)).re := by
      have : (4 * (Real.pi : ℂ) * (α₁ + α₂)).re = 4 * Real.pi * (α₁.re + α₂.re) := by
        simp [mul_assoc, Complex.add_re]
      rw [this]; positivity
    have h1 := harg_lt hw1_re
    have h2 := harg_lt hw2_re
    have h12 := harg_lt hw12_re
    have hmul_cpow : ∀ (z₁ z₂ : ℂ) (s : ℂ), |z₁.arg| < Real.pi / 2 → |z₂.arg| < Real.pi / 2 →
        (z₁ * z₂) ^ s = z₁ ^ s * z₂ ^ s := fun z₁ z₂ s hz₁ hz₂ =>
      Complex.mul_cpow (by
        rw [Set.mem_Ioc]
        have h1' := abs_lt.mp hz₁; have h2' := abs_lt.mp hz₂
        constructor <;> linarith) s
    -- Also for (π / b) = ((4 π α₁) * (4 π α₂)) * (4 π (α₁ + α₂))⁻¹:
    -- Better: check arg(z₁ * z₂) = arg z₁ + arg z₂, and arg(π / b) ∈ (-π/2, π/2) since Re(π / b) > 0!
    -- Even simpler: (w₁ * w₂) = (π / b) * w₁₂ where BOTH Re(π / b) > 0 AND Re(w₁₂) > 0!
    have hpb_re : 0 < ((Real.pi : ℂ) / b).re := by
      rw [Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, add_zero]
      have hnb : 0 < Complex.normSq b := Complex.normSq_pos.mpr (fun h0 => by rw [h0, Complex.zero_re] at hb_re; linarith)
      positivity
    have hpb_arg := harg_lt hpb_re
    have heq_prod : (4 * (Real.pi : ℂ) * α₁) * (4 * (Real.pi : ℂ) * α₂) =
        ((Real.pi : ℂ) / b) * (4 * (Real.pi : ℂ) * (α₁ + α₂)) := by
      rw [hpi_b]
      have hne : 4 * (Real.pi : ℂ) * (α₁ + α₂) ≠ 0 :=
        fun h0 => by rw [h0, Complex.zero_re] at hw12_re; linarith
      field_simp [hne]
    have hcp1 : ((4 * (Real.pi : ℂ) * α₁) * (4 * (Real.pi : ℂ) * α₂)) ^ (-(d : ℂ) / 2) =
        (4 * (Real.pi : ℂ) * α₁) ^ (-(d : ℂ) / 2) * (4 * (Real.pi : ℂ) * α₂) ^ (-(d : ℂ) / 2) :=
      hmul_cpow _ _ _ h1 h2
    have hcp2 : (((Real.pi : ℂ) / b) * (4 * (Real.pi : ℂ) * (α₁ + α₂))) ^ (-(d : ℂ) / 2) =
        ((Real.pi : ℂ) / b) ^ (-(d : ℂ) / 2) * (4 * (Real.pi : ℂ) * (α₁ + α₂)) ^ (-(d : ℂ) / 2) :=
      hmul_cpow _ _ _ hpb_arg h12
    have hcp_eq : (4 * (Real.pi : ℂ) * α₁) ^ (-(d : ℂ) / 2) * (4 * (Real.pi : ℂ) * α₂) ^ (-(d : ℂ) / 2) =
        ((Real.pi : ℂ) / b) ^ (-(d : ℂ) / 2) * (4 * (Real.pi : ℂ) * (α₁ + α₂)) ^ (-(d : ℂ) / 2) := by
      rw [← hcp1, ← hcp2, heq_prod]
    rw [hcp_eq]
    have hpb0 : (Real.pi : ℂ) / b ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hpb_re; linarith
    calc ((Real.pi : ℂ) / b) ^ (-(d : ℂ) / 2) * (4 * (Real.pi : ℂ) * (α₁ + α₂)) ^ (-(d : ℂ) / 2) *
          ((Real.pi : ℂ) / b) ^ ((d : ℂ) / 2)
        = (((Real.pi : ℂ) / b) ^ (-(d : ℂ) / 2) * ((Real.pi : ℂ) / b) ^ ((d : ℂ) / 2)) *
          (4 * (Real.pi : ℂ) * (α₁ + α₂)) ^ (-(d : ℂ) / 2) := by ring
      _ = (4 * (Real.pi : ℂ) * (α₁ + α₂)) ^ (-(d : ℂ) / 2) := by
          rw [← Complex.cpow_add _ _ hpb0, show -(d : ℂ) / 2 + (d : ℂ) / 2 = 0 by ring,
            Complex.cpow_zero, one_mul]
  calc (4 * (Real.pi : ℂ) * α₁) ^ (-(d : ℂ) / 2) * (4 * (Real.pi : ℂ) * α₂) ^ (-(d : ℂ) / 2) *
        Complex.exp (-((‖w‖ ^ 2 : ℝ) : ℂ) / (4 * α₂)) *
        (((Real.pi : ℂ) / b) ^ ((d : ℂ) / 2) * Complex.exp (((2 * α₂)⁻¹) ^ 2 * (‖w‖ : ℂ) ^ 2 / (4 * b)))
      = ((4 * (Real.pi : ℂ) * α₁) ^ (-(d : ℂ) / 2) * (4 * (Real.pi : ℂ) * α₂) ^ (-(d : ℂ) / 2) *
          ((Real.pi : ℂ) / b) ^ ((d : ℂ) / 2)) *
        (Complex.exp (-((‖w‖ ^ 2 : ℝ) : ℂ) / (4 * α₂)) *
          Complex.exp (((2 * α₂)⁻¹) ^ 2 * (‖w‖ : ℂ) ^ 2 / (4 * b))) := by ring
    _ = (4 * (Real.pi : ℂ) * (α₁ + α₂)) ^ (-(d : ℂ) / 2) *
        Complex.exp (-((‖w‖ ^ 2 : ℝ) : ℂ) / (4 * (α₁ + α₂))) := by rw [hpow_comb, hexp_comb]

/-- Exact complex heat PDE for `cGauss`:
`HasDerivAt (fun s => cGauss d (s * α) z) (α * lap (cGauss d (s * α)) z) s` for `s > 0`, `0 < α.re`. -/
theorem cGauss_contDiff (d : ℕ) (α : ℂ) : ContDiff ℝ ∞ (cGauss d α) := by
  unfold cGauss
  refine contDiff_const.mul ?_
  have h1 : ContDiff ℝ ∞ (fun z : V d => ‖z‖ ^ 2) := contDiff_id.norm_sq ℝ
  exact (((Complex.ofRealCLM.contDiff.comp h1).neg).div_const (4 * α)).cexp

theorem cGauss_partialAt (d : ℕ) {α : ℂ} (hα : α ≠ 0) (z : V d) (i : Fin d) :
    partialAt i (cGauss d α) z = (-(z i : ℂ) / (2 * α)) * cGauss d α z := by
  have hline : HasDerivAt (fun t : ℝ => z + t • axis i) (axis i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (axis i)).const_add z
  have hnorm_line : HasDerivAt (fun t : ℝ => ‖z + t • axis i‖ ^ 2) (2 * z i) 0 := by
    have heq : (fun t : ℝ => ‖z + t • axis i‖ ^ 2) = fun t => ‖z‖ ^ 2 + (2 * z i) * t + t ^ 2 := by
      ext t
      rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have ha1 : ‖axis i‖ = 1 := by simp [axis]
      have hin : inner ℝ z (axis i) = z i := by simp [axis, EuclideanSpace.inner_single_right]
      rw [ha1, hin]; ring
    rw [heq]
    have hd1 : HasDerivAt (fun t : ℝ => ‖z‖ ^ 2 + (2 * z i) * t + t ^ 2) (2 * z i) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => ‖z‖ ^ 2 + (2 * z i) * t) (2 * z i) 0 :=
        (((hasDerivAt_id' (0 : ℝ)).const_mul (2 * z i)).const_add (‖z‖ ^ 2)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * (0 : ℝ)) 0 := by
        simpa using hasDerivAt_pow 2 (0 : ℝ)
      exact (h1.fun_add h2).congr_deriv (by ring)
    exact hd1
  have harg_line : HasDerivAt (fun t : ℝ => -((‖z + t • axis i‖ ^ 2 : ℝ) : ℂ) / (4 * α))
      (-(z i : ℂ) / (2 * α)) 0 := by
    have h1 := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hnorm_line).neg).div_const (4 * α)
    refine h1.congr_deriv ?_
    change -(((2 * z i : ℝ) : ℂ)) / (4 * α) = -(z i : ℂ) / (2 * α)
    push_cast; field_simp [hα]; ring
  have hfull : HasDerivAt (fun t : ℝ => cGauss d α (z + t • axis i))
      ((4 * (Real.pi : ℂ) * α) ^ (-(d : ℂ) / 2) *
        (Complex.exp (-((‖z‖ ^ 2 : ℝ) : ℂ) / (4 * α)) * (-(z i : ℂ) / (2 * α)))) 0 := by
    have h0 := (harg_line.cexp).const_mul ((4 * (Real.pi : ℂ) * α) ^ (-(d : ℂ) / 2))
    simpa [cGauss] using h0
  have hf_line : HasDerivAt (fun t : ℝ => cGauss d α (z + t • axis i))
      (partialAt i (cGauss d α) z) 0 := by
    have hfd : HasFDerivAt (cGauss d α) (fderiv ℝ (cGauss d α) z) (z + (0 : ℝ) • axis i) := by
      rw [zero_smul, add_zero]
      exact ((cGauss_contDiff d α).differentiable (by simp) z).hasFDerivAt
    exact hfd.comp_hasDerivAt 0 hline
  have heq := hf_line.unique hfull
  rw [heq]; unfold cGauss; ring

theorem cGauss_lap (d : ℕ) {α : ℂ} (hα : α ≠ 0) (z : V d) :
    lap (cGauss d α) z = ((-(d : ℂ) / (2 * α)) + ((‖z‖ ^ 2 : ℝ) : ℂ) / (4 * α ^ 2)) * cGauss d α z := by
  rw [lap_eq_sum_partialAt (cGauss_contDiff d α) z]
  have hpar2 : ∀ i : Fin d, partialAt i (partialAt i (cGauss d α)) z =
      ((-1 / (2 * α)) + ((z i : ℂ) ^ 2) / (4 * α ^ 2)) * cGauss d α z := fun i => by
    have heq_f : partialAt i (cGauss d α) = fun y => (-(y i : ℂ) / (2 * α)) * cGauss d α y :=
      funext fun y => cGauss_partialAt d hα y i
    rw [heq_f]
    have hline : HasDerivAt (fun t : ℝ => z + t • axis i) (axis i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (axis i)).const_add z
    have hcoord : HasDerivAt (fun t : ℝ => -(((z + t • axis i) i : ℝ) : ℂ) / (2 * α)) (-1 / (2 * α)) 0 := by
      have h1 : (fun t : ℝ => (z + t • axis i) i) = fun t => z i + t := by
        ext t; simp [axis, EuclideanSpace.single]
      have heq_c : (fun t : ℝ => -(((z + t • axis i) i : ℝ) : ℂ) / (2 * α)) =
          fun t : ℝ => -(((z i + t : ℝ) : ℂ)) / (2 * α) := by
        ext t; rw [congrFun h1 t]
      rw [heq_c]
      have hd1 : HasDerivAt (fun t : ℝ => z i + t) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add (z i)
      have hd2 := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hd1).neg).div_const (2 * α)
      refine hd2.congr_deriv ?_; simp
    have hcg : HasDerivAt (fun t : ℝ => cGauss d α (z + t • axis i))
        ((-(z i : ℂ) / (2 * α)) * cGauss d α z) 0 := by
      have hfd : HasFDerivAt (cGauss d α) (fderiv ℝ (cGauss d α) z) (z + (0 : ℝ) • axis i) := by
        rw [zero_smul, add_zero]
        exact ((cGauss_contDiff d α).differentiable (by simp) z).hasFDerivAt
      have hval : fderiv ℝ (cGauss d α) z (axis i) = (-(z i : ℂ) / (2 * α)) * cGauss d α z :=
        cGauss_partialAt d hα z i
      exact (hfd.comp_hasDerivAt 0 hline).congr_deriv hval
    have hprod := hcoord.mul hcg
    have hleft : HasDerivAt (fun t : ℝ => (-( (z + t • axis i) i : ℂ) / (2 * α)) * cGauss d α (z + t • axis i))
        (partialAt i (fun y : V d => (-(y i : ℂ) / (2 * α)) * cGauss d α y) z) 0 := by
      have hcd : ContDiff ℝ ∞ (fun y : V d => (-(y i : ℂ) / (2 * α)) * cGauss d α y) := by
        have hproj : ContDiff ℝ ∞ (fun y : V d => (y i : ℂ)) :=
          Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
        exact ((hproj.neg).div_const (2 * α)).mul (cGauss_contDiff d α)
      have hfd : HasFDerivAt (fun y : V d => (-(y i : ℂ) / (2 * α)) * cGauss d α y)
          (fderiv ℝ (fun y : V d => (-(y i : ℂ) / (2 * α)) * cGauss d α y) z) (z + (0 : ℝ) • axis i) := by
        rw [zero_smul, add_zero]
        exact (hcd.differentiable (by simp) z).hasFDerivAt
      exact hfd.comp_hasDerivAt 0 hline
    have heq := hleft.unique hprod
    rw [heq]
    simp only [zero_smul, add_zero]
    field_simp [hα]; ring
  simp_rw [hpar2, ← Finset.sum_mul]
  congr 1
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.sum_div]
  have hnorm_sum : (∑ i : Fin d, (z i : ℂ) ^ 2) = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.norm_sq_eq]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Real.norm_eq_abs, sq_abs]
  rw [hnorm_sum]; ring

theorem cGauss_hasDerivAt_time (d : ℕ) {α : ℂ} (hα : 0 < α.re) {s : ℝ} (hs : 0 < s) (z : V d) :
    HasDerivAt (fun r : ℝ => cGauss d ((r : ℂ) * α) z) (α * lap (cGauss d ((s : ℂ) * α)) z) s := by
  have hα0 : α ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hα; linarith
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hsα0 : (s : ℂ) * α ≠ 0 := mul_ne_zero hs0 hα0
  have h1 : HasDerivAt (fun r : ℝ => (4 * (Real.pi : ℂ) * ((r : ℂ) * α)) ^ (-(d : ℂ) / 2))
      ((-(d : ℂ) / 2) * (s : ℂ)⁻¹ * (4 * (Real.pi : ℂ) * ((s : ℂ) * α)) ^ (-(d : ℂ) / 2)) s := by
    have hsplit : ∀ᶠ r : ℝ in 𝓝 s,
        (4 * (Real.pi : ℂ) * ((r : ℂ) * α)) ^ (-(d : ℂ) / 2) =
          ((r ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * (4 * (Real.pi : ℂ) * α) ^ (-(d : ℂ) / 2) := by
      filter_upwards [lt_mem_nhds hs] with r hr
      have hmul : 4 * (Real.pi : ℂ) * ((r : ℂ) * α) = (r : ℂ) * (4 * (Real.pi : ℂ) * α) := by ring
      rw [hmul, Complex.ofReal_mul_cpow hr.le,
        show (-(d : ℂ) / 2) = ((-(d : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow hr.le]
    have hdr : HasDerivAt (fun r : ℝ => ((r ^ (-(d : ℝ) / 2) : ℝ) : ℂ))
        (((-(d : ℝ) / 2 : ℝ) : ℂ) * ((s ^ (-(d : ℝ) / 2 - 1) : ℝ) : ℂ)) s := by
      have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s
        (Real.hasDerivAt_rpow_const (p := -(d : ℝ) / 2) (Or.inl hs.ne'))
      exact h.congr_deriv (by simp [Complex.ofReal_mul])
    refine (hdr.mul_const _).congr_of_eventuallyEq hsplit |>.congr_deriv ?_
    have hmul_s : 4 * (Real.pi : ℂ) * ((s : ℂ) * α) = (s : ℂ) * (4 * (Real.pi : ℂ) * α) := by ring
    rw [hmul_s, Complex.ofReal_mul_cpow hs.le,
      show (-(d : ℂ) / 2) = ((-(d : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow hs.le]
    have hsub_r : s ^ (-(d : ℝ) / 2 - 1) = s⁻¹ * s ^ (-(d : ℝ) / 2) := by
      rw [sub_eq_add_neg, Real.rpow_add hs, Real.rpow_neg_one]; ring
    rw [hsub_r]; push_cast; ring
  have h2 : HasDerivAt (fun r : ℝ => Complex.exp (-((‖z‖ ^ 2 : ℝ) : ℂ) / (4 * ((r : ℂ) * α))))
      (Complex.exp (-((‖z‖ ^ 2 : ℝ) : ℂ) / (4 * ((s : ℂ) * α))) *
        (((‖z‖ ^ 2 : ℝ) : ℂ) / (4 * (s : ℂ) ^ 2 * α))) s := by
    have hlin : HasDerivAt (fun r : ℝ => 4 * ((r : ℂ) * α)) (4 * α) s := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const α).const_mul 4
    have hinv := (hlin.inv (mul_ne_zero (by norm_num) hsα0)).const_mul (-((‖z‖ ^ 2 : ℝ) : ℂ))
    have hinv' : HasDerivAt (fun r : ℝ => -((‖z‖ ^ 2 : ℝ) : ℂ) / (4 * ((r : ℂ) * α)))
        (((‖z‖ ^ 2 : ℝ) : ℂ) / (4 * (s : ℂ) ^ 2 * α)) s := by
      refine (hinv.congr_of_eventuallyEq (Eventually.of_forall fun r => by simp [div_eq_mul_inv])).congr_deriv ?_
      field_simp [hs0, hα0]
    exact hinv'.cexp
  have hprod := h1.mul h2
  refine hprod.congr_deriv ?_
  rw [cGauss_lap d hsα0 z]
  unfold cGauss
  field_simp [hs0, hα0]

/-- Exact half-space reflected normal integral:
`∫ z₀ in Ioi 0, (4 π α)^{-(n+1)/2} exp(-z₀² / α) = (1 / 4) * (4 π α)^{-n/2}` for `0 < α.re`. -/
theorem cGauss_boundary_normal_integral (n : ℕ) {α : ℂ} (hα : 0 < α.re) :
    (∫ z₀ : ℝ in Ioi 0, (4 * (Real.pi : ℂ) * α) ^ (-((n + 1 : ℕ) : ℂ) / 2) *
        Complex.exp (-((z₀ : ℂ) ^ 2) / α)) =
      (1 / 4 : ℂ) * (4 * (Real.pi : ℂ) * α) ^ (-(n : ℂ) / 2) := by
  have hα0 : α ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hα; linarith
  have hinv_re : 0 < α⁻¹.re := by
    rw [Complex.inv_re]
    have hns : 0 < Complex.normSq α := Complex.normSq_pos.mpr hα0
    positivity
  rw [integral_const_mul]
  have hrew : (fun z₀ : ℝ => Complex.exp (-((z₀ : ℂ) ^ 2) / α)) =
      fun z₀ : ℝ => Complex.exp (-α⁻¹ * (z₀ : ℂ) ^ 2) := by
    ext z₀; congr 1; ring
  rw [hrew, integral_gaussian_complex_Ioi hinv_re]
  rw [div_inv_eq_mul]
  have h4pi_re : 0 < (4 * (Real.pi : ℂ) * α).re := by
    have : (4 * (Real.pi : ℂ) * α).re = 4 * Real.pi * α.re := by simp [mul_assoc]
    rw [this]; positivity
  have h4pi0 : 4 * (Real.pi : ℂ) * α ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at h4pi_re; linarith
  have hpi_a : ((Real.pi : ℂ) * α) ^ (1 / 2 : ℂ) = (1 / 2 : ℂ) * (4 * (Real.pi : ℂ) * α) ^ (1 / 2 : ℂ) := by
    have h4 : (4 : ℂ) * ((Real.pi : ℂ) * α) = 4 * (Real.pi : ℂ) * α := by ring
    rw [← h4, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num,
      Complex.ofReal_mul_cpow (by norm_num : (0 : ℝ) ≤ 4)]
    have h4half : ((4 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = 2 := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow (by norm_num)]
      norm_cast
      rw [← Real.sqrt_eq_rpow]
      norm_num
    rw [h4half]; ring
  rw [hpi_a]
  have hexp_split : -((n + 1 : ℕ) : ℂ) / 2 + 1 / 2 = -(n : ℂ) / 2 := by push_cast; ring
  calc (4 * (Real.pi : ℂ) * α) ^ (-((n + 1 : ℕ) : ℂ) / 2) *
        ((1 / 2 : ℂ) * (4 * (Real.pi : ℂ) * α) ^ (1 / 2 : ℂ) / 2)
      = (1 / 4 : ℂ) * ((4 * (Real.pi : ℂ) * α) ^ (-((n + 1 : ℕ) : ℂ) / 2) *
          (4 * (Real.pi : ℂ) * α) ^ (1 / 2 : ℂ)) := by ring
    _ = (1 / 4 : ℂ) * (4 * (Real.pi : ℂ) * α) ^ (-(n : ℂ) / 2) := by
        rw [← Complex.cpow_add _ _ h4pi0, hexp_split]

/-- Exact 1D half-line reflected Gaussian convolution: for `0 < α.re`, `z₀ : ℝ`, `s ∈ {1, -1}`:
`∫ z in Ioi 0, (g(z - z₀) + s * g(z + z₀))² dz = (4 π α)^{-1/2} * (1 + s * exp(-z₀² / α))`
where `g(r) = (2 π α)^{-1/2} exp(-r² / (2 α))` is the `α/2` 1D heat kernel! -/
theorem halfLine_cGauss_sq_integral {α : ℂ} (hα : 0 < α.re) (z₀ : ℝ) {s : ℝ} (hs : s ^ 2 = 1) :
    let g1 : ℝ → ℂ := fun r => (2 * (Real.pi : ℂ) * α) ^ (-(1 : ℂ) / 2) * Complex.exp (-((r : ℂ) ^ 2) / (2 * α))
    (∫ z : ℝ in Ioi 0, (g1 (z - z₀) + (s : ℂ) * g1 (z + z₀)) ^ 2) =
      (4 * (Real.pi : ℂ) * α) ^ (-(1 : ℂ) / 2) * (1 + (s : ℂ) * Complex.exp (-((z₀ : ℂ) ^ 2) / α)) := by
  intro g1
  have hα0 : α ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hα; linarith
  have hinv_re : 0 < α⁻¹.re := by
    rw [Complex.inv_re]
    have hns : 0 < Complex.normSq α := Complex.normSq_pos.mpr hα0
    positivity
  -- Symmetry trick: g1(z - z₀) + s * g1(z + z₀) is even (s = 1) or odd (s = -1), so its square is EVEN!
  have heven : ∀ z : ℝ, (g1 (-z - z₀) + (s : ℂ) * g1 (-z + z₀)) ^ 2 =
      (g1 (z - z₀) + (s : ℂ) * g1 (z + z₀)) ^ 2 := fun z => by
    have hg_even : ∀ r : ℝ, g1 (-r) = g1 r := fun r => by simp [g1]
    have h1 : g1 (-z - z₀) = g1 (z + z₀) := by rw [show -z - z₀ = -(z + z₀) by ring, hg_even]
    have h2 : g1 (-z + z₀) = g1 (z - z₀) := by rw [show -z + z₀ = -(z - z₀) by ring, hg_even]
    rw [h1, h2]
    have hsC : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
    linear_combination (g1 (z + z₀) ^ 2 - g1 (z - z₀) ^ 2) * (-hsC)
  have hint_full : Integrable (fun z : ℝ => (g1 (z - z₀) + (s : ℂ) * g1 (z + z₀)) ^ 2) := by
    have h1 : ∀ a : ℝ, Integrable (fun z : ℝ => g1 (z - a) ^ 2) := fun a => by
      have hsc := (integrable_cexp_neg_mul_sq hinv_re).comp_sub_right a
      refine (hsc.const_mul (((2 * (Real.pi : ℂ) * α) ^ (-(1 : ℂ) / 2)) ^ 2)).congr
        (Eventually.of_forall fun z => ?_)
      dsimp only [g1]
      rw [mul_pow, ← Complex.exp_natCast_mul]
      congr 2; push_cast; ring
    have hcross : Integrable (fun z : ℝ => g1 (z - z₀) * g1 (z + z₀)) := by
      refine ((integrable_cexp_neg_mul_sq hinv_re).const_mul
        ((((2 * (Real.pi : ℂ) * α) ^ (-(1 : ℂ) / 2)) ^ 2) * Complex.exp (-((z₀ : ℂ) ^ 2) / α))).congr
        (Eventually.of_forall fun z => ?_)
      dsimp only [g1]
      have : (2 * (Real.pi : ℂ) * α) ^ (-(1 : ℂ) / 2) * Complex.exp (-((z - z₀ : ℝ) : ℂ) ^ 2 / (2 * α)) *
          ((2 * (Real.pi : ℂ) * α) ^ (-(1 : ℂ) / 2) * Complex.exp (-((z + z₀ : ℝ) : ℂ) ^ 2 / (2 * α))) =
        ((2 * (Real.pi : ℂ) * α) ^ (-(1 : ℂ) / 2)) ^ 2 *
          Complex.exp (-((z₀ : ℂ) ^ 2) / α) * Complex.exp (-α⁻¹ * (z : ℂ) ^ 2) := by
        calc (2 * (Real.pi : ℂ) * α) ^ (-(1 : ℂ) / 2) * Complex.exp (-((z - z₀ : ℝ) : ℂ) ^ 2 / (2 * α)) *
              ((2 * (Real.pi : ℂ) * α) ^ (-(1 : ℂ) / 2) * Complex.exp (-((z + z₀ : ℝ) : ℂ) ^ 2 / (2 * α)))
            = ((2 * (Real.pi : ℂ) * α) ^ (-(1 : ℂ) / 2)) ^ 2 *
              (Complex.exp (-((z - z₀ : ℝ) : ℂ) ^ 2 / (2 * α)) * Complex.exp (-((z + z₀ : ℝ) : ℂ) ^ 2 / (2 * α))) := by ring
          _ = ((2 * (Real.pi : ℂ) * α) ^ (-(1 : ℂ) / 2)) ^ 2 *
              (Complex.exp (-((z₀ : ℂ) ^ 2) / α) * Complex.exp (-α⁻¹ * (z : ℂ) ^ 2)) := by
              rw [← Complex.exp_add, ← Complex.exp_add]
              congr 2; push_cast; field_simp [hα0]; ring
          _ = _ := by ring
      exact this.symm
    have hsum := ((h1 z₀).add ((hcross.const_mul (2 * (s : ℂ))))).add ((h1 (-z₀)).const_mul ((s : ℂ) ^ 2))
    refine hsum.congr (Eventually.of_forall fun z => ?_)
    dsimp only [Pi.add_apply]
    have hzm : z - -z₀ = z + z₀ := by ring
    rw [hzm]; ring
  -- Half-line integral = (1/2) * full-line integral by evenness!
  have hhalf : (∫ z : ℝ in Ioi 0, (g1 (z - z₀) + (s : ℂ) * g1 (z + z₀)) ^ 2) =
      (1 / 2 : ℂ) * ∫ z : ℝ, (g1 (z - z₀) + (s : ℂ) * g1 (z + z₀)) ^ 2 := by
    have hsplit := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hint_full
    rw [compl_Ioi] at hsplit
    have hneg : (∫ z : ℝ in Iic 0, (g1 (z - z₀) + (s : ℂ) * g1 (z + z₀)) ^ 2) =
        ∫ z : ℝ in Ioi 0, (g1 (z - z₀) + (s : ℂ) * g1 (z + z₀)) ^ 2 := by
      have hc := (integral_comp_neg_Ioi (0 : ℝ) (fun z : ℝ => (g1 (z - z₀) + (s : ℂ) * g1 (z + z₀)) ^ 2)).symm
      rw [neg_zero] at hc
      rw [hc]
      exact setIntegral_congr_fun measurableSet_Ioi fun z _ => heven z
    rw [hneg] at hsplit
    linear_combination (1 / 2 : ℂ) * hsplit
  rw [hhalf]
  -- Evaluate each term of the full-line integral!
  have hI1 : ∀ a : ℝ, (∫ z : ℝ, g1 (z - a) ^ 2) = (4 * (Real.pi : ℂ) * α) ^ (-(1 : ℂ) / 2) := fun a => by
    rw [integral_sub_right_eq_self (fun z => g1 z ^ 2) a]
    have heq : (fun z : ℝ => g1 z ^ 2) = fun z : ℝ =>
        ((2 * (Real.pi : ℂ) * α) ^ (-(1 : ℂ) / 2)) ^ 2 * Complex.exp (-α⁻¹ * (z : ℂ) ^ 2) := by
      ext z; dsimp only [g1]; rw [mul_pow, ← Complex.exp_natCast_mul]; congr 2; push_cast; ring
    rw [heq, integral_const_mul, integral_gaussian_complex hinv_re, div_inv_eq_mul]
    have h2pi_re : 0 < (2 * (Real.pi : ℂ) * α).re := by
      have : (2 * (Real.pi : ℂ) * α).re = 2 * Real.pi * α.re := by simp [mul_assoc]
      rw [this]; positivity
    have h2pi0 : 2 * (Real.pi : ℂ) * α ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at h2pi_re; linarith
    have hsq_pow : ((2 * (Real.pi : ℂ) * α) ^ (-(1 : ℂ) / 2)) ^ 2 = (2 * (Real.pi : ℂ) * α)⁻¹ := by
      rw [sq, ← Complex.cpow_add _ _ h2pi0, show -(1 : ℂ) / 2 + -(1 : ℂ) / 2 = -1 by ring, Complex.cpow_neg_one]
    have h4pi_split : (4 * (Real.pi : ℂ) * α) ^ (-(1 : ℂ) / 2) =
        (1 / 2 : ℂ) * ((Real.pi : ℂ) * α) ^ (-(1 : ℂ) / 2) := by
      rw [show 4 * (Real.pi : ℂ) * α = ((4 : ℝ) : ℂ) * ((Real.pi : ℂ) * α) by norm_num; ring,
        Complex.ofReal_mul_cpow (by norm_num : (0 : ℝ) ≤ 4)]
      have h4m : ((4 : ℝ) : ℂ) ^ (-(1 : ℂ) / 2) = 1 / 2 := by
        rw [show (-(1 : ℂ) / 2) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow (by norm_num)]
        norm_cast
        rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
        norm_num
      rw [h4m]
    have hpa_re : 0 < ((Real.pi : ℂ) * α).re := by
      have : ((Real.pi : ℂ) * α).re = Real.pi * α.re := by simp
      rw [this]; positivity
    have hpa0 : (Real.pi : ℂ) * α ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hpa_re; linarith
    rw [hsq_pow, h4pi_split]
    have hpa_inv : ((Real.pi : ℂ) * α)⁻¹ * ((Real.pi : ℂ) * α) ^ (1 / 2 : ℂ) =
        ((Real.pi : ℂ) * α) ^ (-(1 : ℂ) / 2) := by
      rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hpa0]; congr 1; ring
    calc (2 * (Real.pi : ℂ) * α)⁻¹ * ((Real.pi : ℂ) * α) ^ (1 / 2 : ℂ)
        = (1 / 2 : ℂ) * (((Real.pi : ℂ) * α)⁻¹ * ((Real.pi : ℂ) * α) ^ (1 / 2 : ℂ)) := by
          rw [mul_assoc, mul_inv]; ring
      _ = (1 / 2 : ℂ) * ((Real.pi : ℂ) * α) ^ (-(1 : ℂ) / 2) := by rw [hpa_inv]
  have hIcross : (∫ z : ℝ, g1 (z - z₀) * g1 (z + z₀)) =
      Complex.exp (-((z₀ : ℂ) ^ 2) / α) * (4 * (Real.pi : ℂ) * α) ^ (-(1 : ℂ) / 2) := by
    have heq : (fun z : ℝ => g1 (z - z₀) * g1 (z + z₀)) =
        fun z => Complex.exp (-((z₀ : ℂ) ^ 2) / α) * g1 z ^ 2 := by
      ext z; dsimp only [g1]
      rw [mul_pow, ← Complex.exp_natCast_mul]
      calc (2 * (Real.pi : ℂ) * α) ^ (-(1 : ℂ) / 2) * Complex.exp (-((z - z₀ : ℝ) : ℂ) ^ 2 / (2 * α)) *
            ((2 * (Real.pi : ℂ) * α) ^ (-(1 : ℂ) / 2) * Complex.exp (-((z + z₀ : ℝ) : ℂ) ^ 2 / (2 * α)))
          = ((2 * (Real.pi : ℂ) * α) ^ (-(1 : ℂ) / 2)) ^ 2 *
            (Complex.exp (-((z - z₀ : ℝ) : ℂ) ^ 2 / (2 * α)) * Complex.exp (-((z + z₀ : ℝ) : ℂ) ^ 2 / (2 * α))) := by ring
        _ = Complex.exp (-((z₀ : ℂ) ^ 2) / α) * (((2 * (Real.pi : ℂ) * α) ^ (-(1 : ℂ) / 2)) ^ 2 *
            Complex.exp (((2 : ℕ) : ℂ) * (-((z : ℂ) ^ 2) / (2 * α)))) := by
            rw [← Complex.exp_add, mul_left_comm, ← Complex.exp_add]
            congr 2; push_cast; field_simp [hα0]; ring
    rw [heq, integral_const_mul]
    have h0 := hI1 0
    simp only [sub_zero] at h0
    rw [h0]
  have h1_int : ∀ a : ℝ, Integrable (fun z : ℝ => g1 (z - a) ^ 2) := fun a => by
    have hsc := (integrable_cexp_neg_mul_sq hinv_re).comp_sub_right a
    refine (hsc.const_mul (((2 * (Real.pi : ℂ) * α) ^ (-(1 : ℂ) / 2)) ^ 2)).congr
      (Eventually.of_forall fun z => ?_)
    dsimp only [g1]; rw [mul_pow, ← Complex.exp_natCast_mul]; congr 2; push_cast; ring
  have hcr_int : Integrable (fun z : ℝ => g1 (z - z₀) * g1 (z + z₀)) := by
    have heq : (fun z : ℝ => g1 (z - z₀) * g1 (z + z₀)) =
        fun z => Complex.exp (-((z₀ : ℂ) ^ 2) / α) * g1 (z - 0) ^ 2 := by
      ext z; dsimp only [g1]; rw [sub_zero, mul_pow, ← Complex.exp_natCast_mul]
      calc (2 * (Real.pi : ℂ) * α) ^ (-(1 : ℂ) / 2) * Complex.exp (-((z - z₀ : ℝ) : ℂ) ^ 2 / (2 * α)) *
            ((2 * (Real.pi : ℂ) * α) ^ (-(1 : ℂ) / 2) * Complex.exp (-((z + z₀ : ℝ) : ℂ) ^ 2 / (2 * α)))
          = ((2 * (Real.pi : ℂ) * α) ^ (-(1 : ℂ) / 2)) ^ 2 *
            (Complex.exp (-((z - z₀ : ℝ) : ℂ) ^ 2 / (2 * α)) * Complex.exp (-((z + z₀ : ℝ) : ℂ) ^ 2 / (2 * α))) := by ring
        _ = Complex.exp (-((z₀ : ℂ) ^ 2) / α) * (((2 * (Real.pi : ℂ) * α) ^ (-(1 : ℂ) / 2)) ^ 2 *
            Complex.exp (((2 : ℕ) : ℂ) * (-((z : ℂ) ^ 2) / (2 * α)))) := by
            rw [← Complex.exp_add, mul_left_comm, ← Complex.exp_add]
            congr 2; push_cast; field_simp [hα0]; ring
    rw [heq]; exact (h1_int 0).const_mul _
  have hi_a : Integrable (fun z : ℝ => (2 * (s : ℂ)) * (g1 (z - z₀) * g1 (z + z₀))) :=
    hcr_int.const_mul (2 * (s : ℂ))
  have hi_b : Integrable (fun z : ℝ => ((s : ℂ) ^ 2) * g1 (z - (-z₀)) ^ 2) :=
    (h1_int (-z₀)).const_mul ((s : ℂ) ^ 2)
  have hexp_sq : (fun z : ℝ => (g1 (z - z₀) + (s : ℂ) * g1 (z + z₀)) ^ 2) =
      fun z => (g1 (z - z₀) ^ 2 + (2 * (s : ℂ)) * (g1 (z - z₀) * g1 (z + z₀))) +
        ((s : ℂ) ^ 2) * g1 (z - (-z₀)) ^ 2 := by
    ext z; rw [sub_neg_eq_add]; ring
  have hi_add : Integrable (fun z : ℝ => g1 (z - z₀) ^ 2 + (2 * (s : ℂ)) * (g1 (z - z₀) * g1 (z + z₀))) :=
    (h1_int z₀).add hi_a
  rw [hexp_sq, integral_add hi_add hi_b,
    integral_add (h1_int z₀) hi_a, integral_const_mul, integral_const_mul,
    hI1 z₀, hI1 (-z₀), hIcross]
  have hsC : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  rw [hsC]; ring

/-! ## Section 4: Exact Fourier-Laplace identity for `(4 π (h² + i t h))^{-m/2}` & heat-damped `totalConvK` -/

/-- Exact Laplace representation of `(1 + i s)^{-m/2}` for `m ≥ 1` and `s : ℝ`:
`(1 + i s)^{-m/2} = (Γ(m/2))⁻¹ ∫ u in Ioi 0, u^{m/2 - 1} exp(-u (1 + i s))`. -/
theorem one_add_I_mul_cpow_neg_half {m : ℕ} (hm : 1 ≤ m) (s : ℝ) :
    (1 + Complex.I * (s : ℂ)) ^ (-(m : ℂ) / 2) =
      ((Real.Gamma ((m : ℝ) / 2) : ℂ))⁻¹ *
        ∫ u : ℝ in Ioi 0, ((u ^ ((m : ℝ) / 2 - 1) : ℝ) : ℂ) *
          Complex.exp (-(u : ℂ) * (1 + Complex.I * (s : ℂ))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) / 2 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  -- Direct Gamma integral for complex w with Re w > 0: ∫_0^∞ u^{r-1} e^{-w u} du = Γ(r) w^{-r}
  -- Proof via analytic continuation on {Re w > 0} or direct substitution?
  -- Even simpler: prove via Complex.Gamma_eq_integral? Actually let's check via holomorphicity / identity on ℝ₊!
  -- Wait: for s : ℝ, differentiate in s OR prove the exact identity for ANY w with Re w > 0!
  let w : ℂ := 1 + Complex.I * (s : ℂ)
  have hw_re : 0 < w.re := by simp [w]
  have hGamma : (∫ u : ℝ in Ioi 0, ((u ^ ((m : ℝ) / 2 - 1) : ℝ) : ℂ) * Complex.exp (-(u : ℂ) * w)) =
      (Real.Gamma ((m : ℝ) / 2) : ℂ) * w ^ (-(m : ℂ) / 2) := by
    -- Proof by induction on m? Wait: step by 2 via IBP, base cases m = 1 (Gaussian!) and m = 2 (1D exp)!
    -- HOLY COW!! INDUCTION BY 2 ON m HAS ZERO COMPLEX ANALYTIC CONTINUATION!!
    -- Base case m = 1: u^{-1/2} e^{-w u} with u = x^2 (du = 2 x dx) gives 2 ∫_0^∞ e^{-w x^2} dx = √π w^{-1/2}!
    -- Base case m = 2: ∫_0^∞ e^{-w u} du = w^{-1} = Γ(1) w^{-1}!
    -- Step m → m + 2: IBP gives ∫_0^∞ u^{m/2} e^{-w u} du = (m/2) w^{-1} ∫_0^∞ u^{m/2 - 1} e^{-w u} du!
    have hstep : ∀ k : ℕ, 1 ≤ k →
        (∫ u : ℝ in Ioi 0, ((u ^ ((k : ℝ) / 2 - 1) : ℝ) : ℂ) * Complex.exp (-(u : ℂ) * w)) =
          (Real.Gamma ((k : ℝ) / 2) : ℂ) * w ^ (-(k : ℂ) / 2) := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro hk
        match k with
        | 0 => omega
        | 1 =>
          -- Base case k = 1: substitute u = x^2 on (0, ∞)!
          have hsub : (∫ u : ℝ in Ioi 0, ((u ^ ((1 : ℝ) / 2 - 1) : ℝ) : ℂ) * Complex.exp (-(u : ℂ) * w)) =
              2 * ∫ x : ℝ in Ioi 0, Complex.exp (-w * (x : ℂ) ^ 2) := by
            have hchg := MeasureTheory.integral_comp_rpow_Ioi_of_pos (p := (2 : ℝ)) zero_lt_two
              (g := fun u : ℝ => ((u ^ ((1 : ℝ) / 2 - 1) : ℝ) : ℂ) * Complex.exp (-(u : ℂ) * w))
            rw [← hchg, ← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
            have hx_pos : 0 < x := hx
            rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two, Complex.real_smul]
            have hsq_rpow : (x ^ 2) ^ ((1 : ℝ) / 2 - 1) = x⁻¹ := by
              rw [show (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) by norm_num, ← Real.rpow_natCast x 2,
                ← Real.rpow_mul hx_pos.le, show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num,
                Real.rpow_neg_one]
            rw [hsq_rpow]
            have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
            push_cast
            have hmul : (2 : ℂ) * (x : ℂ) * (x : ℂ)⁻¹ = 2 := by field_simp [hxC]
            calc (2 : ℂ) * (x : ℂ) * ((x : ℂ)⁻¹ * Complex.exp (-((x : ℂ) ^ 2) * w))
                = ((2 : ℂ) * (x : ℂ) * (x : ℂ)⁻¹) * Complex.exp (-w * (x : ℂ) ^ 2) := by ring_nf
              _ = 2 * Complex.exp (-w * (x : ℂ) ^ 2) := by rw [hmul]
          simp only [Nat.cast_one]
          rw [hsub, integral_gaussian_complex_Ioi hw_re, Real.Gamma_one_half_eq]
          have hw0 : w ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hw_re; linarith
          have hdiv_pow : ((Real.pi : ℂ) / w) ^ (1 / 2 : ℂ) =
              ((Real.sqrt Real.pi : ℝ) : ℂ) * w ^ (-(1 : ℂ) / 2) := by
            rw [div_eq_mul_inv, Complex.ofReal_mul_cpow Real.pi_pos.le,
              Complex.inv_cpow_eq_ite]
            have hneg_im : ¬ (w.arg = Real.pi) := fun h => by
              have := Complex.arg_eq_pi_iff.mp h; linarith
            rw [ite_eq_right_iff.mpr (fun h => absurd h hneg_im), ← Complex.cpow_neg]
            congr 1
            · rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
                ← Complex.ofReal_cpow Real.pi_pos.le, Real.sqrt_eq_rpow]
            · congr 1; ring
          rw [hdiv_pow]; ring
        | 2 =>
          -- Base case k = 2: ∫_0^∞ e^{-w u} du = w⁻¹ = Γ(1) w^{-1}!
          have h2eq : ∀ u ∈ Ioi (0 : ℝ),
              (((u ^ (((2 : ℕ) : ℝ) / 2 - 1) : ℝ) : ℂ) * Complex.exp (-(u : ℂ) * w)) =
                Complex.exp (-(u : ℂ) * w) := fun u _ => by
            rw [show ((2 : ℕ) : ℝ) / 2 - 1 = 0 by norm_num, Real.rpow_zero, Complex.ofReal_one, one_mul]
          rw [setIntegral_congr_fun measurableSet_Ioi h2eq]
          have hw0 : w ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hw_re; linarith
          have hint : IntegrableOn (fun u : ℝ => Complex.exp (-(u : ℂ) * w)) (Ioi 0) := by
            refine (integrableOn_exp_mul_Ioi (show -w.re < 0 by linarith) 0).mono'
              (by fun_prop : Continuous fun u : ℝ => Complex.exp (-(u : ℂ) * w)).aestronglyMeasurable
              (Eventually.of_forall fun u => by
                rw [Complex.norm_exp]; simp [mul_comm])
          have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
            (f := fun u : ℝ => -w⁻¹ * Complex.exp (-(u : ℂ) * w))
            (f' := fun u : ℝ => Complex.exp (-(u : ℂ) * w)) (a := (0 : ℝ)) (m := (0 : ℂ))
            (fun u _ => by
              have hd1 : HasDerivAt (fun r : ℝ => -(r : ℂ) * w) (-w) u := by
                simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).neg.mul_const w
              refine (hd1.cexp.const_mul (-w⁻¹)).congr_deriv ?_
              field_simp [hw0])
            hint
            (by
              have ht : Tendsto (fun u : ℝ => ‖-w⁻¹ * Complex.exp (-(u : ℂ) * w)‖) atTop (𝓝 0) := by
                have heq : (fun u : ℝ => ‖-w⁻¹ * Complex.exp (-(u : ℂ) * w)‖) =
                    fun u => ‖w⁻¹‖ * Real.exp (-w.re * u) := by
                  ext u; rw [norm_mul, norm_neg, Complex.norm_exp]; congr 2; simp [mul_comm]
                rw [heq]
                have hlim : Tendsto (fun u : ℝ => -w.re * u) atTop atBot :=
                  Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
                simpa using (Real.tendsto_exp_atBot.comp hlim).const_mul ‖w⁻¹‖
              exact tendsto_zero_iff_norm_tendsto_zero.mpr ht)
          rw [hftc, show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.Gamma_one, Complex.ofReal_one,
            one_mul, show -((2 : ℕ) : ℂ) / 2 = -1 by push_cast; ring, Complex.cpow_neg_one]
          simp
        | k' + 3 =>
          -- Inductive step: k = (k' + 1) + 2, IBP on (0, ∞)!
          let r : ℝ := ((k' + 1 : ℕ) : ℝ) / 2
          have hr_pos : 0 < r := by dsimp only [r]; positivity
          have hw0 : w ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hw_re; linarith
          have hih := ih (k' + 1) (by omega) (by omega)
          -- Clean integrability helper for u^p e^{-w u} on Ioi 0 for any p > -1
          have hint_pow : ∀ p : ℝ, -1 < p →
              IntegrableOn (fun u : ℝ => ((u ^ p : ℝ) : ℂ) * Complex.exp (-(u : ℂ) * w)) (Ioi 0) := fun p hp => by
            have hgam : IntegrableOn (fun v : ℝ => v ^ p * Real.exp (-v)) (Ioi 0) := by
              have h1 := Real.GammaIntegral_convergent (show 0 < p + 1 by linarith)
              refine h1.congr_fun (fun v _ => ?_) measurableSet_Ioi
              rw [add_sub_cancel_right, mul_comm]
            have hcomp : IntegrableOn (fun u : ℝ => (w.re * u) ^ p * Real.exp (-(w.re * u))) (Ioi 0) := by
              have h1 : Integrable (Set.indicator (Ioi 0) (fun v : ℝ => v ^ p * Real.exp (-v))) :=
                hgam.integrable_indicator measurableSet_Ioi
              have h2 := h1.comp_mul_left' hw_re.ne'
              rw [← integrable_indicator_iff measurableSet_Ioi]
              refine h2.congr (Eventually.of_forall fun u => ?_)
              by_cases hu : 0 < u
              · have hu' : 0 < w.re * u := mul_pos hw_re hu
                simp [mem_Ioi, hu, hu']
              · have hu' : ¬ (0 < w.re * u) := fun h => hu ((mul_pos_iff_of_pos_left hw_re).mp h)
                simp [mem_Ioi, hu, hu']
            have hreal : IntegrableOn (fun u : ℝ => u ^ p * Real.exp (-w.re * u)) (Ioi 0) := by
              refine IntegrableOn.congr_fun (hcomp.const_mul (w.re ^ (-p))) (fun u hu => ?_) measurableSet_Ioi
              have hu_pos : 0 < u := hu
              rw [Real.mul_rpow hw_re.le hu_pos.le, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hw_re,
                neg_add_cancel, Real.rpow_zero, one_mul, neg_mul]
            refine hreal.mono' ?_ ?_
            · have hc : ContinuousOn (fun u : ℝ => ((u ^ p : ℝ) : ℂ) * Complex.exp (-(u : ℂ) * w)) (Ioi 0) :=
                (Complex.continuous_ofReal.continuousOn.comp
                  (continuousOn_id.rpow_const fun u hu => Or.inl (ne_of_gt (mem_Ioi.mp hu)))
                  (mapsTo_univ _ _)).mul (by fun_prop : Continuous fun u : ℝ => Complex.exp (-(u : ℂ) * w)).continuousOn
              exact hc.aestronglyMeasurable measurableSet_Ioi
            · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
              have hu_pos : 0 < u := hu
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hu_pos.le p),
                Complex.norm_exp]
              have hre : (-(u : ℂ) * w).re = -w.re * u := by simp [mul_comm]
              rw [hre]
          have hint1 := hint_pow r (by linarith)
          have hint2 := hint_pow (r - 1) (by linarith)
          have hftc := integral_Ioi_of_hasDerivAt_of_tendsto
            (f := fun u : ℝ => ((u ^ r : ℝ) : ℂ) * Complex.exp (-(u : ℂ) * w))
            (f' := fun u : ℝ => ((r : ℂ) * (((u ^ (r - 1) : ℝ) : ℂ) * Complex.exp (-(u : ℂ) * w))) -
              w * (((u ^ r : ℝ) : ℂ) * Complex.exp (-(u : ℂ) * w)))
            (a := (0 : ℝ)) (m := (0 : ℂ))
            (((Complex.continuous_ofReal.comp (Real.continuous_rpow_const hr_pos.le)).continuousAt.mul
              (by fun_prop : Continuous fun u : ℝ => Complex.exp (-(u : ℂ) * w)).continuousAt).continuousWithinAt)
            (fun u hu => by
              have hu_pos : 0 < u := hu
              have hd1 : HasDerivAt (fun x : ℝ => ((x ^ r : ℝ) : ℂ))
                  ((r : ℂ) * ((u ^ (r - 1) : ℝ) : ℂ)) u := by
                have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u
                  (Real.hasDerivAt_rpow_const (p := r) (Or.inl hu_pos.ne'))
                exact h.congr_deriv (by simp [Complex.ofReal_mul])
              have hd2 : HasDerivAt (fun x : ℝ => Complex.exp (-(x : ℂ) * w))
                  (Complex.exp (-(u : ℂ) * w) * (-w)) u := by
                have hl : HasDerivAt (fun x : ℝ => -(x : ℂ) * w) (-w) u := by
                  simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).neg.mul_const w
                exact hl.cexp
              refine (hd1.mul hd2).congr_deriv ?_; ring)
            ((hint2.const_mul (r : ℂ)).sub (hint1.const_mul w))
            (by
              have hnorm : Tendsto (fun u : ℝ => ‖((u ^ r : ℝ) : ℂ) * Complex.exp (-(u : ℂ) * w)‖) atTop (𝓝 0) := by
                let m0 : ℕ := Nat.ceil r
                have hle : ∀ᶠ u : ℝ in atTop,
                    ‖((u ^ r : ℝ) : ℂ) * Complex.exp (-(u : ℂ) * w)‖ ≤
                      u ^ m0 * Real.exp (-w.re * u) := by
                  filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
                  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) r),
                    Complex.norm_exp, show (-(u : ℂ) * w).re = -w.re * u by simp [mul_comm]]
                  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
                  rw [← Real.rpow_natCast u m0]
                  exact Real.rpow_le_rpow_of_exponent_le hu (Nat.le_ceil r)
                have hlim : Tendsto (fun u : ℝ => u ^ m0 * Real.exp (-w.re * u)) atTop (𝓝 0) := by
                  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m0).comp
                    (Tendsto.const_mul_atTop hw_re tendsto_id)
                  have h2 := h1.const_mul (w.re ^ m0)⁻¹
                  rw [mul_zero] at h2
                  refine h2.congr fun u => ?_
                  simp only [Function.comp_apply, id_eq, mul_pow, neg_mul]
                  field_simp [hw_re.ne']
                exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hle hlim
              exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm)
          simp only [Real.zero_rpow hr_pos.ne', Complex.ofReal_zero, zero_mul, sub_zero] at hftc
          rw [integral_sub (hint2.const_mul (r : ℂ)) (hint1.const_mul w),
            integral_const_mul, integral_const_mul] at hftc
          have heq_int : w * (∫ u : ℝ in Ioi 0, ((u ^ r : ℝ) : ℂ) * Complex.exp (-(u : ℂ) * w)) =
              (r : ℂ) * (∫ u : ℝ in Ioi 0, ((u ^ (r - 1) : ℝ) : ℂ) * Complex.exp (-(u : ℂ) * w)) :=
            (sub_eq_zero.mp hftc).symm
          have hpow_r : ((k' + 3 : ℕ) : ℝ) / 2 - 1 = r := by dsimp only [r]; push_cast; ring
          have hgam_r : Real.Gamma (((k' + 3 : ℕ) : ℝ) / 2) = r * Real.Gamma r := by
            rw [show ((k' + 3 : ℕ) : ℝ) / 2 = r + 1 by dsimp only [r]; push_cast; ring]
            exact Real.Gamma_add_one hr_pos.ne'
          have hcp_r : w ^ (-((k' + 3 : ℕ) : ℂ) / 2) = w⁻¹ * w ^ (-((k' + 1 : ℕ) : ℂ) / 2) := by
            rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hw0]
            congr 1; push_cast; ring
          rw [hpow_r, hgam_r, Complex.ofReal_mul, hcp_r]
          have hsol := congrArg (w⁻¹ * ·) heq_int
          rw [← mul_assoc, inv_mul_cancel₀ hw0, one_mul] at hsol
          rw [hsol, hih]
          ring
    exact hstep m hm
  rw [hGamma, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hm_pos).ne'), one_mul]

/-- Exact heat-damped convolution comparison:
`∑' j, kT s₀ (E/h - h μ_j) * w_j` equals `(e^E / (2π)) ∫ e^{i t E/h} χ_{s₀, h}(t) ∑' j, e^{-(h² + i t h) μ_j} w_j dt`
up to `O(h^{3 - d})` uniformly for `E ∈ [1/2, 2]` and `0 < h ≤ 1`! -/
def dampedWin (s₀ h t : ℝ) : ℂ :=
  ((kHat (t / s₀) : ℝ) : ℂ) -
    Complex.I * (h : ℂ) * ((deriv (fun r : ℝ => kHat (r / s₀)) t : ℝ) : ℂ) -
    ((h ^ 2 / 2 : ℝ) : ℂ) * ((iteratedDeriv 2 (fun r : ℝ => kHat (r / s₀)) t : ℝ) : ℂ)

theorem dampedWin_eq_zero_of_abs_ge {s₀ : ℝ} (hs₀ : 0 < s₀) (h : ℝ) {t : ℝ} (ht : s₀ ≤ |t|) :
    dampedWin s₀ h t = 0 := by
  have hk_zero : ∀ r : ℝ, (2 / 3) * s₀ ≤ |r| → kHat (r / s₀) = 0 := fun r hr =>
    kHat_eq_zero_of_abs_ge (by rw [abs_div, abs_of_pos hs₀, le_div_iff₀ hs₀]; exact hr)
  have hlt : (2 / 3) * s₀ < |t| := by linarith
  have hopen : IsOpen {r : ℝ | (2 / 3) * s₀ < |r|} := isOpen_lt continuous_const continuous_abs
  have hev : (fun r : ℝ => kHat (r / s₀)) =ᶠ[𝓝 t] fun _ => 0 :=
    Filter.Eventually.mono (hopen.mem_nhds hlt) fun r hr => hk_zero r hr.le
  have h0 : kHat (t / s₀) = 0 := hev.eq_of_nhds
  have h1 : deriv (fun r : ℝ => kHat (r / s₀)) t = 0 := by rw [hev.deriv_eq, deriv_const]
  have h2 : iteratedDeriv 2 (fun r : ℝ => kHat (r / s₀)) t = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hev1 : deriv (fun r : ℝ => kHat (r / s₀)) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [hev.eventuallyEq_nhds] with r hr
      rw [hr.deriv_eq, deriv_const]
    rw [hev1.deriv_eq, deriv_const]
  simp [dampedWin, h0, h1, h2]

/-- Exact 1D Fourier identity for `dampedWin`:
`(2π)⁻¹ ∫ e^{i t u} dampedWin s₀ h t dt = (1 - h u + h² u² / 2) * kT s₀ u`! -/
theorem fourier_dampedWin_eq {s₀ : ℝ} (hs₀ : 0 < s₀) (h u : ℝ) :
    (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * dampedWin s₀ h t =
      (((1 - h * u + h ^ 2 * u ^ 2 / 2) * kT s₀ u : ℝ) : ℂ) := by
  let f : ℝ → ℝ := fun t => kHat (t / s₀)
  have hf_cd : ContDiff ℝ ∞ f := kHat_contDiff.comp (contDiff_id.div_const s₀)
  have hf_zero : ∀ r : ℕ, ∀ t : ℝ, s₀ ≤ |t| → iteratedDeriv r f t = 0 := by
    intro r t ht
    have hlt : (2 / 3) * s₀ < |t| := by linarith
    have hopen : IsOpen {x : ℝ | (2 / 3) * s₀ < |x|} := isOpen_lt continuous_const continuous_abs
    have hev : f =ᶠ[𝓝 t] fun _ => 0 :=
      Filter.Eventually.mono (hopen.mem_nhds hlt) fun x hx =>
        kHat_eq_zero_of_abs_ge (by rw [abs_div, abs_of_pos hs₀, le_div_iff₀ hs₀]; exact hx.le)
    have hstep : ∀ k : ℕ, iteratedDeriv k f =ᶠ[𝓝 t] fun _ => 0 := by
      intro k
      induction k with
      | zero => simpa [iteratedDeriv_zero] using hev
      | succ k ih =>
        filter_upwards [ih.eventuallyEq_nhds] with x hx
        rw [iteratedDeriv_succ, hx.deriv_eq, deriv_const]
    exact (hstep r).eq_of_nhds
  -- Integration by parts on [-s₀, s₀] for any smooth compactly supported φ : ℝ → ℝ!
  have hibp : ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → (∀ t : ℝ, s₀ ≤ |t| → φ t = 0) →
      (∫ t : ℝ, Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * ((deriv φ t : ℝ) : ℂ)) =
        -Complex.I * (u : ℂ) * ∫ t : ℝ, Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * (φ t : ℂ) := by
    intro φ hφ hφ0
    have hφ'_zero : ∀ t : ℝ, s₀ < |t| → deriv φ t = 0 := fun t ht => by
      have hopen : IsOpen {x : ℝ | s₀ < |x|} := isOpen_lt continuous_const continuous_abs
      have hev : φ =ᶠ[𝓝 t] fun _ => 0 := Filter.Eventually.mono (hopen.mem_nhds ht) fun x hx => hφ0 x hx.le
      rw [hev.deriv_eq, deriv_const]
    have hred : ∀ (ψ : ℝ → ℝ), (∀ t : ℝ, s₀ < |t| → ψ t = 0) →
        (∫ t : ℝ, Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * (ψ t : ℂ)) =
          ∫ t in (-s₀)..s₀, Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * (ψ t : ℂ) := fun ψ hψ0 => by
      rw [intervalIntegral.integral_of_le (by linarith), setIntegral_congr_set Ioc_ae_eq_Icc,
        ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      by_cases ht : t ∈ Icc (-s₀) s₀
      · simp [ht]
      · simp only [Set.indicator_of_notMem ht]
        have hgt : s₀ < |t| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at ht
          rcases ht with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        rw [hψ0 t hgt, Complex.ofReal_zero, mul_zero]
    rw [hred (deriv φ) hφ'_zero, hred φ (fun t ht => hφ0 t ht.le)]
    have hprod_d : ∀ t : ℝ, HasDerivAt
        (fun r : ℝ => Complex.exp (Complex.I * ((r * u : ℝ) : ℂ)) * (φ r : ℂ))
        (Complex.I * (u : ℂ) * (Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * (φ t : ℂ)) +
          Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * ((deriv φ t : ℝ) : ℂ)) t := fun t => by
      have hd1 : HasDerivAt (fun r : ℝ => Complex.exp (Complex.I * ((r * u : ℝ) : ℂ)))
          (Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * (Complex.I * (u : ℂ))) t := by
        have hl : HasDerivAt (fun r : ℝ => Complex.I * ((r * u : ℝ) : ℂ)) (Complex.I * (u : ℂ)) t := by
          have h1 := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (u : ℂ)).const_mul Complex.I
          simpa [Complex.ofReal_mul] using h1
        exact hl.cexp
      have hd2 : HasDerivAt (fun r : ℝ => (φ r : ℂ)) ((deriv φ t : ℝ) : ℂ) t :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t ((hφ.differentiable (by simp) t).hasDerivAt)
      refine (hd1.mul hd2).congr_deriv ?_; ring
    have hcont1 : Continuous (fun t : ℝ => Complex.I * (u : ℂ) *
        (Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * (φ t : ℂ))) := by
      have hc := hφ.continuous; fun_prop
    have hcont2 : Continuous (fun t : ℝ => Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
        ((deriv φ t : ℝ) : ℂ)) := by
      have hc := (contDiff_deriv_infty' hφ).continuous; fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hprod_d t) ((hcont1.add hcont2).intervalIntegrable (-s₀) s₀)
    have hb1 : φ s₀ = 0 := hφ0 s₀ (by rw [abs_of_pos hs₀])
    have hb2 : φ (-s₀) = 0 := hφ0 (-s₀) (by rw [abs_neg, abs_of_pos hs₀])
    rw [hb1, hb2, Complex.ofReal_zero, mul_zero, mul_zero, sub_self,
      intervalIntegral.integral_add (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul] at hftc
    linear_combination hftc
  have hi0 : Integrable (fun t : ℝ => Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * (f t : ℂ)) := by
    have hcs : HasCompactSupport (fun t : ℝ => Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * (f t : ℂ)) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -s₀) (b := s₀)) fun t ht => by
        by_contra hnot
        have hge : s₀ ≤ |t| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hnot
          rcases hnot with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        exact ht (by simp [show f t = 0 from by simpa [iteratedDeriv_zero] using hf_zero 0 t hge])
    exact ((by have := hf_cd.continuous; fun_prop : Continuous _).integrable_of_hasCompactSupport hcs)
  have hi1 : Integrable (fun t : ℝ => Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * ((deriv f t : ℝ) : ℂ)) := by
    have hcs : HasCompactSupport (fun t : ℝ => Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * ((deriv f t : ℝ) : ℂ)) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -s₀) (b := s₀)) fun t ht => by
        by_contra hnot
        have hge : s₀ ≤ |t| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hnot
          rcases hnot with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        exact ht (by simp [show deriv f t = 0 from by simpa [iteratedDeriv_one] using hf_zero 1 t hge])
    exact ((by have := (contDiff_deriv_infty' hf_cd).continuous; fun_prop : Continuous _).integrable_of_hasCompactSupport hcs)
  have hi2 : Integrable (fun t : ℝ => Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * ((iteratedDeriv 2 f t : ℝ) : ℂ)) := by
    have hcs : HasCompactSupport (fun t : ℝ => Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * ((iteratedDeriv 2 f t : ℝ) : ℂ)) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -s₀) (b := s₀)) fun t ht => by
        by_contra hnot
        have hge : s₀ ≤ |t| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hnot
          rcases hnot with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        exact ht (by simp [hf_zero 2 t hge])
    exact ((by have := (contDiff_iteratedDeriv_infty' hf_cd 2).continuous; fun_prop : Continuous _).integrable_of_hasCompactSupport hcs)
  have hi1c : Integrable (fun t : ℝ => (Complex.I * (h : ℂ)) * (Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * ((deriv f t : ℝ) : ℂ))) :=
    hi1.const_mul (Complex.I * (h : ℂ))
  have hi2c : Integrable (fun t : ℝ => ((h ^ 2 / 2 : ℝ) : ℂ) * (Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * ((iteratedDeriv 2 f t : ℝ) : ℂ))) :=
    hi2.const_mul ((h ^ 2 / 2 : ℝ) : ℂ)
  have hsplit : (fun t : ℝ => Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * dampedWin s₀ h t) =
      fun t => (Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * (f t : ℂ) -
        (Complex.I * (h : ℂ)) * (Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * ((deriv f t : ℝ) : ℂ))) -
        ((h ^ 2 / 2 : ℝ) : ℂ) * (Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * ((iteratedDeriv 2 f t : ℝ) : ℂ)) := by
    ext t; unfold dampedWin; dsimp only [f]; ring
  have hi01 : Integrable (fun t : ℝ => Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * (f t : ℂ) -
      (Complex.I * (h : ℂ)) * (Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * ((deriv f t : ℝ) : ℂ))) :=
    hi0.sub hi1c
  rw [hsplit, integral_sub hi01 hi2c,
    integral_sub hi0 hi1c, integral_const_mul, integral_const_mul]
  have hderiv1 := hibp f hf_cd (fun t ht => by simpa [iteratedDeriv_zero] using hf_zero 0 t ht)
  have hderiv2 : (∫ t : ℝ, Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * ((iteratedDeriv 2 f t : ℝ) : ℂ)) =
      -Complex.I * (u : ℂ) * ∫ t : ℝ, Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * ((deriv f t : ℝ) : ℂ) := by
    have h2 : iteratedDeriv 2 f = deriv (deriv f) := by
      ext t; rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [h2]
    exact hibp (deriv f) (contDiff_deriv_infty' hf_cd) (fun t ht => by simpa [iteratedDeriv_one] using hf_zero 1 t ht)
  rw [hderiv2, hderiv1]
  have hbase : (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * (f t : ℂ) = (kT s₀ u : ℂ) :=
    (kT_eq_fourier hs₀ u).symm
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  calc (2 * Real.pi : ℂ)⁻¹ *
        ((∫ t : ℝ, Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * (f t : ℂ)) -
          Complex.I * (h : ℂ) * (-Complex.I * (u : ℂ) * ∫ t : ℝ, Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * (f t : ℂ)) -
          ((h ^ 2 / 2 : ℝ) : ℂ) * (-Complex.I * (u : ℂ) * (-Complex.I * (u : ℂ) *
            ∫ t : ℝ, Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * (f t : ℂ))))
      = (1 - (h : ℂ) * (u : ℂ) + (h : ℂ) ^ 2 * (u : ℂ) ^ 2 / 2) *
          ((2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * (f t : ℂ)) := by
        rw [show ((h ^ 2 / 2 : ℝ) : ℂ) = (h : ℂ) ^ 2 / 2 by push_cast; ring]
        linear_combination ((2 * Real.pi : ℂ)⁻¹ * (∫ t : ℝ, Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * (f t : ℂ))) *
          ((h : ℂ) * (u : ℂ) - (h : ℂ) ^ 2 * (u : ℂ) ^ 2 / 2) * hI2
    _ = (((1 - h * u + h ^ 2 * u ^ 2 / 2) * kT s₀ u : ℝ) : ℂ) := by
        rw [hbase]; push_cast; ring

/-- Exact pointwise cubic remainder bound: `|(1 - w + w²/2) exp(w) - 1| ≤ (e² / 6) |w|³` for ALL `w ≤ 2`! -/
theorem heat_damp_cubic_remainder {w : ℝ} (hw : w ≤ 2) :
    |(1 - w + w ^ 2 / 2) * Real.exp w - 1| ≤ (Real.exp 2 / 6) * |w| ^ 3 := by
  let g : ℝ → ℝ := fun r => (1 - r + r ^ 2 / 2) * Real.exp r - 1
  have hgd : ∀ r : ℝ, HasDerivAt g ((r ^ 2 / 2) * Real.exp r) r := fun r => by
    have h1 : HasDerivAt (fun x : ℝ => 1 - x + x ^ 2 / 2) (-1 + r) r := by
      have ha := ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).add ((hasDerivAt_pow 2 r).div_const 2)
      refine ha.congr_deriv ?_; ring
    have h2 := (h1.mul (Real.hasDerivAt_exp r)).sub_const 1
    refine h2.congr_deriv ?_; ring
  have hg0 : g 0 = 0 := by simp [g]
  have hcont : Continuous (fun r : ℝ => (r ^ 2 / 2) * Real.exp r) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := w)
    (fun r _ => hgd r) (hcont.intervalIntegrable 0 w)
  rw [hg0, sub_zero] at hftc
  change |g w| ≤ _
  rw [← hftc]
  rcases le_or_gt 0 w with hw0 | hw0
  · rw [abs_of_nonneg (intervalIntegral.integral_nonneg hw0 fun r _ => by positivity)]
    have hle : (∫ r in (0 : ℝ)..w, (r ^ 2 / 2) * Real.exp r) ≤
        ∫ r in (0 : ℝ)..w, (Real.exp 2 / 2) * r ^ 2 := by
      refine intervalIntegral.integral_mono_on hw0 (hcont.intervalIntegrable 0 w)
        ((by fun_prop : Continuous fun r : ℝ => (Real.exp 2 / 2) * r ^ 2).intervalIntegrable 0 w) fun r hr => ?_
      have he : Real.exp r ≤ Real.exp 2 := Real.exp_le_exp.mpr (hr.2.trans hw)
      calc (r ^ 2 / 2) * Real.exp r ≤ (r ^ 2 / 2) * Real.exp 2 :=
            mul_le_mul_of_nonneg_left he (by positivity)
        _ = (Real.exp 2 / 2) * r ^ 2 := by ring
    have heval : (∫ r in (0 : ℝ)..w, (Real.exp 2 / 2) * r ^ 2) = (Real.exp 2 / 6) * w ^ 3 := by
      rw [intervalIntegral.integral_const_mul, integral_pow]
      norm_num; ring
    rw [heval] at hle
    rw [abs_of_nonneg hw0]
    exact hle
  · rw [intervalIntegral.integral_symm w 0, abs_neg,
      abs_of_nonneg (intervalIntegral.integral_nonneg hw0.le fun r _ => by positivity)]
    have hle : (∫ r in w..(0 : ℝ), (r ^ 2 / 2) * Real.exp r) ≤
        ∫ r in w..(0 : ℝ), (Real.exp 2 / 2) * r ^ 2 := by
      refine intervalIntegral.integral_mono_on hw0.le (hcont.intervalIntegrable w 0)
        ((by fun_prop : Continuous fun r : ℝ => (Real.exp 2 / 2) * r ^ 2).intervalIntegrable w 0) fun r hr => ?_
      have he : Real.exp r ≤ Real.exp 2 := Real.exp_le_exp.mpr (hr.2.trans (by norm_num))
      calc (r ^ 2 / 2) * Real.exp r ≤ (r ^ 2 / 2) * Real.exp 2 :=
            mul_le_mul_of_nonneg_left he (by positivity)
        _ = (Real.exp 2 / 2) * r ^ 2 := by ring
    have heval : (∫ r in w..(0 : ℝ), (Real.exp 2 / 2) * r ^ 2) = (Real.exp 2 / 6) * (-w) ^ 3 := by
      rw [intervalIntegral.integral_const_mul, integral_pow]
      norm_num; ring
    rw [heval] at hle
    rw [abs_of_neg hw0]
    exact hle

end Weyl.Dyn
