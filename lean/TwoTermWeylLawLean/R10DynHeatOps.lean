module

public import TwoTermWeylLawLean.R10DynHeatCancel

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal BigOperators ComplexConjugate Classical

namespace Weyl.Dyn

open Dirichlet Boundary MeasureId GaussDiv

variable {d n : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d}

/-! ## Section 1: Measurable bounded multipliers, HS algebra, and trace cyclicity -/

/-- Bounded measurable multiplication operator `u ↦ m * u` on `Space Ω`. -/
theorem mulMeasOp_memLp (hΩ : Domain Ω) {m : Func d} (hm : Measurable m)
    {M : ℝ} (_hM : 0 ≤ M) (hbd : ∀ x ∈ Ω, ‖m x‖ ≤ M) (u : Space Ω) :
    MemLp (fun x => m x * u x) 2 (dx Ω) := by
  refine ((Lp.memLp u).norm.const_mul M).mono'
    (hm.aestronglyMeasurable.mul (Lp.stronglyMeasurable u).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hbd x hx) (norm_nonneg _)

def mulMeasOp (hΩ : Domain Ω) {m : Func d} (hm : Measurable m)
    {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ x ∈ Ω, ‖m x‖ ≤ M) : Space Ω →L[ℂ] Space Ω := by
  let L : Space Ω →ₗ[ℂ] Space Ω :=
    { toFun := fun u => (mulMeasOp_memLp hΩ hm hM hbd u).toLp (fun x => m x * u x)
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [(mulMeasOp_memLp hΩ hm hM hbd (u + v)).coeFn_toLp,
          (mulMeasOp_memLp hΩ hm hM hbd u).coeFn_toLp,
          (mulMeasOp_memLp hΩ hm hM hbd v).coeFn_toLp,
          Lp.coeFn_add u v,
          Lp.coeFn_add ((mulMeasOp_memLp hΩ hm hM hbd u).toLp _) ((mulMeasOp_memLp hΩ hm hM hbd v).toLp _)]
          with x h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, mul_add]
      map_smul' := fun c u => by
        apply Lp.ext
        simp only [RingHom.id_apply]
        filter_upwards [(mulMeasOp_memLp hΩ hm hM hbd (c • u)).coeFn_toLp,
          (mulMeasOp_memLp hΩ hm hM hbd u).coeFn_toLp,
          Lp.coeFn_smul c u,
          Lp.coeFn_smul c ((mulMeasOp_memLp hΩ hm hM hbd u).toLp _)] with x h1 h2 h3 h4
        rw [h1, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring }
  refine L.mkContinuous M fun u => ?_
  have hsq : ‖L u‖ ^ 2 ≤ (M * ‖u‖) ^ 2 := by
    rw [mul_pow, ← L2_sq, ← L2_sq, ← integral_const_mul]
    refine integral_mono_ae ((Lp.memLp (L u)).norm.integrable_sq)
      ((Lp.memLp u).norm.integrable_sq.const_mul (M ^ 2)) ?_
    filter_upwards [(mulMeasOp_memLp hΩ hm hM hbd u).coeFn_toLp,
      ae_restrict_mem hΩ.2.2.1.measurableSet] with x hx hxΩ
    change ‖((mulMeasOp_memLp hΩ hm hM hbd u).toLp (fun x => m x * u x) : Func d) x‖ ^ 2 ≤ M ^ 2 * ‖u x‖ ^ 2
    rw [hx, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hbd x hxΩ) 2) (sq_nonneg _)
  exact le_of_sq_le_sq hsq (mul_nonneg hM (norm_nonneg u))

theorem mulMeasOp_ae (hΩ : Domain Ω) {m : Func d} (hm : Measurable m)
    {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ x ∈ Ω, ‖m x‖ ≤ M) (u : Space Ω) :
    (mulMeasOp hΩ hm hM hbd u : Func d) =ᵐ[dx Ω] fun x => m x * u x :=
  (mulMeasOp_memLp hΩ hm hM hbd u).coeFn_toLp

theorem opNorm_mulMeasOp_le (hΩ : Domain Ω) {m : Func d} (hm : Measurable m)
    {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ x ∈ Ω, ‖m x‖ ≤ M) :
    ‖mulMeasOp hΩ hm hM hbd‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun u => ?_
  have hsq : ‖mulMeasOp hΩ hm hM hbd u‖ ^ 2 ≤ (M * ‖u‖) ^ 2 := by
    rw [mul_pow, ← L2_sq, ← L2_sq, ← integral_const_mul]
    refine integral_mono_ae ((Lp.memLp _).norm.integrable_sq)
      ((Lp.memLp u).norm.integrable_sq.const_mul (M ^ 2)) ?_
    filter_upwards [mulMeasOp_ae hΩ hm hM hbd u,
      ae_restrict_mem hΩ.2.2.1.measurableSet] with x hx hxΩ
    rw [hx, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hbd x hxΩ) 2) (sq_nonneg _)
  exact le_of_sq_le_sq hsq (mul_nonneg hM (norm_nonneg u))

theorem mulMeasOp_adjoint_of_real (hΩ : Domain Ω) {f : V d → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ x ∈ Ω, ‖((f x : ℝ) : ℂ)‖ ≤ M) :
    (mulMeasOp hΩ (Complex.continuous_ofReal.measurable.comp hf) hM hbd).adjoint =
      mulMeasOp hΩ (Complex.continuous_ofReal.measurable.comp hf) hM hbd := by
  refine ContinuousLinearMap.ext fun u => ?_
  refine ext_inner_left ℂ fun v => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, inner_pair, inner_pair]
  have h1 := pair_congr (EventuallyEq.rfl (f := (u : Func d)))
    (mulMeasOp_ae hΩ (Complex.continuous_ofReal.measurable.comp hf) hM hbd v)
  have h2 := pair_congr (mulMeasOp_ae hΩ (Complex.continuous_ofReal.measurable.comp hf) hM hbd u)
    (EventuallyEq.rfl (f := (v : Func d)))
  rw [h1, h2]
  unfold pair
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only [Function.comp_apply]
  rw [map_mul, Complex.conj_ofReal]; ring

theorem integralOp_comp_mulMeasOp (hΩ : Domain Ω) {K : V d → V d → ℂ}
    (hK_meas : Measurable (Function.uncurry K))
    {B_K : ℝ} (hBK : 0 ≤ B_K) (hK_bd : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖K x y‖ ≤ B_K)
    {m : Func d} (hm : Measurable m) {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ x ∈ Ω, ‖m x‖ ≤ M)
    (hKm_meas : Measurable (Function.uncurry fun x y => K x y * m x))
    {B_Km : ℝ} (hBKm : 0 ≤ B_Km) (hKm_bd : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖K x y * m x‖ ≤ B_Km) :
    (integralOp hΩ hK_meas hBK hK_bd).comp (mulMeasOp hΩ hm hM hbd) =
      integralOp hΩ hKm_meas hBKm hKm_bd := by
  refine ContinuousLinearMap.ext fun u => Lp.ext ?_
  filter_upwards [integralOp_ae hΩ hK_meas hBK hK_bd (mulMeasOp hΩ hm hM hbd u),
    integralOp_ae hΩ hKm_meas hBKm hKm_bd u] with y hy1 hy2
  rw [ContinuousLinearMap.comp_apply, hy1, hy2]
  refine integral_congr_ae ?_
  filter_upwards [mulMeasOp_ae hΩ hm hM hbd u] with x hx
  rw [hx]; ring

theorem mulMeasOp_comp_integralOp (hΩ : Domain Ω) {K : V d → V d → ℂ}
    (hK_meas : Measurable (Function.uncurry K))
    {B_K : ℝ} (hBK : 0 ≤ B_K) (hK_bd : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖K x y‖ ≤ B_K)
    {m : Func d} (hm : Measurable m) {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ x ∈ Ω, ‖m x‖ ≤ M)
    (hmK_meas : Measurable (Function.uncurry fun x y => m y * K x y))
    {B_mK : ℝ} (hBmK : 0 ≤ B_mK) (hmK_bd : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖m y * K x y‖ ≤ B_mK) :
    (mulMeasOp hΩ hm hM hbd).comp (integralOp hΩ hK_meas hBK hK_bd) =
      integralOp hΩ hmK_meas hBmK hmK_bd := by
  refine ContinuousLinearMap.ext fun u => Lp.ext ?_
  filter_upwards [mulMeasOp_ae hΩ hm hM hbd (integralOp hΩ hK_meas hBK hK_bd u),
    integralOp_ae hΩ hK_meas hBK hK_bd u,
    integralOp_ae hΩ hmK_meas hBmK hmK_bd u] with y hy1 hy2 hy3
  rw [ContinuousLinearMap.comp_apply, hy1, hy2, hy3, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by ring)

/-- Triangle inequality for Hilbert-Schmidt operators on `Space Ω`. -/
theorem isHS_add (hS : BasisFor Ω D σ S) {A B : Space Ω →L[ℂ] Space Ω}
    (hA : IsHS hS A) (hB : IsHS hS B) :
    IsHS hS (A + B) ∧ hsNorm hS (A + B) ≤ hsNorm hS A + hsNorm hS B := by
  have hpt : ∀ j, ‖(A + B) (modeVec hS j)‖ ^ 2 ≤ 2 * ‖A (modeVec hS j)‖ ^ 2 + 2 * ‖B (modeVec hS j)‖ ^ 2 := fun j => by
    change ‖A (modeVec hS j) + B (modeVec hS j)‖ ^ 2 ≤ _
    have h1 : ‖A (modeVec hS j) + B (modeVec hS j)‖ ≤ ‖A (modeVec hS j)‖ + ‖B (modeVec hS j)‖ := norm_add_le _ _
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖A (modeVec hS j)‖ - ‖B (modeVec hS j)‖)]
  have hsumm : IsHS hS (A + B) :=
    ((hA.mul_left 2).add (hB.mul_left 2)).of_nonneg_of_le (fun _ => sq_nonneg _) hpt
  refine ⟨hsumm, ?_⟩
  have hprod_summ : Summable fun j => ‖A (modeVec hS j)‖ * ‖B (modeVec hS j)‖ :=
    ((hA.add hB).div_const 2).of_nonneg_of_le (fun _ => by positivity) (fun j => by
      nlinarith [sq_nonneg (‖A (modeVec hS j)‖ - ‖B (modeVec hS j)‖)])
  have hcs : (∑' j, ‖A (modeVec hS j)‖ * ‖B (modeVec hS j)‖) ≤ hsNorm hS A * hsNorm hS B := by
    -- Direct quadratic proof of Cauchy-Schwarz on l^2(ℕ)
    have hsq : (∑' j, ‖A (modeVec hS j)‖ * ‖B (modeVec hS j)‖) ^ 2 ≤ hsNormSq hS A * hsNormSq hS B := by
      by_cases hB0 : hsNormSq hS B = 0
      · have hz : ∀ j, ‖B (modeVec hS j)‖ = 0 := fun j => by
          have hle := hB.le_tsum j (fun _ _ => sq_nonneg _)
          change ‖B (modeVec hS j)‖ ^ 2 ≤ hsNormSq hS B at hle
          rw [hB0] at hle; exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
        simp [hz, hB0]
      · have hBp : 0 < hsNormSq hS B := lt_of_le_of_ne (hsNormSq_nonneg hS B) (Ne.symm hB0)
        let S_ab := ∑' j, ‖A (modeVec hS j)‖ * ‖B (modeVec hS j)‖
        let t : ℝ := S_ab / hsNormSq hS B
        have hq : 0 ≤ ∑' j, (‖A (modeVec hS j)‖ - t * ‖B (modeVec hS j)‖) ^ 2 :=
          tsum_nonneg fun _ => sq_nonneg _
        have hexp : (∑' j, (‖A (modeVec hS j)‖ - t * ‖B (modeVec hS j)‖) ^ 2) =
            hsNormSq hS A - 2 * t * S_ab + t ^ 2 * hsNormSq hS B := by
          have heq : (fun j => (‖A (modeVec hS j)‖ - t * ‖B (modeVec hS j)‖) ^ 2) =
              fun j => (‖A (modeVec hS j)‖ ^ 2 - 2 * t * (‖A (modeVec hS j)‖ * ‖B (modeVec hS j)‖)) +
                t ^ 2 * ‖B (modeVec hS j)‖ ^ 2 := by ext j; ring
          rw [heq, Summable.tsum_add (hA.sub (hprod_summ.mul_left _)) (hB.mul_left _),
            Summable.tsum_sub hA (hprod_summ.mul_left _), tsum_mul_left, tsum_mul_left]
          rfl
        rw [hexp] at hq
        have hmul := mul_nonneg hBp.le hq
        have halg : hsNormSq hS B * (hsNormSq hS A - 2 * t * S_ab + t ^ 2 * hsNormSq hS B) =
            hsNormSq hS A * hsNormSq hS B - S_ab ^ 2 := by
          dsimp only [t]; field_simp [hBp.ne']; ring
        linarith
    refine le_of_sq_le_sq ?_ (mul_nonneg (hsNorm_nonneg hS A) (hsNorm_nonneg hS B))
    rw [mul_pow, hsNorm, hsNorm, Real.sq_sqrt (hsNormSq_nonneg hS A), Real.sq_sqrt (hsNormSq_nonneg hS B)]
    exact hsq
  have hsq_tot : hsNormSq hS (A + B) ≤ (hsNorm hS A + hsNorm hS B) ^ 2 := by
    have hpt2 : ∀ j, ‖(A + B) (modeVec hS j)‖ ^ 2 ≤
        ‖A (modeVec hS j)‖ ^ 2 + 2 * (‖A (modeVec hS j)‖ * ‖B (modeVec hS j)‖) + ‖B (modeVec hS j)‖ ^ 2 := fun j => by
      have h1 : ‖A (modeVec hS j) + B (modeVec hS j)‖ ≤ ‖A (modeVec hS j)‖ + ‖B (modeVec hS j)‖ := norm_add_le _ _
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (by ring)
    have hle := hsumm.tsum_le_tsum hpt2 ((hA.add (hprod_summ.mul_left 2)).add hB)
    rw [Summable.tsum_add (hA.add (hprod_summ.mul_left 2)) hB, Summable.tsum_add hA (hprod_summ.mul_left 2),
      tsum_mul_left] at hle
    change hsNormSq hS (A + B) ≤ hsNormSq hS A + 2 * (∑' j, ‖A (modeVec hS j)‖ * ‖B (modeVec hS j)‖) + hsNormSq hS B at hle
    have hrhs : (hsNorm hS A + hsNorm hS B) ^ 2 = hsNormSq hS A + 2 * (hsNorm hS A * hsNorm hS B) + hsNormSq hS B := by
      rw [add_sq, hsNorm, hsNorm, Real.sq_sqrt (hsNormSq_nonneg hS A), Real.sq_sqrt (hsNormSq_nonneg hS B)]; ring
    linarith
  exact le_of_sq_le_sq (by rw [hsNorm, Real.sq_sqrt (hsNormSq_nonneg hS _)]; exact hsq_tot)
    (add_nonneg (hsNorm_nonneg hS A) (hsNorm_nonneg hS B))

theorem isHS_neg (hS : BasisFor Ω D σ S) {A : Space Ω →L[ℂ] Space Ω} (hA : IsHS hS A) :
    IsHS hS (-A) ∧ hsNorm hS (-A) = hsNorm hS A := by
  have heq : (fun j => ‖(-A) (modeVec hS j)‖ ^ 2) = fun j => ‖A (modeVec hS j)‖ ^ 2 := by
    ext j; simp
  exact ⟨by unfold IsHS; rwa [heq], by unfold hsNorm hsNormSq; rw [heq]⟩

theorem isHS_sub (hS : BasisFor Ω D σ S) {A B : Space Ω →L[ℂ] Space Ω}
    (hA : IsHS hS A) (hB : IsHS hS B) :
    IsHS hS (A - B) ∧ hsNorm hS (A - B) ≤ hsNorm hS A + hsNorm hS B := by
  rw [sub_eq_add_neg]
  have hneg := isHS_neg hS hB
  have hadd := isHS_add hS hA hneg.1
  rwa [hneg.2] at hadd

/-- Phase-invariance of the Hilbert-Schmidt norm for `cHeatOp hS z`:
multiplying `cHeatOp hS z` on either side by ANY bounded operator `B` has HS norm depending
ONLY on `z.re`! -/
theorem isHS_comp_cHeatOp_iff_re (hS : BasisFor Ω D 0 S) {z : ℂ} (hz : 0 ≤ z.re)
    (B : Space Ω →L[ℂ] Space Ω) :
    (IsHS hS (B.comp (cHeatOp hS z hz)) ↔ IsHS hS (B.comp (cHeatOp hS (z.re : ℂ) (by simpa using hz)))) ∧
    hsNorm hS (B.comp (cHeatOp hS z hz)) = hsNorm hS (B.comp (cHeatOp hS (z.re : ℂ) (by simpa using hz))) := by
  have hmode : ∀ (w : ℂ) (hw : 0 ≤ w.re) (j : ℕ),
      cHeatOp hS w hw (modeVec hS j) = cHeatMul S w j • modeVec hS j := fun w hw j => by
    apply (hilbertBasis hS).repr.injective
    ext i
    change coeff hS (cHeatOp hS w hw (modeVec hS j)) i = coeff hS (cHeatMul S w j • modeVec hS j) i
    rw [coeff_cHeatOp, coeff_eq_inner, coeff_eq_inner, inner_smul_right]
    have ho := (orthonormal_iff_ite.mp (modeVec_orthonormal hS)) i j
    change cHeatMul S w i * inner ℂ (modeVec hS i) (modeVec hS j) =
      cHeatMul S w j * inner ℂ (modeVec hS i) (modeVec hS j)
    rw [ho]; split_ifs with hij
    · subst hij; rfl
    · simp
  have hterm : ∀ j, ‖(B.comp (cHeatOp hS z hz)) (modeVec hS j)‖ ^ 2 =
      ‖(B.comp (cHeatOp hS (z.re : ℂ) (by simpa using hz))) (modeVec hS j)‖ ^ 2 := fun j => by
    simp only [ContinuousLinearMap.comp_apply, hmode, map_smul, norm_smul, norm_cHeatMul, Complex.ofReal_re]
  exact ⟨by unfold IsHS; simp_rw [hterm], by unfold hsNorm hsNormSq; simp_rw [hterm]⟩

theorem isHS_cHeatOp_comp_iff_re (hS : BasisFor Ω D 0 S) {z : ℂ} (hz : 0 ≤ z.re)
    (B : Space Ω →L[ℂ] Space Ω) :
    (IsHS hS ((cHeatOp hS z hz).comp B) ↔ IsHS hS ((cHeatOp hS (z.re : ℂ) (by simpa using hz)).comp B)) ∧
    hsNorm hS ((cHeatOp hS z hz).comp B) = hsNorm hS ((cHeatOp hS (z.re : ℂ) (by simpa using hz)).comp B) := by
  have hre : (conj z).re = z.re := by simp
  have hinner := isHS_comp_cHeatOp_iff_re hS (z := conj z) (by simpa using hz) B.adjoint
  have hadj1 : ((cHeatOp hS z hz).comp B).adjoint = B.adjoint.comp (cHeatOp hS (conj z) (by simpa using hz)) := by
    rw [ContinuousLinearMap.adjoint_comp, cHeatOp_adjoint]
  have hadj2 : ((cHeatOp hS (z.re : ℂ) (by simpa using hz)).comp B).adjoint =
      B.adjoint.comp (cHeatOp hS (z.re : ℂ) (by simpa using hz)) := by
    rw [ContinuousLinearMap.adjoint_comp, cHeatOp_adjoint]; simp [Complex.conj_ofReal]
  have hiff : IsHS hS ((cHeatOp hS z hz).comp B) ↔
      IsHS hS ((cHeatOp hS (z.re : ℂ) (by simpa using hz)).comp B) := by
    constructor
    · intro h
      have h1 := (isHS_adjoint hS _ h).1
      rw [hadj1] at h1
      have h2 := hinner.1.mp h1
      simp only [hre] at h2
      have h3 := (isHS_adjoint hS _ (hadj2 ▸ h2)).1
      rwa [ContinuousLinearMap.adjoint_adjoint] at h3
    · intro h
      have h1 := (isHS_adjoint hS _ h).1
      rw [hadj2] at h1
      have h2 : IsHS hS (B.adjoint.comp (cHeatOp hS (conj z) (by simpa using hz))) :=
        hinner.1.mpr (by simpa only [hre] using h1)
      have h3 := (isHS_adjoint hS _ (hadj1 ▸ h2)).1
      rwa [ContinuousLinearMap.adjoint_adjoint] at h3
  refine ⟨hiff, ?_⟩
  by_cases h : IsHS hS ((cHeatOp hS z hz).comp B)
  · have h' := hiff.mp h
    have h1 := (isHS_adjoint hS _ h).2
    have h2 := (isHS_adjoint hS _ h').2
    unfold hsNorm
    rw [← h1, ← h2, hadj1, hadj2]
    have h3 := hinner.2
    unfold hsNorm at h3
    have hsq := congrArg (· ^ 2) h3
    rw [Real.sq_sqrt (hsNormSq_nonneg hS _), Real.sq_sqrt (hsNormSq_nonneg hS _)] at hsq
    simp only [hre] at hsq
    rw [hsq]
  · have h' : ¬ IsHS hS ((cHeatOp hS (z.re : ℂ) (by simpa using hz)).comp B) := fun hc => h (hiff.mpr hc)
    unfold hsNorm hsNormSq
    rw [tsum_eq_zero_of_not_summable h, tsum_eq_zero_of_not_summable h']

/-- Trace cyclicity for two Hilbert-Schmidt operators `X, Y`:
`∑' j, ⟪X^* e_j, Y e_j⟫ = ∑' i, ⟪Y^* e_i, X e_i⟫`! -/
theorem trace_hs_comm (hS : BasisFor Ω D σ S) {X Y : Space Ω →L[ℂ] Space Ω}
    (hX : IsHS hS X) (hY : IsHS hS Y) :
    (∑' j, inner ℂ (X.adjoint (modeVec hS j)) (Y (modeVec hS j))) =
      ∑' i, inner ℂ (Y.adjoint (modeVec hS i)) (X (modeVec hS i)) := by
  let a : ℕ → ℕ → ℂ := fun j i => inner ℂ (modeVec hS j) (X (modeVec hS i)) * inner ℂ (Y.adjoint (modeVec hS i)) (modeVec hS j)
  have hrow : ∀ j, (∑' i, a j i) = inner ℂ (X.adjoint (modeVec hS j)) (Y (modeVec hS j)) := fun j => by
    have h1 := (hilbertBasis hS).hasSum_inner_mul_inner (X.adjoint (modeVec hS j)) (Y (modeVec hS j))
    rw [← h1.tsum_eq]
    refine tsum_congr fun i => ?_
    rw [hilbertBasis_apply]
    change inner ℂ (modeVec hS j) (X (modeVec hS i)) * inner ℂ (Y.adjoint (modeVec hS i)) (modeVec hS j) =
      inner ℂ (X.adjoint (modeVec hS j)) (modeVec hS i) * inner ℂ (modeVec hS i) (Y (modeVec hS j))
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
  have hcol : ∀ i, (∑' j, a j i) = inner ℂ (Y.adjoint (modeVec hS i)) (X (modeVec hS i)) := fun i => by
    have h1 := (hilbertBasis hS).hasSum_inner_mul_inner (Y.adjoint (modeVec hS i)) (X (modeVec hS i))
    rw [← h1.tsum_eq]
    refine tsum_congr fun j => ?_
    rw [hilbertBasis_apply]
    dsimp only [a]; exact mul_comm _ _
  have hsumm : Summable (Function.uncurry a) := by
    have hsq1 : Summable (Function.uncurry fun j i : ℕ => ‖inner ℂ (modeVec hS j) (X (modeVec hS i))‖ ^ 2) := by
      refine (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr ⟨fun j => ?_, ?_⟩
      · have h1 := summable_coeff_sq hS (X.adjoint (modeVec hS j))
        refine h1.congr fun i => ?_
        rw [coeff_eq_inner, ContinuousLinearMap.adjoint_inner_right, norm_inner_symm]
      · have h_eq : (fun j => ∑' i, ‖inner ℂ (modeVec hS j) (X (modeVec hS i))‖ ^ 2) =
            fun j => ‖X.adjoint (modeVec hS j)‖ ^ 2 := by
          ext j
          rw [← tsum_coeff_sq hS]
          refine tsum_congr fun i => ?_
          rw [coeff_eq_inner, ContinuousLinearMap.adjoint_inner_right, norm_inner_symm]
        rw [h_eq]; exact (isHS_adjoint hS X hX).1
    have hsq2 : Summable (Function.uncurry fun j i : ℕ => ‖inner ℂ (Y.adjoint (modeVec hS i)) (modeVec hS j)‖ ^ 2) := by
      refine (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr ⟨fun j => ?_, ?_⟩
      · have h1 := summable_coeff_sq hS (Y (modeVec hS j))
        refine h1.congr fun i => ?_
        rw [coeff_eq_inner, ContinuousLinearMap.adjoint_inner_left, norm_inner_symm]
      · have h_eq : (fun j => ∑' i, ‖inner ℂ (Y.adjoint (modeVec hS i)) (modeVec hS j)‖ ^ 2) =
            fun j => ‖Y (modeVec hS j)‖ ^ 2 := by
          ext j
          rw [← tsum_coeff_sq hS]
          refine tsum_congr fun i => ?_
          rw [coeff_eq_inner, ContinuousLinearMap.adjoint_inner_left, norm_inner_symm]
        rw [h_eq]; exact hY
    refine Summable.of_norm (((hsq1.add hsq2).div_const 2).of_nonneg_of_le (fun _ => norm_nonneg _) fun p => ?_)
    change ‖a p.1 p.2‖ ≤ (‖inner ℂ (modeVec hS p.1) (X (modeVec hS p.2))‖ ^ 2 +
      ‖inner ℂ (Y.adjoint (modeVec hS p.2)) (modeVec hS p.1)‖ ^ 2) / 2
    dsimp only [a]; rw [norm_mul]
    nlinarith [sq_nonneg (‖inner ℂ (modeVec hS p.1) (X (modeVec hS p.2))‖ -
      ‖inner ℂ (Y.adjoint (modeVec hS p.2)) (modeVec hS p.1)‖)]
  simp_rw [← hrow, ← hcol]
  exact (Summable.tsum_comm hsumm).symm

/-- **Right-weight trace transfer** (the engine of our `O(L²)` trace error!):
if `A, B` are HS and `W` is bounded self-adjoint (`W.adjoint = W`), then:
1. `‖∑' j, ⟪(A.comp W) e_j, B e_j⟫‖ ≤ hsNorm hS A * hsNorm hS (B.comp W)`;
2. `‖∑' j, ⟪A e_j, (B.comp W) e_j⟫‖ ≤ hsNorm hS (A.comp W) * hsNorm hS B`. -/
theorem trace_inner_right_weight_left (hS : BasisFor Ω D σ S) {A B W : Space Ω →L[ℂ] Space Ω}
    (hA : IsHS hS A) (hB : IsHS hS B) (hW : W.adjoint = W) :
    ‖∑' j, inner ℂ ((A.comp W) (modeVec hS j)) (B (modeVec hS j))‖ ≤
      hsNorm hS A * hsNorm hS (B.comp W) := by
  have hAW : IsHS hS (A.comp W) := (isHS_comp_right hS A W hA).1
  have hAW_adj := isHS_adjoint hS (A.comp W) hAW
  have hcomm := trace_hs_comm hS (X := (A.comp W).adjoint) (Y := B) hAW_adj.1 hB
  rw [ContinuousLinearMap.adjoint_adjoint] at hcomm
  rw [hcomm]
  have hrew : (fun i => inner ℂ (B.adjoint (modeVec hS i)) ((A.comp W).adjoint (modeVec hS i))) =
      fun i => inner ℂ (modeVec hS i) (((B.comp W).comp A.adjoint) (modeVec hS i)) := by
    ext i
    rw [ContinuousLinearMap.adjoint_comp, hW, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_left]
  rw [hrew]
  have hBW := (isHS_comp_right hS B W hB).1
  have hA_adj := isHS_adjoint hS A hA
  have hbd := (trace_comp_hs_bound hS (B.comp W) A.adjoint hBW hA_adj.1).2
  have hAeq : hsNorm hS A.adjoint = hsNorm hS A := by unfold hsNorm; rw [hA_adj.2]
  rw [hAeq, mul_comm] at hbd
  exact hbd

theorem trace_inner_right_weight_right (hS : BasisFor Ω D σ S) {A B W : Space Ω →L[ℂ] Space Ω}
    (hA : IsHS hS A) (hB : IsHS hS B) (hW : W.adjoint = W) :
    ‖∑' j, inner ℂ (A (modeVec hS j)) ((B.comp W) (modeVec hS j))‖ ≤
      hsNorm hS (A.comp W) * hsNorm hS B := by
  have hconj : ‖∑' j, inner ℂ (A (modeVec hS j)) ((B.comp W) (modeVec hS j))‖ =
      ‖∑' j, inner ℂ ((B.comp W) (modeVec hS j)) (A (modeVec hS j))‖ := by
    have h1 : conj (∑' j, inner ℂ (A (modeVec hS j)) ((B.comp W) (modeVec hS j))) =
        ∑' j, inner ℂ ((B.comp W) (modeVec hS j)) (A (modeVec hS j)) := by
      rw [Complex.conj_tsum]
      exact tsum_congr fun j => inner_conj_symm _ _
    rw [← h1, Complex.norm_conj]
  rw [hconj, mul_comm]
  exact trace_inner_right_weight_left hS hB hA hW

/-! ## Section 2: Gaussian integral estimates & weighted `heatParamBase` HS bounds -/

/-- Upper bound on the domain integral of a shifted Gaussian. -/
theorem integral_exp_neg_dist_sq_dx_le {Ω : Set (V (n + 1))} (_hΩ : Domain Ω)
    {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (x₀ : V (n + 1)) :
    (∫ y, Real.exp (-c * ‖y - x₀‖ ^ 2 / t ^ 2) ∂dx Ω) ≤
      (Real.pi / c) ^ (((n + 1 : ℕ) : ℝ) / 2) * t ^ (n + 1) := by
  have hint_full : Integrable (fun y : V (n + 1) => Real.exp (-c * ‖y - x₀‖ ^ 2 / t ^ 2)) volume := by
    have h0 := integrable_exp_neg_norm_sq_div (n + 1) hc ht
    exact h0.comp_sub_right x₀
  calc (∫ y, Real.exp (-c * ‖y - x₀‖ ^ 2 / t ^ 2) ∂dx Ω)
      ≤ ∫ y : V (n + 1), Real.exp (-c * ‖y - x₀‖ ^ 2 / t ^ 2) :=
        setIntegral_le_integral hint_full (Eventually.of_forall fun _ => (Real.exp_pos _).le)
    _ = ∫ z : V (n + 1), Real.exp (-c * ‖z‖ ^ 2 / t ^ 2) :=
        integral_sub_right_eq_self (fun z : V (n + 1) => Real.exp (-c * ‖z‖ ^ 2 / t ^ 2)) x₀
    _ = (Real.pi / c) ^ (((n + 1 : ℕ) : ℝ) / 2) * t ^ (n + 1) :=
        integral_exp_neg_norm_sq_div (n + 1) hc ht

/-- Integral of `(collarWeight Ω L x)²` over `Ω` is `O(L)`! -/
theorem exists_collarWeight_sq_integral_bound {Ω : Set (V (n + 1))} (hΩ : Domain Ω) :
    ∃ C_w : ℝ, 0 < C_w ∧ ∀ L : ℝ, 0 < L →
      (∫ x, (collarWeight Ω L x) ^ 2 ∂dx Ω) ≤ C_w * L := by
  obtain ⟨C_cg, hC_cg, hbd⟩ := collar_gauss_integral_bound hΩ 0
  let s8192 : ℝ := Real.sqrt 8192
  have hs_pos : 0 < s8192 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨C_cg * s8192, by positivity, fun L hL => ?_⟩
  have h1 := hbd (s8192 * L) (mul_pos hs_pos hL)
  have heq : (fun x => (collarWeight Ω L x) ^ 2) =
      fun x => (sd Ω x) ^ 0 * Real.exp (-((sd Ω x) ^ 2) / (s8192 * L) ^ 2) := by
    ext x; unfold collarWeight
    rw [pow_zero, one_mul, ← Real.exp_natCast_mul, mul_pow, Real.sq_sqrt (by norm_num)]
    congr 1; push_cast; ring
  rw [heq]; simpa [pow_one, mul_assoc] using h1

/-- Universal pointwise Gaussian envelope for `heatParamBase G α' s x y` on `Ω × Ω`,
using the 1-line triangle inequality `‖y - x‖ ≤ 5 * ‖y - reflectPt Ω x‖` from `reflectPt_dist_ge_half_sd`! -/
theorem norm_heatParamBase_le_gauss {Ω D : Set (V (n + 1))} (hΩ : Domain Ω) (G : HeatGeom Ω D)
    {α' : ℂ} (hα : 0 < α'.re) {s : ℝ} (hs : 0 < s) {x y : V (n + 1)} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    ‖heatParamBase G α' s x y‖ ≤
      2 * (4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
        Real.exp (-(‖y - x‖ ^ 2) / (100 * s * gaussLen α' ^ 2)) := by
  have hL_pos : 0 < gaussLen α' := gaussLen_pos hα
  have hsd_pos : 0 < sd Ω x := (sd_positive hΩ.2.2.1 (Collar.exterior_nonempty hΩ)).mpr hx
  unfold heatParamBase
  refine (norm_add_le _ _).trans ?_
  have ht1 : ‖((locBump G (y - x) : ℝ) : ℂ) * cGauss (n + 1) ((s : ℂ) * α') (y - x)‖ ≤
      (4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
        Real.exp (-(‖y - x‖ ^ 2) / (100 * s * gaussLen α' ^ 2)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (locBump G).nonneg, norm_cGauss_scaled (n + 1) hα hs]
    have hexp : Real.exp (-(‖y - x‖ ^ 2) / (4 * s * gaussLen α' ^ 2)) ≤
        Real.exp (-(‖y - x‖ ^ 2) / (100 * s * gaussLen α' ^ 2)) := by
      refine Real.exp_le_exp.mpr ?_
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith [sq_nonneg (gaussLen α')])
    calc locBump G (y - x) * ((4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
            Real.exp (-(‖y - x‖ ^ 2) / (4 * s * gaussLen α' ^ 2)))
        ≤ 1 * ((4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
            Real.exp (-(‖y - x‖ ^ 2) / (100 * s * gaussLen α' ^ 2))) :=
          mul_le_mul (locBump G).le_one (mul_le_mul_of_nonneg_left hexp (by positivity)) (by positivity) zero_le_one
      _ = _ := one_mul _
  have ht2 : ‖((colBump G (sd Ω x) * locBump G (y - x) * partSign D (retract Ω x) : ℝ) : ℂ) *
        cGauss (n + 1) ((s : ℂ) * α') (y - reflectPt Ω x)‖ ≤
      (4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
        Real.exp (-(‖y - x‖ ^ 2) / (100 * s * gaussLen α' ^ 2)) := by
    by_cases hsup : sd Ω x ≤ G.r₁ / 2 ∧ ‖y - x‖ ≤ G.r₁ / 2
    · have hsd_rc : |sd Ω x| ≤ G.r_c := by rw [abs_of_pos hsd_pos]; linarith [hsup.1, G.hr₁_rc]
      have hdist := reflectPt_dist_ge_half_sd hΩ G hx hsup.1 (subset_closure hy) hsup.2
      have h5 : ‖y - x‖ ≤ 5 * ‖y - reflectPt Ω x‖ := by
        have hsub : y - x = (y - reflectPt Ω x) + (2 * sd Ω x) • normal Ω x := by unfold reflectPt; module
        rw [hsub]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, (G.hcol x hsd_rc).2.1, mul_one, Real.norm_of_nonneg (by positivity)]
        linarith
      have hsq5 : ‖y - x‖ ^ 2 ≤ 25 * ‖y - reflectPt Ω x‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) h5 2; linarith
      have hexp : Real.exp (-(‖y - reflectPt Ω x‖ ^ 2) / (4 * s * gaussLen α' ^ 2)) ≤
          Real.exp (-(‖y - x‖ ^ 2) / (100 * s * gaussLen α' ^ 2)) := by
        refine Real.exp_le_exp.mpr ?_
        rw [neg_div, neg_div, neg_le_neg_iff,
          show ‖y - x‖ ^ 2 / (100 * s * gaussLen α' ^ 2) = (‖y - x‖ ^ 2 / 25) / (4 * s * gaussLen α' ^ 2) by ring]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      have hc_le1 : |colBump G (sd Ω x) * locBump G (y - x) * partSign D (retract Ω x)| ≤ 1 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (colBump G).nonneg, abs_of_nonneg (locBump G).nonneg]
        have hps : |partSign D (retract Ω x)| ≤ 1 := by unfold partSign; split_ifs <;> norm_num
        have h1 : colBump G (sd Ω x) * locBump G (y - x) ≤ 1 :=
          (mul_le_mul (colBump G).le_one (locBump G).le_one (locBump G).nonneg zero_le_one).trans_eq (mul_one 1)
        exact (mul_le_mul h1 hps (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cGauss_scaled (n + 1) hα hs]
      calc _ ≤ 1 * ((4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
            Real.exp (-(‖y - x‖ ^ 2) / (100 * s * gaussLen α' ^ 2))) :=
            mul_le_mul hc_le1 (mul_le_mul_of_nonneg_left hexp (by positivity)) (by positivity) zero_le_one
        _ = _ := one_mul _
    · have hzero : colBump G (sd Ω x) * locBump G (y - x) = 0 := by
        rw [not_and_or] at hsup
        rcases hsup with h1 | h2
        · have hb : colBump G (sd Ω x) = 0 :=
            (colBump G).zero_of_le_dist (by rw [Real.dist_eq, sub_zero, abs_of_pos hsd_pos]; exact (not_le.mp h1).le)
          simp [hb]
        · have hb : locBump G (y - x) = 0 :=
            (locBump G).zero_of_le_dist (by rw [dist_zero_right]; exact (not_le.mp h2).le)
          simp [hb]
      rw [hzero, zero_mul, Complex.ofReal_zero, zero_mul, norm_zero]
      positivity
  linarith

/-- Helper: universal Gaussian L² integral scaling for `((4 π s ‖α'‖)^{-d/2} * exp(-‖y - x‖^2 / (C_e * s * L^2)))^2`. -/
theorem integral_gauss_sq_scaling {Ω : Set (V (n + 1))} (hΩ : Domain Ω)
    {C_e : ℝ} (hCe : 0 < C_e) {α' : ℂ} (hα : 0 < α'.re) {s : ℝ} (hs : 0 < s) (x₀ : V (n + 1)) :
    (∫ y, ((4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
        Real.exp (-(‖y - x₀‖ ^ 2) / (C_e * s * gaussLen α' ^ 2))) ^ 2 ∂dx Ω) ≤
      (C_e / 8) ^ (((n + 1 : ℕ) : ℝ) / 2) * (4 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
        (‖α'‖ / α'.re) ^ (((n + 1 : ℕ) : ℝ) / 2) * (s * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) := by
  have hα0 : α' ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hα; linarith
  have hαn : 0 < ‖α'‖ := norm_pos_iff.mpr hα0
  have hL_pos : 0 < gaussLen α' := gaussLen_pos hα
  let t : ℝ := Real.sqrt s * gaussLen α'
  have ht_pos : 0 < t := mul_pos (Real.sqrt_pos.mpr hs) hL_pos
  have ht_sq : t ^ 2 = s * gaussLen α' ^ 2 := by dsimp only [t]; rw [mul_pow, Real.sq_sqrt hs.le]
  have hrew : (fun y => ((4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
        Real.exp (-(‖y - x₀‖ ^ 2) / (C_e * s * gaussLen α' ^ 2))) ^ 2) =
      fun y => ((4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2)) ^ 2 *
        Real.exp (-(2 / C_e) * ‖y - x₀‖ ^ 2 / t ^ 2) := by
    ext y; rw [mul_pow, ← Real.exp_natCast_mul, ht_sq]; congr 2; push_cast; ring
  rw [hrew, integral_const_mul]
  have hint := integral_exp_neg_dist_sq_dx_le hΩ (c := 2 / C_e) (t := t) (by positivity) ht_pos x₀
  refine (mul_le_mul_of_nonneg_left hint (sq_nonneg _)).trans_eq ?_
  have hpow2 : ((4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2)) ^ 2 =
      (4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
  have htd : t ^ (n + 1) = (s * ‖α'‖) ^ (((n + 1 : ℕ) : ℝ) / 2) * (‖α'‖ / α'.re) ^ (((n + 1 : ℕ) : ℝ) / 2) := by
    conv_lhs =>
      rw [← Real.rpow_natCast t (n + 1),
        show ((n + 1 : ℕ) : ℝ) = (2 : ℝ) * (((n + 1 : ℕ) : ℝ) / 2) by ring,
        Real.rpow_mul ht_pos.le, Real.rpow_two, ht_sq, gaussLen_sq_eq hα,
        show s * (‖α'‖ * (‖α'‖ / α'.re)) = (s * ‖α'‖) * (‖α'‖ / α'.re) by ring,
        Real.mul_rpow (by positivity) (by positivity)]
  rw [hpow2, htd,
    Real.mul_rpow (x := 4 * Real.pi) (y := s * ‖α'‖) (by positivity) (by positivity),
    show Real.pi / (2 / C_e) = (C_e / 8) * (4 * Real.pi) by field_simp [hCe.ne']; ring,
    Real.mul_rpow (x := C_e / 8) (y := 4 * Real.pi) (by positivity) (by positivity)]
  have h4pi : (4 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) * (4 * Real.pi) ^ (((n + 1 : ℕ) : ℝ) / 2) =
      (4 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ) / 2) := by
    rw [← Real.rpow_add (by positivity)]; congr 1; ring
  have hsα : (s * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ)) * (s * ‖α'‖) ^ (((n + 1 : ℕ) : ℝ) / 2) =
      (s * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) := by
    rw [← Real.rpow_add (by positivity)]; congr 1; ring
  calc (4 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) * (s * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ)) *
        ((C_e / 8) ^ (((n + 1 : ℕ) : ℝ) / 2) * (4 * Real.pi) ^ (((n + 1 : ℕ) : ℝ) / 2) *
          ((s * ‖α'‖) ^ (((n + 1 : ℕ) : ℝ) / 2) * (‖α'‖ / α'.re) ^ (((n + 1 : ℕ) : ℝ) / 2)))
      = (C_e / 8) ^ (((n + 1 : ℕ) : ℝ) / 2) *
          ((4 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) * (4 * Real.pi) ^ (((n + 1 : ℕ) : ℝ) / 2)) *
          (‖α'‖ / α'.re) ^ (((n + 1 : ℕ) : ℝ) / 2) *
          ((s * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ)) * (s * ‖α'‖) ^ (((n + 1 : ℕ) : ℝ) / 2)) := by ring
    _ = (C_e / 8) ^ (((n + 1 : ℕ) : ℝ) / 2) * (4 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
          (‖α'‖ / α'.re) ^ (((n + 1 : ℕ) : ℝ) / 2) * (s * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) := by
      rw [h4pi, hsα]

/-- Helper: `L¹` integral scaling for `(4 π s ‖α'‖)^{-d/2} * exp(-‖y - x₀‖^2 / (C_e * s * L^2))`. -/
theorem integral_gauss_L1_scaling {Ω : Set (V (n + 1))} (hΩ : Domain Ω)
    {C_e : ℝ} (hCe : 0 < C_e) {α' : ℂ} (hα : 0 < α'.re) {s : ℝ} (hs : 0 < s) (x₀ : V (n + 1)) :
    (∫ y, (4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
        Real.exp (-(‖y - x₀‖ ^ 2) / (C_e * s * gaussLen α' ^ 2)) ∂dx Ω) ≤
      (C_e / 4) ^ (((n + 1 : ℕ) : ℝ) / 2) * (‖α'‖ / α'.re) ^ (((n + 1 : ℕ) : ℝ) / 2) := by
  have hα0 : α' ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hα; linarith
  have hαn : 0 < ‖α'‖ := norm_pos_iff.mpr hα0
  have hL_pos : 0 < gaussLen α' := gaussLen_pos hα
  let t : ℝ := Real.sqrt s * gaussLen α'
  have ht_pos : 0 < t := mul_pos (Real.sqrt_pos.mpr hs) hL_pos
  have ht_sq : t ^ 2 = s * gaussLen α' ^ 2 := by dsimp only [t]; rw [mul_pow, Real.sq_sqrt hs.le]
  have hrew : (fun y => (4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
        Real.exp (-(‖y - x₀‖ ^ 2) / (C_e * s * gaussLen α' ^ 2))) =
      fun y => (4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
        Real.exp (-(1 / C_e) * ‖y - x₀‖ ^ 2 / t ^ 2) := by
    ext y; rw [ht_sq]; congr 2; ring
  rw [hrew, integral_const_mul]
  have hint := integral_exp_neg_dist_sq_dx_le hΩ (c := 1 / C_e) (t := t) (by positivity) ht_pos x₀
  refine (mul_le_mul_of_nonneg_left hint (by positivity)).trans_eq ?_
  have htd : t ^ (n + 1) = (s * ‖α'‖) ^ (((n + 1 : ℕ) : ℝ) / 2) * (‖α'‖ / α'.re) ^ (((n + 1 : ℕ) : ℝ) / 2) := by
    conv_lhs =>
      rw [← Real.rpow_natCast t (n + 1),
        show ((n + 1 : ℕ) : ℝ) = (2 : ℝ) * (((n + 1 : ℕ) : ℝ) / 2) by ring,
        Real.rpow_mul ht_pos.le, Real.rpow_two, ht_sq, gaussLen_sq_eq hα,
        show s * (‖α'‖ * (‖α'‖ / α'.re)) = (s * ‖α'‖) * (‖α'‖ / α'.re) by ring,
        Real.mul_rpow (by positivity) (by positivity)]
  rw [htd,
    Real.mul_rpow (x := 4 * Real.pi) (y := s * ‖α'‖) (by positivity) (by positivity),
    show Real.pi / (1 / C_e) = (C_e / 4) * (4 * Real.pi) by field_simp [hCe.ne'],
    Real.mul_rpow (x := C_e / 4) (y := 4 * Real.pi) (by positivity) (by positivity)]
  have h4pi : (4 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ) / 2) * (4 * Real.pi) ^ (((n + 1 : ℕ) : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by positivity), show -((n + 1 : ℕ) : ℝ) / 2 + ((n + 1 : ℕ) : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  have hsα : (s * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) * (s * ‖α'‖) ^ (((n + 1 : ℕ) : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by positivity), show -((n + 1 : ℕ) : ℝ) / 2 + ((n + 1 : ℕ) : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  calc (4 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ) / 2) * (s * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
        ((C_e / 4) ^ (((n + 1 : ℕ) : ℝ) / 2) * (4 * Real.pi) ^ (((n + 1 : ℕ) : ℝ) / 2) *
          ((s * ‖α'‖) ^ (((n + 1 : ℕ) : ℝ) / 2) * (‖α'‖ / α'.re) ^ (((n + 1 : ℕ) : ℝ) / 2)))
      = (C_e / 4) ^ (((n + 1 : ℕ) : ℝ) / 2) *
          ((4 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ) / 2) * (4 * Real.pi) ^ (((n + 1 : ℕ) : ℝ) / 2)) *
          ((s * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) * (s * ‖α'‖) ^ (((n + 1 : ℕ) : ℝ) / 2)) *
          (‖α'‖ / α'.re) ^ (((n + 1 : ℕ) : ℝ) / 2) := by ring
    _ = (C_e / 4) ^ (((n + 1 : ℕ) : ℝ) / 2) * (‖α'‖ / α'.re) ^ (((n + 1 : ℕ) : ℝ) / 2) := by
      rw [h4pi, hsα, mul_one, mul_one]

/-- Weighted HS norm bounds for `heatParamBase` multiplied on EITHER the left (`y`) or right (`x`)
by ANY bounded measurable weight `m` with `∫_Ω ‖m‖² ≤ M_m`! -/
theorem hsNorm_heatParamBase_weighted_le {Ω D : Set (V (n + 1))} {S : Spectrum (n + 1)}
    (hΩ : Domain Ω) (hD : Partition Ω D) (hS : BasisFor Ω D 0 S) (G : HeatGeom Ω D)
    {α' : ℂ} (hα : 0 < α'.re) {s : ℝ} (hs : 0 < s)
    {B_b : ℝ} (hBb : 0 ≤ B_b) (hbd : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖heatParamBase G α' s x y‖ ≤ B_b)
    {m : Func (n + 1)} (hm : Measurable m) {M : ℝ} (hM : 0 ≤ M) (hmbd : ∀ x ∈ Ω, ‖m x‖ ≤ M)
    {M_sq : ℝ} (_hMsq : 0 ≤ M_sq) (hm_int : (∫ z, ‖m z‖ ^ 2 ∂dx Ω) ≤ M_sq) :
    let E_b := integralOp hΩ (continuous_heatParamBase_uncurry hΩ hD G α' s).measurable hBb hbd
    let W_m := mulMeasOp hΩ hm hM hmbd
    let C_b : ℝ := 2 * (100 / 8 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 4) * (4 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ) / 4)
    IsHS hS (W_m.comp E_b) ∧
    hsNorm hS (W_m.comp E_b) ≤ C_b * (‖α'‖ / α'.re) ^ (((n + 1 : ℕ) : ℝ) / 4) * Real.sqrt M_sq *
      (s * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 4) ∧
    IsHS hS (E_b.comp W_m) ∧
    hsNorm hS (E_b.comp W_m) ≤ C_b * (‖α'‖ / α'.re) ^ (((n + 1 : ℕ) : ℝ) / 4) * Real.sqrt M_sq *
      (s * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 4) := by
  intro E_b W_m C_b
  have := finite_dx hΩ.2.2.2.1
  have hα0 : α' ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hα; linarith
  have hαn : 0 < ‖α'‖ := norm_pos_iff.mpr hα0
  have hK_meas := (continuous_heatParamBase_uncurry hΩ hD G α' s).measurable
  have hhs_b := (integralOp_isHS hΩ hS hK_meas hBb hbd).1
  have h1_hs : IsHS hS (W_m.comp E_b) := (isHS_comp_left hS W_m E_b hhs_b).1
  have h2_hs : IsHS hS (E_b.comp W_m) := (isHS_comp_right hS E_b W_m hhs_b).1
  let G_int : ℝ := 4 * (100 / 8 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) * (4 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
    (‖α'‖ / α'.re) ^ (((n + 1 : ℕ) : ℝ) / 2) * (s * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2)
  have hGint_nn : 0 ≤ G_int := by dsimp only [G_int]; positivity
  have hsqrt_eq : Real.sqrt (G_int * M_sq) =
      C_b * (‖α'‖ / α'.re) ^ (((n + 1 : ℕ) : ℝ) / 4) * Real.sqrt M_sq * (s * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 4) := by
    dsimp only [G_int, C_b]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    have h4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have hrp : ∀ {a b : ℝ}, 0 ≤ a → Real.sqrt (a ^ b) = a ^ (b / 2) := fun {a b} ha => by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ha]; congr 1; ring
    rw [h4, hrp (by positivity), hrp (by positivity), hrp (by positivity), hrp (by positivity)]
    have hd1 : (((n + 1 : ℕ) : ℝ) / 2) / 2 = ((n + 1 : ℕ) : ℝ) / 4 := by ring
    have hd2 : (-((n + 1 : ℕ) : ℝ) / 2) / 2 = -((n + 1 : ℕ) : ℝ) / 4 := by ring
    rw [hd1, hd2]; ring
  have hslice_x : ∀ y ∈ Ω, (∫ x, ‖heatParamBase G α' s x y‖ ^ 2 ∂dx Ω) ≤ G_int := fun y hy => by
    have hpt : ∀ x ∈ Ω, ‖heatParamBase G α' s x y‖ ^ 2 ≤
        4 * ((4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
          Real.exp (-(‖x - y‖ ^ 2) / (100 * s * gaussLen α' ^ 2))) ^ 2 := fun x hx => by
      have h1 := norm_heatParamBase_le_gauss hΩ G hα hs hx hy
      rw [norm_sub_rev] at h1
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (by ring)
    have hint1 : Integrable (fun x => ‖heatParamBase G α' s x y‖ ^ 2) (dx Ω) :=
      (integrable_const (B_b ^ 2)).mono'
        ((hK_meas.comp (measurable_id.prodMk measurable_const)).norm.pow_const 2).aestronglyMeasurable
        ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun x hx => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hbd x hx y hy) 2)
    have hint2 : Integrable (fun x => 4 * ((4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
          Real.exp (-(‖x - y‖ ^ 2) / (100 * s * gaussLen α' ^ 2))) ^ 2) (dx Ω) := by
      refine (integrable_const (4 * ((4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2)) ^ 2)).mono'
        (by fun_prop) (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (by positivity), mul_pow]
      have hexp : Real.exp (-(‖x - y‖ ^ 2) / (100 * s * gaussLen α' ^ 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      calc 4 * (((4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2)) ^ 2 *
            Real.exp (-(‖x - y‖ ^ 2) / (100 * s * gaussLen α' ^ 2)) ^ 2)
          ≤ 4 * (((4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2)) ^ 2 * 1 ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hexp 2) (sq_nonneg _)) zero_le_four
        _ = _ := by ring
    calc (∫ x, ‖heatParamBase G α' s x y‖ ^ 2 ∂dx Ω)
        ≤ ∫ x, 4 * ((4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
            Real.exp (-(‖x - y‖ ^ 2) / (100 * s * gaussLen α' ^ 2))) ^ 2 ∂dx Ω :=
          integral_mono_ae hint1 hint2 ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono hpt)
      _ = 4 * ∫ x, ((4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
            Real.exp (-(‖x - y‖ ^ 2) / (100 * s * gaussLen α' ^ 2))) ^ 2 ∂dx Ω := integral_const_mul _ _
      _ ≤ G_int := by
          dsimp only [G_int]
          have hsc := integral_gauss_sq_scaling hΩ (C_e := 100) (by norm_num) hα hs y
          linarith [mul_le_mul_of_nonneg_left hsc zero_le_four]
  have hslice_y : ∀ x ∈ Ω, (∫ y, ‖heatParamBase G α' s x y‖ ^ 2 ∂dx Ω) ≤ G_int := fun x hx => by
    have hpt : ∀ y ∈ Ω, ‖heatParamBase G α' s x y‖ ^ 2 ≤
        4 * ((4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
          Real.exp (-(‖y - x‖ ^ 2) / (100 * s * gaussLen α' ^ 2))) ^ 2 := fun y hy =>
      (pow_le_pow_left₀ (norm_nonneg _) (norm_heatParamBase_le_gauss hΩ G hα hs hx hy) 2).trans_eq (by ring)
    have hint1 : Integrable (fun y => ‖heatParamBase G α' s x y‖ ^ 2) (dx Ω) :=
      (integrable_const (B_b ^ 2)).mono'
        ((hK_meas.comp (measurable_const.prodMk measurable_id)).norm.pow_const 2).aestronglyMeasurable
        ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun y hy => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hbd x hx y hy) 2)
    have hint2 : Integrable (fun y => 4 * ((4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
          Real.exp (-(‖y - x‖ ^ 2) / (100 * s * gaussLen α' ^ 2))) ^ 2) (dx Ω) := by
      refine (integrable_const (4 * ((4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2)) ^ 2)).mono'
        (by fun_prop) (Eventually.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (by positivity), mul_pow]
      have hexp : Real.exp (-(‖y - x‖ ^ 2) / (100 * s * gaussLen α' ^ 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      calc 4 * (((4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2)) ^ 2 *
            Real.exp (-(‖y - x‖ ^ 2) / (100 * s * gaussLen α' ^ 2)) ^ 2)
          ≤ 4 * (((4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2)) ^ 2 * 1 ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hexp 2) (sq_nonneg _)) zero_le_four
        _ = _ := by ring
    calc (∫ y, ‖heatParamBase G α' s x y‖ ^ 2 ∂dx Ω)
        ≤ ∫ y, 4 * ((4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
            Real.exp (-(‖y - x‖ ^ 2) / (100 * s * gaussLen α' ^ 2))) ^ 2 ∂dx Ω :=
          integral_mono_ae hint1 hint2 ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono hpt)
      _ = 4 * ∫ y, ((4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
            Real.exp (-(‖y - x‖ ^ 2) / (100 * s * gaussLen α' ^ 2))) ^ 2 ∂dx Ω := integral_const_mul _ _
      _ ≤ G_int := by
          dsimp only [G_int]
          have hsc := integral_gauss_sq_scaling hΩ (C_e := 100) (by norm_num) hα hs x
          linarith [mul_le_mul_of_nonneg_left hsc zero_le_four]
  have hm_int_sq : Integrable (fun z => ‖m z‖ ^ 2) (dx Ω) :=
    (integrable_const (M ^ 2)).mono' (hm.norm.pow_const 2).aestronglyMeasurable
      ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun z hz => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hmbd z hz) 2)
  refine ⟨h1_hs, ?_, h2_hs, ?_⟩
  · -- W_m ∘ E_b
    have hmK_meas : Measurable (Function.uncurry fun x y => m y * heatParamBase G α' s x y) :=
      (hm.comp measurable_snd).mul hK_meas
    have hmK_bd : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖m y * heatParamBase G α' s x y‖ ≤ M * B_b := fun x hx y hy => by
      rw [norm_mul]; exact mul_le_mul (hmbd y hy) (hbd x hx y hy) (norm_nonneg _) hM
    rw [mulMeasOp_comp_integralOp hΩ hK_meas hBb hbd hm hM hmbd hmK_meas (mul_nonneg hM hBb) hmK_bd]
    rw [← hsqrt_eq]; unfold hsNorm
    refine Real.sqrt_le_sqrt ?_
    rw [(integralOp_isHS hΩ hS hmK_meas (mul_nonneg hM hBb) hmK_bd).2]
    have hprod_int : Integrable (fun p : V (n + 1) × V (n + 1) => ‖m p.1 * heatParamBase G α' s p.2 p.1‖ ^ 2)
        ((dx Ω).prod (dx Ω)) := by
      refine (integrable_const ((M * B_b) ^ 2)).mono'
        (((hmK_meas.comp measurable_swap).norm).pow_const 2).aestronglyMeasurable ?_
      have hpa : ∀ᵐ p : V (n + 1) × V (n + 1) ∂(dx Ω).prod (dx Ω), p.1 ∈ Ω ∧ p.2 ∈ Ω := by
        have h1 : (dx Ω).prod (dx Ω) = ((volume : Measure (V (n + 1))).prod volume).restrict (Ω ×ˢ Ω) := by
          unfold dx; rw [Measure.prod_restrict]
        rw [h1]; exact ae_restrict_mem (hΩ.2.2.1.measurableSet.prod hΩ.2.2.1.measurableSet)
      filter_upwards [hpa] with p hp
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hmK_bd p.2 hp.2 p.1 hp.1) 2
    calc (∫ y, ∫ x, ‖m y * heatParamBase G α' s x y‖ ^ 2 ∂dx Ω ∂dx Ω)
        = ∫ y, ‖m y‖ ^ 2 * (∫ x, ‖heatParamBase G α' s x y‖ ^ 2 ∂dx Ω) ∂dx Ω := by
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          dsimp only; rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [norm_mul, mul_pow])
      _ ≤ ∫ y, ‖m y‖ ^ 2 * G_int ∂dx Ω := by
          refine integral_mono_ae
            (hprod_int.integral_prod_left.congr (Eventually.of_forall fun y => by
              change (∫ x, ‖m y * heatParamBase G α' s x y‖ ^ 2 ∂dx Ω) = ‖m y‖ ^ 2 * ∫ x, ‖heatParamBase G α' s x y‖ ^ 2 ∂dx Ω
              rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [norm_mul, mul_pow])))
            (hm_int_sq.mul_const G_int) ?_
          filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with y hy
          exact mul_le_mul_of_nonneg_left (hslice_x y hy) (sq_nonneg _)
      _ = (∫ y, ‖m y‖ ^ 2 ∂dx Ω) * G_int := integral_mul_const _ _
      _ ≤ G_int * M_sq := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hm_int hGint_nn
  · -- E_b ∘ W_m
    have hKm_meas : Measurable (Function.uncurry fun x y => heatParamBase G α' s x y * m x) :=
      hK_meas.mul (hm.comp measurable_fst)
    have hKm_bd : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖heatParamBase G α' s x y * m x‖ ≤ B_b * M := fun x hx y hy => by
      rw [norm_mul]; exact mul_le_mul (hbd x hx y hy) (hmbd x hx) (norm_nonneg _) hBb
    rw [integralOp_comp_mulMeasOp hΩ hK_meas hBb hbd hm hM hmbd hKm_meas (mul_nonneg hBb hM) hKm_bd]
    rw [← hsqrt_eq]; unfold hsNorm
    refine Real.sqrt_le_sqrt ?_
    rw [(integralOp_isHS hΩ hS hKm_meas (mul_nonneg hBb hM) hKm_bd).2]
    have hprod_int : Integrable (Function.uncurry fun y x : V (n + 1) => ‖heatParamBase G α' s x y * m x‖ ^ 2)
        ((dx Ω).prod (dx Ω)) := by
      refine (integrable_const ((B_b * M) ^ 2)).mono'
        (((hKm_meas.comp measurable_swap).norm).pow_const 2).aestronglyMeasurable ?_
      have hpa : ∀ᵐ p : V (n + 1) × V (n + 1) ∂(dx Ω).prod (dx Ω), p.1 ∈ Ω ∧ p.2 ∈ Ω := by
        have h1 : (dx Ω).prod (dx Ω) = ((volume : Measure (V (n + 1))).prod volume).restrict (Ω ×ˢ Ω) := by
          unfold dx; rw [Measure.prod_restrict]
        rw [h1]; exact ae_restrict_mem (hΩ.2.2.1.measurableSet.prod hΩ.2.2.1.measurableSet)
      filter_upwards [hpa] with p hp
      rw [Function.uncurry, Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hKm_bd p.2 hp.2 p.1 hp.1) 2
    rw [integral_integral_swap hprod_int]
    calc (∫ x, ∫ y, ‖heatParamBase G α' s x y * m x‖ ^ 2 ∂dx Ω ∂dx Ω)
        = ∫ x, ‖m x‖ ^ 2 * (∫ y, ‖heatParamBase G α' s x y‖ ^ 2 ∂dx Ω) ∂dx Ω := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          dsimp only; rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun y => by dsimp only; rw [norm_mul, mul_pow, mul_comm])
      _ ≤ ∫ x, ‖m x‖ ^ 2 * G_int ∂dx Ω := by
          refine integral_mono_ae
            (hprod_int.swap.integral_prod_left.congr (Eventually.of_forall fun x => by
              change (∫ y, ‖heatParamBase G α' s x y * m x‖ ^ 2 ∂dx Ω) = ‖m x‖ ^ 2 * ∫ y, ‖heatParamBase G α' s x y‖ ^ 2 ∂dx Ω
              rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun y => by dsimp only; rw [norm_mul, mul_pow, mul_comm])))
            (hm_int_sq.mul_const G_int) ?_
          filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with x hx
          exact mul_le_mul_of_nonneg_left (hslice_y x hx) (sq_nonneg _)
      _ = (∫ x, ‖m x‖ ^ 2 ∂dx Ω) * G_int := integral_mul_const _ _
      _ ≤ G_int * M_sq := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hm_int hGint_nn

/-! ## Section 3: Weighted lift & residual kernels and Schur / HS operator bounds -/

/-- Collar-weight-stripped lift kernel `heatParamLift G α' s x y / collarWeight Ω L x`. -/
def heatParamLiftW {Ω D : Set (V (n + 1))} (G : HeatGeom Ω D) (α' : ℂ) (s : ℝ)
    (x y : V (n + 1)) : ℂ :=
  heatParamLift G α' s x y / ((collarWeight Ω (gaussLen α') x : ℝ) : ℂ)

/-- Collar-weight-stripped lift residual kernel `heatParamResLift G α' s x y / collarWeight Ω L x`. -/
def heatParamResLiftW {Ω D : Set (V (n + 1))} (G : HeatGeom Ω D) (α' : ℂ) (s : ℝ)
    (x y : V (n + 1)) : ℂ :=
  heatParamResLift G α' s x y / ((collarWeight Ω (gaussLen α') x : ℝ) : ℂ)

theorem measurable_heatParamLiftW_uncurry {Ω D : Set (V (n + 1))} (hΩ : Domain Ω) (hD : Partition Ω D)
    (G : HeatGeom Ω D) {α' : ℂ} (hα : 0 < α'.re) (hL : gaussLen α' ≤ G.r₁ / 8)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    Measurable (Function.uncurry (heatParamLiftW G α' s)) := by
  have hw : Measurable (fun p : V (n + 1) × V (n + 1) => ((collarWeight Ω (gaussLen α') p.1 : ℝ) : ℂ)) := by
    unfold collarWeight
    exact Complex.continuous_ofReal.measurable.comp
      (((Collar.sd_cont Ω).measurable.comp measurable_fst).pow_const 2 |>.neg.div_const _ |>.exp)
  exact (measurable_heatParamLift_uncurry hΩ hD G hα hL hs hs1).div hw

theorem measurable_heatParamResLiftW_uncurry {Ω D : Set (V (n + 1))} (hΩ : Domain Ω) (hD : Partition Ω D)
    (G : HeatGeom Ω D) {α' : ℂ} (hα : 0 < α'.re) (hL : gaussLen α' ≤ G.r₁ / 8)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    Measurable (Function.uncurry (heatParamResLiftW G α' s)) := by
  have hw : Measurable (fun p : V (n + 1) × V (n + 1) => ((collarWeight Ω (gaussLen α') p.1 : ℝ) : ℂ)) := by
    unfold collarWeight
    exact Complex.continuous_ofReal.measurable.comp
      (((Collar.sd_cont Ω).measurable.comp measurable_fst).pow_const 2 |>.neg.div_const _ |>.exp)
  exact (measurable_heatParamResLift_uncurry hΩ hD G hα hL hs hs1).div hw

/-- Uniform `O(ρ^{d/2} L^4)` operator & HS norm bounds on `heatParamResCut`. -/
theorem exists_heatParamResCut_op_hs_bound {Ω D : Set (V (n + 1))} {S : Spectrum (n + 1)}
    (hΩ : Domain Ω) (hD : Partition Ω D) (hS : BasisFor Ω D 0 S) (G : HeatGeom Ω D) :
    ∃ C_cut_op : ℝ, 0 < C_cut_op ∧
      ∀ {α' : ℂ}, 0 < α'.re → gaussLen α' ≤ G.r₁ / 8 →
      ∀ {s : ℝ}, 0 < s → s ≤ 1 →
      ∃ (B : ℝ) (hB : 0 ≤ B) (hbd : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖heatParamResCut G α' s x y‖ ≤ B),
        let R_c := integralOp hΩ (measurable_heatParamResCut_uncurry hΩ hD G α' s) hB hbd
        ‖R_c‖ ≤ C_cut_op * (‖α'‖ / α'.re) ^ (((n + 1 : ℕ) : ℝ) / 2) * gaussLen α' ^ 4 ∧
        IsHS hS R_c ∧
        hsNorm hS R_c ≤ C_cut_op * (‖α'‖ / α'.re) ^ (((n + 1 : ℕ) : ℝ) / 2) * gaussLen α' ^ 4 := by
  obtain ⟨C_cut, hCcut_pos, hcut_pt⟩ := exists_heatParamResCut_bound hΩ G
  have := finite_dx hΩ.2.2.2.1
  let vol : ℝ := (dx Ω).real univ
  have hvol_nn : 0 ≤ vol := ENNReal.toReal_nonneg
  let C_cut_op : ℝ := C_cut * (vol + 1)
  refine ⟨C_cut_op, by positivity, fun {α'} hα hL {s} hs hs1 => ?_⟩
  let B : ℝ := C_cut * (‖α'‖ / α'.re) ^ (((n + 1 : ℕ) : ℝ) / 2) * gaussLen α' ^ 4
  have hB : 0 ≤ B := by dsimp only [B]; have := gaussLen_pos hα; positivity
  have hbd : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖heatParamResCut G α' s x y‖ ≤ B := fun x hx y hy =>
    hcut_pt hα hL hs hs1 x hx y hy
  refine ⟨B, hB, hbd, ?_, ?_, ?_⟩
  · have hmeas := measurable_heatParamResCut_uncurry hΩ hD G α' s
    have hrow : ∀ x ∈ Ω, (∫ y, ‖heatParamResCut G α' s x y‖ ∂dx Ω) ≤ B * vol := fun x hx => by
      have hi : Integrable (fun y => ‖heatParamResCut G α' s x y‖) (dx Ω) :=
        (integrable_const B).mono' (hmeas.comp (measurable_const.prodMk measurable_id)).norm.aestronglyMeasurable
          ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun y hy => by
            rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hbd x hx y hy)
      calc (∫ y, ‖heatParamResCut G α' s x y‖ ∂dx Ω)
          ≤ ∫ _y, B ∂dx Ω := integral_mono_ae hi (integrable_const B) ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun y hy => hbd x hx y hy)
        _ = vol * B := by rw [integral_const, smul_eq_mul]
        _ = B * vol := mul_comm _ _
    have hcol : ∀ y ∈ Ω, (∫ x, ‖heatParamResCut G α' s x y‖ ∂dx Ω) ≤ B * vol := fun y hy => by
      have hi : Integrable (fun x => ‖heatParamResCut G α' s x y‖) (dx Ω) :=
        (integrable_const B).mono' (hmeas.comp (measurable_id.prodMk measurable_const)).norm.aestronglyMeasurable
          ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun x hx => by
            rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hbd x hx y hy)
      calc (∫ x, ‖heatParamResCut G α' s x y‖ ∂dx Ω)
          ≤ ∫ _x, B ∂dx Ω := integral_mono_ae hi (integrable_const B) ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun x hx => hbd x hx y hy)
        _ = vol * B := by rw [integral_const, smul_eq_mul]
        _ = B * vol := mul_comm _ _
    have hsch := opNorm_integralOp_le_schur hΩ hmeas hB (mul_nonneg hB hvol_nn) (mul_nonneg hB hvol_nn) hbd hrow hcol
    rw [Real.sqrt_mul_self (mul_nonneg hB hvol_nn)] at hsch
    refine hsch.trans ?_
    dsimp only [B, C_cut_op]; nlinarith [show 0 ≤ C_cut * (‖α'‖ / α'.re) ^ (((n + 1 : ℕ) : ℝ) / 2) * gaussLen α' ^ 4 by positivity]
  · exact (integralOp_isHS hΩ hS (measurable_heatParamResCut_uncurry hΩ hD G α' s) hB hbd).1
  · have hhs := (integralOp_isHS hΩ hS (measurable_heatParamResCut_uncurry hΩ hD G α' s) hB hbd).2
    unfold hsNorm
    rw [hhs]
    have hsq_le : (∫ y, ∫ x, ‖heatParamResCut G α' s x y‖ ^ 2 ∂dx Ω ∂dx Ω) ≤ (B * vol) ^ 2 := by
      have hmeas := measurable_heatParamResCut_uncurry hΩ hD G α' s
      have hin : ∀ y ∈ Ω, (∫ x, ‖heatParamResCut G α' s x y‖ ^ 2 ∂dx Ω) ≤ vol * B ^ 2 := fun y hy => by
        have hi : Integrable (fun x => ‖heatParamResCut G α' s x y‖ ^ 2) (dx Ω) :=
          (integrable_const (B ^ 2)).mono'
            ((hmeas.comp (measurable_id.prodMk measurable_const)).norm.pow_const 2).aestronglyMeasurable
            ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun x hx => by
              rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hbd x hx y hy) 2)
        calc (∫ x, ‖heatParamResCut G α' s x y‖ ^ 2 ∂dx Ω)
            ≤ ∫ _x, B ^ 2 ∂dx Ω := integral_mono_ae hi (integrable_const _) ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun x hx =>
              pow_le_pow_left₀ (norm_nonneg _) (hbd x hx y hy) 2)
          _ = vol * B ^ 2 := by rw [integral_const, smul_eq_mul]
      have hprod_int : Integrable (fun p : V (n + 1) × V (n + 1) => ‖heatParamResCut G α' s p.2 p.1‖ ^ 2)
          ((dx Ω).prod (dx Ω)) := by
        refine (integrable_const (B ^ 2)).mono' (((hmeas.comp measurable_swap).norm).pow_const 2).aestronglyMeasurable ?_
        have hpa : ∀ᵐ p : V (n + 1) × V (n + 1) ∂(dx Ω).prod (dx Ω), p.1 ∈ Ω ∧ p.2 ∈ Ω := by
          have h1 : (dx Ω).prod (dx Ω) = ((volume : Measure (V (n + 1))).prod volume).restrict (Ω ×ˢ Ω) := by
            unfold dx; rw [Measure.prod_restrict]
          rw [h1]; exact ae_restrict_mem (hΩ.2.2.1.measurableSet.prod hΩ.2.2.1.measurableSet)
        filter_upwards [hpa] with p hp
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hbd p.2 hp.2 p.1 hp.1) 2
      calc (∫ y, ∫ x, ‖heatParamResCut G α' s x y‖ ^ 2 ∂dx Ω ∂dx Ω)
          ≤ ∫ _y, vol * B ^ 2 ∂dx Ω :=
            integral_mono_ae hprod_int.integral_prod_left (integrable_const _)
              ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono hin)
        _ = vol * (vol * B ^ 2) := by rw [integral_const, smul_eq_mul]
        _ = (B * vol) ^ 2 := by ring
    calc Real.sqrt (∫ y, ∫ x, ‖heatParamResCut G α' s x y‖ ^ 2 ∂dx Ω ∂dx Ω)
        ≤ Real.sqrt ((B * vol) ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = B * vol := Real.sqrt_sq (mul_nonneg hB hvol_nn)
      _ ≤ C_cut_op * (‖α'‖ / α'.re) ^ (((n + 1 : ℕ) : ℝ) / 2) * gaussLen α' ^ 4 := by
          dsimp only [B, C_cut_op]; nlinarith [show 0 ≤ C_cut * (‖α'‖ / α'.re) ^ (((n + 1 : ℕ) : ℝ) / 2) * gaussLen α' ^ 4 by positivity]

/-- **Unified Operator & HS Bounds on `heatParamLiftW` and `heatParamResLiftW`**:
- Schur operator norm of `heatParamResLiftW G α' s` for ALL `s ∈ (0, 1]`:
  `≤ C_op * (√s)⁻¹ * ρ^{d/2 + 3} * L`;
- HS norm of `heatParamResLiftW G α' s` for `s ∈ [1/2, 1]`:
  `≤ C_op * ρ^{d/4 + 3} * L^{3/2} * ‖α'‖^{-d/4}`;
- HS norm of `heatParamLiftW G α' 1`:
  `≤ C_op * ρ^{d/4 + 2} * L^{3/2} * ‖α'‖^{-d/4}`! -/
theorem exists_heatParamLiftW_and_resW_op_hs_bounds {Ω D : Set (V (n + 1))} {S : Spectrum (n + 1)}
    (hΩ : Domain Ω) (hD : Partition Ω D) (hS : BasisFor Ω D 0 S) (G : HeatGeom Ω D) :
    ∃ C_op : ℝ, 0 < C_op ∧
      ∀ {α' : ℂ} (hα : 0 < α'.re) (hL : gaussLen α' ≤ G.r₁ / 8),
      ∀ {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1),
      ∃ (B_l B_r : ℝ) (hBl : 0 ≤ B_l) (hBr : 0 ≤ B_r)
        (hbd_l : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖heatParamLiftW G α' s x y‖ ≤ B_l)
        (hbd_r : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖heatParamResLiftW G α' s x y‖ ≤ B_r),
        let E_lw := integralOp hΩ (measurable_heatParamLiftW_uncurry hΩ hD G hα hL hs hs1) hBl hbd_l
        let R_lw := integralOp hΩ (measurable_heatParamResLiftW_uncurry hΩ hD G hα hL hs hs1) hBr hbd_r
        let ρ : ℝ := ‖α'‖ / α'.re
        let L : ℝ := gaussLen α'
        ‖R_lw‖ ≤ C_op * (Real.sqrt s)⁻¹ * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * L ∧
        ((1 / 2 : ℝ) ≤ s →
          IsHS hS R_lw ∧
          hsNorm hS R_lw ≤ C_op * ρ ^ (((n + 1 : ℕ) : ℝ) / 4 + 3) * L ^ (3 / 2 : ℝ) *
            ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4)) ∧
        (s = 1 →
          IsHS hS E_lw ∧
          hsNorm hS E_lw ≤ C_op * ρ ^ (((n + 1 : ℕ) : ℝ) / 4 + 3) * L ^ (3 / 2 : ℝ) *
            ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4)) := by
  obtain ⟨C_pt, hCpt_pos, hpt_all⟩ := exists_heatParamLift_and_res_pointwise_bound hΩ G
  have := finite_dx hΩ.2.2.2.1
  let vol : ℝ := (dx Ω).real univ
  have hvol_nn : 0 ≤ vol := ENNReal.toReal_nonneg
  let K_L1 : ℝ := (96 / 4 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)
  let K_L2 : ℝ := (96 / 8 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) * (4 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ) / 2)
  let K_hs : ℝ := Real.sqrt (2 * G.C_col * (vol + 2 ^ (n + 2) * K_L2))
  let C_op : ℝ := C_pt * max (vol + K_L1) (K_hs + 1)
  have hCop_pos : 0 < C_op := by
    dsimp only [C_op, K_L1]; positivity
  refine ⟨C_op, hCop_pos, fun {α'} hα hL {s} hs hs1 => ?_⟩
  have hα0 : α' ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hα; linarith
  have hαn : 0 < ‖α'‖ := norm_pos_iff.mpr hα0
  let ρ : ℝ := ‖α'‖ / α'.re
  let L : ℝ := gaussLen α'
  have hL_pos : 0 < L := gaussLen_pos hα
  have hL_le1 : L ≤ 1 := hL.trans (by linarith [G.hr₁_one, G.hr₁])
  have hρ_ge1 : 1 ≤ ρ := by dsimp only [ρ]; rw [one_le_div hα]; exact Complex.re_le_norm α'
  have hρ_pos : 0 < ρ := by linarith
  have hG0_pos : 0 < (4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) := by positivity
  -- Pointwise norm of heatParamLiftW and heatParamResLiftW on Ω × Ω!
  have hnorm_l : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖heatParamLiftW G α' s x y‖ =
      if sd Ω y ≤ Real.sqrt s * L then ‖heatParamLift G α' s x y‖ / collarWeight Ω L x else 0 := fun x _ y hy => by
    unfold heatParamLiftW
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (collarWeight_pos _ _ _).le]
    split_ifs with hle
    · rfl
    · have hz := (heatParamLift_and_res_eq_zero_of_lt hΩ hD G hα hL hs hs1 (x := x) hy (not_le.mp hle)).1
      rw [hz, norm_zero, zero_div]
  have hnorm_r : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖heatParamResLiftW G α' s x y‖ =
      if sd Ω y ≤ Real.sqrt s * L then ‖heatParamResLift G α' s x y‖ / collarWeight Ω L x else 0 := fun x _ y hy => by
    unfold heatParamResLiftW
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (collarWeight_pos _ _ _).le]
    split_ifs with hle
    · rfl
    · have hz := (heatParamLift_and_res_eq_zero_of_lt hΩ hD G hα hL hs hs1 (x := x) hy (not_le.mp hle)).2
      rw [hz, norm_zero, zero_div]
  let B_l : ℝ := C_pt * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * L ^ 4 +
    C_pt * ρ ^ 2 * (Real.sqrt s * L) * (4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2)
  let B_r : ℝ := C_pt * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * L ^ 4 +
    C_pt * (Real.sqrt s)⁻¹ * ρ ^ 3 * L * (4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2)
  have hBl : 0 ≤ B_l := by dsimp only [B_l]; positivity
  have hBr : 0 ≤ B_r := by dsimp only [B_r]; positivity
  have hbd_l : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖heatParamLiftW G α' s x y‖ ≤ B_l := fun x hx y hy => by
    rw [hnorm_l x hx y hy]; split_ifs with hle
    · refine (hpt_all hα hL hs hs1 x hx y hy hle).1.trans ?_
      have hexp : Real.exp (-(‖y - x‖ ^ 2) / (96 * s * L ^ 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      dsimp only [B_l]
      gcongr; exact mul_le_of_le_one_right (by positivity) hexp
    · exact hBl
  have hbd_r : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖heatParamResLiftW G α' s x y‖ ≤ B_r := fun x hx y hy => by
    rw [hnorm_r x hx y hy]; split_ifs with hle
    · refine (hpt_all hα hL hs hs1 x hx y hy hle).2.trans ?_
      have hexp : Real.exp (-(‖y - x‖ ^ 2) / (96 * s * L ^ 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      dsimp only [B_r]
      gcongr; exact mul_le_of_le_one_right (by positivity) hexp
    · exact hBr
  refine ⟨B_l, B_r, hBl, hBr, hbd_l, hbd_r, ?_, ?_, ?_⟩
  · -- Part 1: Schur operator norm bound for R_lw!
    have hmeas_r := measurable_heatParamResLiftW_uncurry hΩ hD G hα hL hs hs1
    have hL4_le : L ^ 4 ≤ (Real.sqrt s)⁻¹ * L := by
      have h1 : L ^ 4 ≤ L := by
        have := pow_le_pow_of_le_one hL_pos.le hL_le1 (show 1 ≤ 4 by omega); simpa using this
      have hs_inv : 1 ≤ (Real.sqrt s)⁻¹ := one_le_inv₀ (Real.sqrt_pos.mpr hs) |>.mpr (Real.sqrt_le_one.mpr hs1)
      calc L ^ 4 ≤ 1 * L := by linarith
        _ ≤ (Real.sqrt s)⁻¹ * L := mul_le_mul_of_nonneg_right hs_inv hL_pos.le
    have hρ_add : ρ ^ 3 * ρ ^ (((n + 1 : ℕ) : ℝ) / 2) = ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) := by
      rw [← Real.rpow_natCast ρ 3, ← Real.rpow_add hρ_pos]; congr 1; push_cast; ring
    let M_sch : ℝ := C_op * (Real.sqrt s)⁻¹ * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * L
    have hMsch_nn : 0 ≤ M_sch := by dsimp only [M_sch]; positivity
    have hslice_L1 : ∀ (x₀ : V (n + 1)),
        (∫ z, C_pt * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * L ^ 4 +
          C_pt * (Real.sqrt s)⁻¹ * ρ ^ 3 * L *
            ((4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
              Real.exp (-(‖z - x₀‖ ^ 2) / (96 * s * L ^ 2))) ∂dx Ω) ≤ M_sch := fun x₀ => by
      have hint_g : Integrable (fun z => (4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
            Real.exp (-(‖z - x₀‖ ^ 2) / (96 * s * L ^ 2))) (dx Ω) := by
        refine (integrable_const ((4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2))).mono' (by fun_prop)
          (Eventually.of_forall fun z => ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity)
          (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
      rw [integral_add (integrable_const _) (hint_g.const_mul _), integral_const, smul_eq_mul, integral_const_mul]
      have hsc := integral_gauss_L1_scaling hΩ (C_e := 96) (by norm_num) hα hs x₀
      have h1 : vol * (C_pt * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * L ^ 4) ≤
          (C_pt * vol) * (Real.sqrt s)⁻¹ * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * L := by
        calc vol * (C_pt * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * L ^ 4)
            = (C_pt * vol * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3)) * L ^ 4 := by ring
          _ ≤ (C_pt * vol * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3)) * ((Real.sqrt s)⁻¹ * L) :=
              mul_le_mul_of_nonneg_left hL4_le (by positivity)
          _ = (C_pt * vol) * (Real.sqrt s)⁻¹ * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * L := by ring
      have h2 : C_pt * (Real.sqrt s)⁻¹ * ρ ^ 3 * L *
            (∫ z, (4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
              Real.exp (-(‖z - x₀‖ ^ 2) / (96 * s * L ^ 2)) ∂dx Ω) ≤
          (C_pt * K_L1) * (Real.sqrt s)⁻¹ * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * L := by
        calc _ ≤ C_pt * (Real.sqrt s)⁻¹ * ρ ^ 3 * L * (K_L1 * ρ ^ (((n + 1 : ℕ) : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_left hsc (by positivity)
          _ = (C_pt * K_L1) * (Real.sqrt s)⁻¹ * (ρ ^ 3 * ρ ^ (((n + 1 : ℕ) : ℝ) / 2)) * L := by ring
          _ = (C_pt * K_L1) * (Real.sqrt s)⁻¹ * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * L := by rw [hρ_add]
      have hC_le : C_pt * (vol + K_L1) ≤ C_op := mul_le_mul_of_nonneg_left (le_max_left _ _) hCpt_pos.le
      calc _ ≤ (C_pt * (vol + K_L1)) * ((Real.sqrt s)⁻¹ * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * L) := by linarith
        _ ≤ C_op * ((Real.sqrt s)⁻¹ * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * L) := mul_le_mul_of_nonneg_right hC_le (by positivity)
        _ = M_sch := by dsimp only [M_sch]; ring
    have hrow : ∀ x ∈ Ω, (∫ y, ‖heatParamResLiftW G α' s x y‖ ∂dx Ω) ≤ M_sch := fun x hx => by
      have hi1 : Integrable (fun y => ‖heatParamResLiftW G α' s x y‖) (dx Ω) :=
        (integrable_const B_r).mono' (hmeas_r.comp (measurable_const.prodMk measurable_id)).norm.aestronglyMeasurable
          ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun y hy => by
            rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hbd_r x hx y hy)
      have hi2 : Integrable (fun y => C_pt * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * L ^ 4 +
          C_pt * (Real.sqrt s)⁻¹ * ρ ^ 3 * L *
            ((4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
              Real.exp (-(‖y - x‖ ^ 2) / (96 * s * L ^ 2)))) (dx Ω) :=
        (integrable_const B_r).mono' (by fun_prop) (Eventually.of_forall fun y => by
          rw [Real.norm_of_nonneg (by positivity)]
          dsimp only [B_r]; gcongr
          exact mul_le_of_le_one_right (by positivity)
            (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))))
      refine (integral_mono_ae hi1 hi2 ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun y hy => ?_)).trans (hslice_L1 x)
      dsimp only; rw [hnorm_r x hx y hy]; split_ifs with hle
      · exact (hpt_all hα hL hs hs1 x hx y hy hle).2
      · positivity
    have hcol : ∀ y ∈ Ω, (∫ x, ‖heatParamResLiftW G α' s x y‖ ∂dx Ω) ≤ M_sch := fun y hy => by
      have hi1 : Integrable (fun x => ‖heatParamResLiftW G α' s x y‖) (dx Ω) :=
        (integrable_const B_r).mono' (hmeas_r.comp (measurable_id.prodMk measurable_const)).norm.aestronglyMeasurable
          ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun x hx => by
            rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hbd_r x hx y hy)
      have hi2 : Integrable (fun x => C_pt * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * L ^ 4 +
          C_pt * (Real.sqrt s)⁻¹ * ρ ^ 3 * L *
            ((4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
              Real.exp (-(‖x - y‖ ^ 2) / (96 * s * L ^ 2)))) (dx Ω) :=
        (integrable_const B_r).mono' (by fun_prop) (Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (by positivity)]
          dsimp only [B_r]; gcongr
          exact mul_le_of_le_one_right (by positivity)
            (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))))
      refine (integral_mono_ae hi1 hi2 ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun x hx => ?_)).trans (hslice_L1 y)
      dsimp only; rw [hnorm_r x hx y hy]; split_ifs with hle
      · have h := (hpt_all hα hL hs hs1 x hx y hy hle).2; rwa [norm_sub_rev] at h
      · positivity
    have hsch := opNorm_integralOp_le_schur hΩ hmeas_r hBr hMsch_nn hMsch_nn hbd_r hrow hcol
    rwa [Real.sqrt_mul_self hMsch_nn] at hsch
  · -- Part 2: HS norm bound for R_lw when 1/2 ≤ s!
    intro hs_half
    have hmeas_r := measurable_heatParamResLiftW_uncurry hΩ hD G hα hL hs hs1
    have hhs_r := integralOp_isHS hΩ hS hmeas_r hBr hbd_r
    refine ⟨hhs_r.1, ?_⟩
    unfold hsNorm; rw [hhs_r.2]
    have hL_to_α : ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * L ^ 5 ≤ ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) := by
      have h1 : ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) = ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * L ^ (-((n + 1 : ℕ) : ℝ)) := by
        have hL2 : ‖α'‖ = L ^ 2 / ρ := by
          dsimp only [L, ρ]; rw [gaussLen_sq_eq hα]; field_simp [hα.ne', hαn.ne']
        rw [hL2, Real.div_rpow (sq_nonneg L) hρ_pos.le,
          show (L ^ 2) ^ (-((n + 1 : ℕ) : ℝ) / 2) = L ^ (-((n + 1 : ℕ) : ℝ)) by
            rw [← Real.rpow_natCast L 2, ← Real.rpow_mul hL_pos.le]; congr 1; push_cast; ring,
          div_eq_mul_inv, ← Real.rpow_neg hρ_pos.le, neg_div, neg_neg, mul_comm]
      rw [h1]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hle1 : L ^ 5 ≤ 1 := pow_le_one₀ hL_pos.le hL_le1
      have h1le : (1 : ℝ) ≤ L ^ (-((n + 1 : ℕ) : ℝ)) := by
        rw [Real.rpow_neg hL_pos.le, one_le_inv₀ (by positivity), Real.rpow_natCast]
        exact pow_le_one₀ hL_pos.le hL_le1
      exact hle1.trans h1le
    have hslice_hs : ∀ y ∈ Ω, (∫ x, ‖heatParamResLiftW G α' s x y‖ ^ 2 ∂dx Ω) ≤
        if sd Ω y ≤ L then
          2 * C_pt ^ 2 * (vol + 2 ^ (n + 2) * K_L2) *
            ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 6) * L ^ 2 * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 2)
        else 0 := fun y hy => by
      split_ifs with hsdy_L
      · by_cases hsdy_sL : sd Ω y ≤ Real.sqrt s * L
        · have hpt_sq : ∀ x ∈ Ω, ‖heatParamResLiftW G α' s x y‖ ^ 2 ≤
              2 * (C_pt * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * L ^ 4) ^ 2 +
              2 * (C_pt * (Real.sqrt s)⁻¹ * ρ ^ 3 * L) ^ 2 *
                ((4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
                  Real.exp (-(‖x - y‖ ^ 2) / (96 * s * L ^ 2))) ^ 2 := fun x hx => by
            rw [hnorm_r x hx y hy]; simp only [hsdy_sL, ↓reduceIte]
            have h := (hpt_all hα hL hs hs1 x hx y hy hsdy_sL).2
            rw [norm_sub_rev] at h
            have hsq := pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (collarWeight_pos _ _ _).le) h 2
            nlinarith [sq_nonneg (C_pt * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * L ^ 4 -
              C_pt * (Real.sqrt s)⁻¹ * ρ ^ 3 * L *
                ((4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
                  Real.exp (-(‖x - y‖ ^ 2) / (96 * s * L ^ 2))))]
          have hi1 : Integrable (fun x => ‖heatParamResLiftW G α' s x y‖ ^ 2) (dx Ω) :=
            (integrable_const (B_r ^ 2)).mono'
              ((hmeas_r.comp (measurable_id.prodMk measurable_const)).norm.pow_const 2).aestronglyMeasurable
              ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun x hx => by
                rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hbd_r x hx y hy) 2)
          have hint_g2 : Integrable (fun x => ((4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
                Real.exp (-(‖x - y‖ ^ 2) / (96 * s * L ^ 2))) ^ 2) (dx Ω) := by
            refine (integrable_const (((4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2)) ^ 2)).mono' (by fun_prop)
              (Eventually.of_forall fun x => ?_)
            rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
            exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (Real.exp_pos _).le
              (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))))
          have hi2 : Integrable (fun x => 2 * (C_pt * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * L ^ 4) ^ 2 +
              2 * (C_pt * (Real.sqrt s)⁻¹ * ρ ^ 3 * L) ^ 2 *
                ((4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
                  Real.exp (-(‖x - y‖ ^ 2) / (96 * s * L ^ 2))) ^ 2) (dx Ω) :=
            (integrable_const _).add (hint_g2.const_mul _)
          have hstep := integral_mono_ae hi1 hi2 ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono hpt_sq)
          rw [integral_add (integrable_const _) (hint_g2.const_mul _), integral_const, smul_eq_mul, integral_const_mul] at hstep
          have hsc := integral_gauss_sq_scaling hΩ (C_e := 96) (by norm_num) hα hs y
          have hρ_sq : (ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3)) ^ 2 = ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 6) * ρ ^ (((n + 1 : ℕ) : ℝ) / 2) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hρ_pos.le, ← Real.rpow_add hρ_pos]; congr 1; push_cast; ring
          have ht1 : vol * (2 * (C_pt * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * L ^ 4) ^ 2) ≤
              2 * C_pt ^ 2 * vol * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 6) * L ^ 2 * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) := by
            have hL8 : L ^ 8 ≤ L ^ 2 * L ^ 5 := by
              rw [show (8 : ℕ) = 2 + 6 by omega, pow_add, show (6 : ℕ) = 5 + 1 by omega, pow_add, pow_one]
              exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (pow_nonneg hL_pos.le 5) hL_le1) (sq_nonneg L)
            calc vol * (2 * (C_pt * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * L ^ 4) ^ 2)
                = 2 * C_pt ^ 2 * vol * (ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3)) ^ 2 * L ^ 8 := by ring
              _ = 2 * C_pt ^ 2 * vol * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 6) * (ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * L ^ 8) := by rw [hρ_sq]; ring
              _ ≤ 2 * C_pt ^ 2 * vol * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 6) * (L ^ 2 * (ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * L ^ 5)) :=
                  mul_le_mul_of_nonneg_left (by
                    rw [show L ^ 2 * (ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * L ^ 5) = ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * (L ^ 2 * L ^ 5) by ring]
                    exact mul_le_mul_of_nonneg_left hL8 (by positivity)) (by positivity)
              _ ≤ 2 * C_pt ^ 2 * vol * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 6) * (L ^ 2 * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 2)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL_to_α (sq_nonneg L)) (by positivity)
              _ = _ := by ring
          have ht2 : 2 * (C_pt * (Real.sqrt s)⁻¹ * ρ ^ 3 * L) ^ 2 * (K_L2 * ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * (s * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2)) ≤
              2 * C_pt ^ 2 * (2 ^ (n + 2) * K_L2) * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 6) * L ^ 2 * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) := by
            have hs_inv_sq : ((Real.sqrt s)⁻¹) ^ 2 = s⁻¹ := by rw [inv_pow, Real.sq_sqrt hs.le]
            have hs_inv_le : s⁻¹ ≤ 2 := (inv_le_comm₀ hs zero_lt_two).mpr (by linarith)
            have hs_rpow : (s * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) ≤ (2 : ℝ) ^ (n + 1) * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) := by
              rw [Real.mul_rpow hs.le hαn.le]
              have h1 : s ^ (-((n + 1 : ℕ) : ℝ) / 2) ≤ (2 : ℝ) ^ (n + 1) := by
                rw [neg_div, Real.rpow_neg hs.le]
                have ha : (2⁻¹ : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) ≤ s ^ (((n + 1 : ℕ) : ℝ) / 2) :=
                  Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
                have hb : (s ^ (((n + 1 : ℕ) : ℝ) / 2))⁻¹ ≤ ((2⁻¹ : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2))⁻¹ :=
                  inv_anti₀ (by positivity) ha
                refine hb.trans ?_
                rw [← Real.inv_rpow (by positivity), inv_inv, ← Real.rpow_natCast (2 : ℝ) (n + 1)]
                exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              exact mul_le_mul_of_nonneg_right h1 (by positivity)
            have hρ6 : ρ ^ 6 * ρ ^ (((n + 1 : ℕ) : ℝ) / 2) = ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 6) := by
              rw [← Real.rpow_natCast ρ 6, ← Real.rpow_add hρ_pos]; congr 1; push_cast; ring
            calc 2 * (C_pt * (Real.sqrt s)⁻¹ * ρ ^ 3 * L) ^ 2 * (K_L2 * ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * (s * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2))
                = 2 * C_pt ^ 2 * K_L2 * ((Real.sqrt s)⁻¹) ^ 2 * (ρ ^ 6 * ρ ^ (((n + 1 : ℕ) : ℝ) / 2)) * L ^ 2 *
                    (s * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) := by ring
              _ = 2 * C_pt ^ 2 * K_L2 * s⁻¹ * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 6) * L ^ 2 *
                    (s * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) := by rw [hs_inv_sq, hρ6]
              _ ≤ 2 * C_pt ^ 2 * K_L2 * 2 * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 6) * L ^ 2 *
                    ((2 : ℝ) ^ (n + 1) * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 2)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hs_inv_le (by positivity)) (by positivity)) (sq_nonneg L))
                    hs_rpow (by positivity) (by positivity)
              _ = 2 * C_pt ^ 2 * (2 ^ (n + 2) * K_L2) * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 6) * L ^ 2 *
                    ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) := by rw [pow_succ]; ring
          have hstep2 : (∫ x, ‖heatParamResLiftW G α' s x y‖ ^ 2 ∂dx Ω) ≤
              vol * (2 * (C_pt * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * L ^ 4) ^ 2) +
              2 * (C_pt * (Real.sqrt s)⁻¹ * ρ ^ 3 * L) ^ 2 *
                (K_L2 * ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * (s * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2)) :=
            hstep.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsc (by positivity)))
          linarith only [hstep2, ht1, ht2]
        · have hzero : (∫ x, ‖heatParamResLiftW G α' s x y‖ ^ 2 ∂dx Ω) = 0 := by
            refine integral_eq_zero_of_ae ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun x hx => ?_)
            change ‖heatParamResLiftW G α' s x y‖ ^ 2 = 0
            rw [hnorm_r x hx y hy]; simp only [hsdy_sL, ↓reduceIte, zero_pow two_ne_zero]
          rw [hzero]; positivity
      · have hsdy_gt : ¬ sd Ω y ≤ Real.sqrt s * L := fun hle => hsdy_L (hle.trans (mul_le_of_le_one_left hL_pos.le (Real.sqrt_le_one.mpr hs1)))
        have hzero : (∫ x, ‖heatParamResLiftW G α' s x y‖ ^ 2 ∂dx Ω) = 0 := by
          refine integral_eq_zero_of_ae ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun x hx => ?_)
          change ‖heatParamResLiftW G α' s x y‖ ^ 2 = 0
          rw [hnorm_r x hx y hy]; simp only [hsdy_gt, ↓reduceIte, zero_pow two_ne_zero]
        rw [hzero]
    let S_col : Set (V (n + 1)) := {y | sd Ω y ≤ L}
    have hScol_meas : MeasurableSet S_col := isClosed_le (Collar.sd_cont Ω) continuous_const |>.measurableSet
    let C_in : ℝ := 2 * C_pt ^ 2 * (vol + 2 ^ (n + 2) * K_L2) *
      ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 6) * L ^ 2 * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 2)
    have hCin_nn : 0 ≤ C_in := by dsimp only [C_in]; positivity
    have hprod_int : Integrable (fun p : V (n + 1) × V (n + 1) => ‖heatParamResLiftW G α' s p.2 p.1‖ ^ 2)
        ((dx Ω).prod (dx Ω)) := by
      refine (integrable_const (B_r ^ 2)).mono' (((hmeas_r.comp measurable_swap).norm).pow_const 2).aestronglyMeasurable ?_
      have hpa : ∀ᵐ p : V (n + 1) × V (n + 1) ∂(dx Ω).prod (dx Ω), p.1 ∈ Ω ∧ p.2 ∈ Ω := by
        have h1 : (dx Ω).prod (dx Ω) = ((volume : Measure (V (n + 1))).prod volume).restrict (Ω ×ˢ Ω) := by
          unfold dx; rw [Measure.prod_restrict]
        rw [h1]; exact ae_restrict_mem (hΩ.2.2.1.measurableSet.prod hΩ.2.2.1.measurableSet)
      filter_upwards [hpa] with p hp
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hbd_r p.2 hp.2 p.1 hp.1) 2
    have hcol_meas : (dx Ω).real S_col ≤ G.C_col * L := by
      have heq : (dx Ω).real S_col = (dx Ω).real {y : V (n + 1) | y ∈ Ω ∧ sd Ω y ≤ L} := by
        have hset : {y : V (n + 1) | y ∈ Ω ∧ sd Ω y ≤ L} = Ω ∩ S_col := rfl
        unfold Measure.real; congr 1
        unfold dx; rw [hset, Measure.restrict_apply hScol_meas,
          Measure.restrict_apply (hΩ.2.2.1.measurableSet.inter hScol_meas)]
        congr 1; ext y; simp [and_comm]
      rw [heq]; exact G.hcol_vol L hL_pos
    have htot_sq : (∫ y, ∫ x, ‖heatParamResLiftW G α' s x y‖ ^ 2 ∂dx Ω ∂dx Ω) ≤
        (C_op * ρ ^ (((n + 1 : ℕ) : ℝ) / 4 + 3) * L ^ (3 / 2 : ℝ) * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4)) ^ 2 := by
      calc (∫ y, ∫ x, ‖heatParamResLiftW G α' s x y‖ ^ 2 ∂dx Ω ∂dx Ω)
          ≤ ∫ y, S_col.indicator (fun _ => C_in) y ∂dx Ω := by
            refine integral_mono_ae hprod_int.integral_prod_left ((integrable_const C_in).indicator hScol_meas) ?_
            filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with y hy
            have h1 := hslice_hs y hy
            by_cases hyS : y ∈ S_col
            · rw [indicator_of_mem hyS]; have hsd : sd Ω y ≤ L := hyS; simp only [hsd, ↓reduceIte] at h1; exact h1
            · rw [indicator_of_notMem hyS]; have hsd : ¬ sd Ω y ≤ L := hyS; simp only [hsd, ↓reduceIte] at h1; exact h1
        _ = (dx Ω).real S_col * C_in := by rw [integral_indicator_const _ hScol_meas, smul_eq_mul]
        _ ≤ (G.C_col * L) * C_in := mul_le_mul_of_nonneg_right hcol_meas hCin_nn
        _ = (C_pt * K_hs) ^ 2 * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 6) * L ^ 3 * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) := by
            dsimp only [C_in, K_hs]
            rw [mul_pow, Real.sq_sqrt (by have := G.hC_col; positivity)]; ring
        _ ≤ C_op ^ 2 * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 6) * L ^ 3 * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) := by
            have hC : C_pt * K_hs ≤ C_op := by
              dsimp only [C_op]
              exact mul_le_mul_of_nonneg_left ((by linarith : K_hs ≤ K_hs + 1).trans (le_max_right _ _)) hCpt_pos.le
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) hC 2) (by positivity)) (by positivity)) (by positivity)
        _ = (C_op * ρ ^ (((n + 1 : ℕ) : ℝ) / 4 + 3) * L ^ (3 / 2 : ℝ) * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4)) ^ 2 := by
            have h1 : (ρ ^ (((n + 1 : ℕ) : ℝ) / 4 + 3)) ^ 2 = ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 6) := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hρ_pos.le]; congr 1; push_cast; ring
            have h2 : (L ^ (3 / 2 : ℝ)) ^ 2 = L ^ 3 := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hL_pos.le, ← Real.rpow_natCast L 3]; congr 1; norm_num
            have h3 : (‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4)) ^ 2 = ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hαn.le]; congr 1; push_cast; ring
            conv_rhs => rw [mul_pow, mul_pow, mul_pow, h1, h2, h3]
    exact (Real.sqrt_le_sqrt htot_sq).trans_eq (Real.sqrt_sq (by positivity))
  · -- Part 3: HS norm bound for E_lw when s = 1!
    intro hs_eq
    subst hs_eq
    have hmeas_l := measurable_heatParamLiftW_uncurry hΩ hD G hα hL hs hs1
    have hhs_l := integralOp_isHS hΩ hS hmeas_l hBl hbd_l
    refine ⟨hhs_l.1, ?_⟩
    unfold hsNorm; rw [hhs_l.2]
    have hL_to_α : ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * L ^ 5 ≤ ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) := by
      have h1 : ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) = ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * L ^ (-((n + 1 : ℕ) : ℝ)) := by
        have hL2 : ‖α'‖ = L ^ 2 / ρ := by
          dsimp only [L, ρ]; rw [gaussLen_sq_eq hα]; field_simp [hα.ne', hαn.ne']
        rw [hL2, Real.div_rpow (sq_nonneg L) hρ_pos.le,
          show (L ^ 2) ^ (-((n + 1 : ℕ) : ℝ) / 2) = L ^ (-((n + 1 : ℕ) : ℝ)) by
            rw [← Real.rpow_natCast L 2, ← Real.rpow_mul hL_pos.le]; congr 1; push_cast; ring,
          div_eq_mul_inv, ← Real.rpow_neg hρ_pos.le, neg_div, neg_neg, mul_comm]
      rw [h1]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hle1 : L ^ 5 ≤ 1 := pow_le_one₀ hL_pos.le hL_le1
      have h1le : (1 : ℝ) ≤ L ^ (-((n + 1 : ℕ) : ℝ)) := by
        rw [Real.rpow_neg hL_pos.le, one_le_inv₀ (by positivity), Real.rpow_natCast]
        exact pow_le_one₀ hL_pos.le hL_le1
      exact hle1.trans h1le
    have hslice_hs : ∀ y ∈ Ω, (∫ x, ‖heatParamLiftW G α' 1 x y‖ ^ 2 ∂dx Ω) ≤
        if sd Ω y ≤ L then
          2 * C_pt ^ 2 * (vol + 2 ^ (n + 2) * K_L2) *
            ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 6) * L ^ 2 * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 2)
        else 0 := fun y hy => by
      split_ifs with hsdy_L
      · have hsdy_1L : sd Ω y ≤ Real.sqrt 1 * L := by simpa using hsdy_L
        have hpt_sq : ∀ x ∈ Ω, ‖heatParamLiftW G α' 1 x y‖ ^ 2 ≤
            2 * (C_pt * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * L ^ 4) ^ 2 +
            2 * (C_pt * ρ ^ 2 * L) ^ 2 *
              ((4 * Real.pi * (1 * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
                Real.exp (-(‖x - y‖ ^ 2) / (96 * 1 * L ^ 2))) ^ 2 := fun x hx => by
          rw [hnorm_l x hx y hy]; simp only [hsdy_1L, ↓reduceIte]
          have h := (hpt_all hα hL hs hs1 x hx y hy hsdy_1L).1
          rw [norm_sub_rev, Real.sqrt_one, one_mul] at h
          have hsq := pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (collarWeight_pos _ _ _).le) h 2
          nlinarith [sq_nonneg (C_pt * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * L ^ 4 -
            C_pt * ρ ^ 2 * L *
              ((4 * Real.pi * (1 * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
                Real.exp (-(‖x - y‖ ^ 2) / (96 * 1 * L ^ 2))))]
        have hi1 : Integrable (fun x => ‖heatParamLiftW G α' 1 x y‖ ^ 2) (dx Ω) :=
          (integrable_const (B_l ^ 2)).mono'
            ((hmeas_l.comp (measurable_id.prodMk measurable_const)).norm.pow_const 2).aestronglyMeasurable
            ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun x hx => by
              rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hbd_l x hx y hy) 2)
        have hint_g2 : Integrable (fun x => ((4 * Real.pi * (1 * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
              Real.exp (-(‖x - y‖ ^ 2) / (96 * 1 * L ^ 2))) ^ 2) (dx Ω) := by
          refine (integrable_const (((4 * Real.pi * (1 * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2)) ^ 2)).mono' (by fun_prop)
            (Eventually.of_forall fun x => ?_)
          rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
          exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (Real.exp_pos _).le
            (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))))
        have hi2 : Integrable (fun x => 2 * (C_pt * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * L ^ 4) ^ 2 +
            2 * (C_pt * ρ ^ 2 * L) ^ 2 *
              ((4 * Real.pi * (1 * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
                Real.exp (-(‖x - y‖ ^ 2) / (96 * 1 * L ^ 2))) ^ 2) (dx Ω) :=
          (integrable_const _).add (hint_g2.const_mul _)
        have hstep := integral_mono_ae hi1 hi2 ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono hpt_sq)
        rw [integral_add (integrable_const _) (hint_g2.const_mul _), integral_const, smul_eq_mul, integral_const_mul] at hstep
        have hsc := integral_gauss_sq_scaling hΩ (C_e := 96) (by norm_num) hα hs y
        have hρ_sq : (ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3)) ^ 2 = ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 6) * ρ ^ (((n + 1 : ℕ) : ℝ) / 2) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hρ_pos.le, ← Real.rpow_add hρ_pos]; congr 1; push_cast; ring
        have ht1 : vol * (2 * (C_pt * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * L ^ 4) ^ 2) ≤
            2 * C_pt ^ 2 * vol * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 6) * L ^ 2 * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) := by
          have hL8 : L ^ 8 ≤ L ^ 2 * L ^ 5 := by
            rw [show (8 : ℕ) = 2 + 6 by omega, pow_add, show (6 : ℕ) = 5 + 1 by omega, pow_add, pow_one]
            exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (pow_nonneg hL_pos.le 5) hL_le1) (sq_nonneg L)
          calc vol * (2 * (C_pt * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * L ^ 4) ^ 2)
              = 2 * C_pt ^ 2 * vol * (ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3)) ^ 2 * L ^ 8 := by ring
            _ = 2 * C_pt ^ 2 * vol * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 6) * (ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * L ^ 8) := by rw [hρ_sq]; ring
            _ ≤ 2 * C_pt ^ 2 * vol * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 6) * (L ^ 2 * (ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * L ^ 5)) :=
                mul_le_mul_of_nonneg_left (by
                  rw [show L ^ 2 * (ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * L ^ 5) = ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * (L ^ 2 * L ^ 5) by ring]
                  exact mul_le_mul_of_nonneg_left hL8 (by positivity)) (by positivity)
            _ ≤ 2 * C_pt ^ 2 * vol * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 6) * (L ^ 2 * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 2)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL_to_α (sq_nonneg L)) (by positivity)
            _ = _ := by ring
        have ht2 : 2 * (C_pt * ρ ^ 2 * L) ^ 2 * (K_L2 * ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * (1 * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2)) ≤
            2 * C_pt ^ 2 * (2 ^ (n + 2) * K_L2) * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 6) * L ^ 2 * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) := by
          have hρ4_le6 : ρ ^ 4 ≤ ρ ^ 6 := by
            rw [show ρ ^ 6 = ρ ^ 4 * ρ ^ 2 by ring]; exact le_mul_of_one_le_right (pow_nonneg hρ_pos.le 4) (one_le_pow₀ hρ_ge1)
          have hρ6 : ρ ^ 6 * ρ ^ (((n + 1 : ℕ) : ℝ) / 2) = ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 6) := by
            rw [← Real.rpow_natCast ρ 6, ← Real.rpow_add hρ_pos]; congr 1; push_cast; ring
          have h1_le_2 : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 2) := one_le_pow₀ (by norm_num)
          rw [one_mul]
          calc 2 * (C_pt * ρ ^ 2 * L) ^ 2 * (K_L2 * ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 2))
              = 2 * C_pt ^ 2 * (1 * K_L2) * (ρ ^ 4 * ρ ^ (((n + 1 : ℕ) : ℝ) / 2)) * L ^ 2 * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) := by ring
            _ ≤ 2 * C_pt ^ 2 * ((2 : ℝ) ^ (n + 2) * K_L2) * (ρ ^ 6 * ρ ^ (((n + 1 : ℕ) : ℝ) / 2)) * L ^ 2 * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1_le_2 (by positivity)) (by positivity))
                    (mul_le_mul_of_nonneg_right hρ4_le6 (by positivity)) (by positivity) (by positivity))
                  (sq_nonneg L)) (by positivity)
            _ = _ := by rw [hρ6]
        have hstep2 : (∫ x, ‖heatParamLiftW G α' 1 x y‖ ^ 2 ∂dx Ω) ≤
            vol * (2 * (C_pt * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * L ^ 4) ^ 2) +
            2 * (C_pt * ρ ^ 2 * L) ^ 2 *
              (K_L2 * ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * (1 * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2)) :=
          hstep.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsc (by positivity)))
        linarith only [hstep2, ht1, ht2]
      · have hsdy_gt : ¬ sd Ω y ≤ Real.sqrt 1 * L := by simpa using hsdy_L
        have hzero : (∫ x, ‖heatParamLiftW G α' 1 x y‖ ^ 2 ∂dx Ω) = 0 := by
          refine integral_eq_zero_of_ae ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun x hx => ?_)
          change ‖heatParamLiftW G α' 1 x y‖ ^ 2 = 0
          rw [hnorm_l x hx y hy]; simp only [hsdy_gt, ↓reduceIte, zero_pow two_ne_zero]
        rw [hzero]
    let S_col : Set (V (n + 1)) := {y | sd Ω y ≤ L}
    have hScol_meas : MeasurableSet S_col := isClosed_le (Collar.sd_cont Ω) continuous_const |>.measurableSet
    let C_in : ℝ := 2 * C_pt ^ 2 * (vol + 2 ^ (n + 2) * K_L2) *
      ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 6) * L ^ 2 * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 2)
    have hCin_nn : 0 ≤ C_in := by dsimp only [C_in]; positivity
    have hprod_int : Integrable (fun p : V (n + 1) × V (n + 1) => ‖heatParamLiftW G α' 1 p.2 p.1‖ ^ 2)
        ((dx Ω).prod (dx Ω)) := by
      refine (integrable_const (B_l ^ 2)).mono' (((hmeas_l.comp measurable_swap).norm).pow_const 2).aestronglyMeasurable ?_
      have hpa : ∀ᵐ p : V (n + 1) × V (n + 1) ∂(dx Ω).prod (dx Ω), p.1 ∈ Ω ∧ p.2 ∈ Ω := by
        have h1 : (dx Ω).prod (dx Ω) = ((volume : Measure (V (n + 1))).prod volume).restrict (Ω ×ˢ Ω) := by
          unfold dx; rw [Measure.prod_restrict]
        rw [h1]; exact ae_restrict_mem (hΩ.2.2.1.measurableSet.prod hΩ.2.2.1.measurableSet)
      filter_upwards [hpa] with p hp
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hbd_l p.2 hp.2 p.1 hp.1) 2
    have hcol_meas : (dx Ω).real S_col ≤ G.C_col * L := by
      have heq : (dx Ω).real S_col = (dx Ω).real {y : V (n + 1) | y ∈ Ω ∧ sd Ω y ≤ L} := by
        have hset : {y : V (n + 1) | y ∈ Ω ∧ sd Ω y ≤ L} = Ω ∩ S_col := rfl
        unfold Measure.real; congr 1
        unfold dx; rw [hset, Measure.restrict_apply hScol_meas,
          Measure.restrict_apply (hΩ.2.2.1.measurableSet.inter hScol_meas)]
        congr 1; ext y; simp [and_comm]
      rw [heq]; exact G.hcol_vol L hL_pos
    have htot_sq : (∫ y, ∫ x, ‖heatParamLiftW G α' 1 x y‖ ^ 2 ∂dx Ω ∂dx Ω) ≤
        (C_op * ρ ^ (((n + 1 : ℕ) : ℝ) / 4 + 3) * L ^ (3 / 2 : ℝ) * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4)) ^ 2 := by
      calc (∫ y, ∫ x, ‖heatParamLiftW G α' 1 x y‖ ^ 2 ∂dx Ω ∂dx Ω)
          ≤ ∫ y, S_col.indicator (fun _ => C_in) y ∂dx Ω := by
            refine integral_mono_ae hprod_int.integral_prod_left ((integrable_const C_in).indicator hScol_meas) ?_
            filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with y hy
            have h1 := hslice_hs y hy
            by_cases hyS : y ∈ S_col
            · rw [indicator_of_mem hyS]; have hsd : sd Ω y ≤ L := hyS; simp only [hsd, ↓reduceIte] at h1; exact h1
            · rw [indicator_of_notMem hyS]; have hsd : ¬ sd Ω y ≤ L := hyS; simp only [hsd, ↓reduceIte] at h1; exact h1
        _ = (dx Ω).real S_col * C_in := by rw [integral_indicator_const _ hScol_meas, smul_eq_mul]
        _ ≤ (G.C_col * L) * C_in := mul_le_mul_of_nonneg_right hcol_meas hCin_nn
        _ = (C_pt * K_hs) ^ 2 * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 6) * L ^ 3 * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) := by
            dsimp only [C_in, K_hs]
            rw [mul_pow, Real.sq_sqrt (by have := G.hC_col; positivity)]; ring
        _ ≤ C_op ^ 2 * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 6) * L ^ 3 * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) := by
            have hC : C_pt * K_hs ≤ C_op := by
              dsimp only [C_op]
              exact mul_le_mul_of_nonneg_left ((by linarith : K_hs ≤ K_hs + 1).trans (le_max_right _ _)) hCpt_pos.le
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) hC 2) (by positivity)) (by positivity)) (by positivity)
        _ = (C_op * ρ ^ (((n + 1 : ℕ) : ℝ) / 4 + 3) * L ^ (3 / 2 : ℝ) * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4)) ^ 2 := by
            have h1 : (ρ ^ (((n + 1 : ℕ) : ℝ) / 4 + 3)) ^ 2 = ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 6) := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hρ_pos.le]; congr 1; push_cast; ring
            have h2 : (L ^ (3 / 2 : ℝ)) ^ 2 = L ^ 3 := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hL_pos.le, ← Real.rpow_natCast L 3]; congr 1; norm_num
            have h3 : (‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4)) ^ 2 = ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hαn.le]; congr 1; push_cast; ring
            conv_rhs => rw [mul_pow, mul_pow, mul_pow, h1, h2, h3]
    exact (Real.sqrt_le_sqrt htot_sq).trans_eq (Real.sqrt_sq (by positivity))

end Weyl.Dyn
