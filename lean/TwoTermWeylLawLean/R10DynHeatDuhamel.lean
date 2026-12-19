module

public import TwoTermWeylLawLean.R10DynHeatMode

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal BigOperators ComplexConjugate Classical

namespace Weyl.Dyn

open Dirichlet Boundary MeasureId GaussDiv

variable {d n : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d}

/-! ## Section 1: Adjoint of `mulMeasOp`, collar operators, Carathéodory measurability, and `integralOp` coefficients -/

/-- Adjoint of a bounded measurable multiplication operator `M_m` is `M_{conj ∘ m}`. -/
theorem mulMeasOp_adjoint (hΩ : Domain Ω) {m : Func d} (hm : Measurable m)
    {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ x ∈ Ω, ‖m x‖ ≤ M) :
    (mulMeasOp hΩ hm hM hbd).adjoint =
      mulMeasOp hΩ (Complex.continuous_conj.measurable.comp hm) hM
        (fun x hx => by dsimp only [Function.comp_apply]; rw [Complex.norm_conj]; exact hbd x hx) := by
  refine ContinuousLinearMap.ext fun u => ?_
  refine ext_inner_left ℂ fun v => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, inner_pair, inner_pair]
  have hbd' : ∀ x ∈ Ω, ‖(conj ∘ m) x‖ ≤ M := fun x hx => by
    dsimp only [Function.comp_apply]; rw [Complex.norm_conj]; exact hbd x hx
  have h1 := pair_congr (EventuallyEq.rfl (f := (u : Func d))) (mulMeasOp_ae hΩ hm hM hbd v)
  have h2 := pair_congr (mulMeasOp_ae hΩ (Complex.continuous_conj.measurable.comp hm) hM hbd' u)
    (EventuallyEq.rfl (f := (v : Func d)))
  rw [h1, h2]
  unfold pair
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only [Function.comp_apply]
  rw [map_mul]; ring

/-- Self-adjoint bounded collar-weight multiplication operator `W_L u(x) = collarWeight Ω L x * u x`. -/
def collarWeightOp {Ω : Set (V (n + 1))} (hΩ : Domain Ω) {L : ℝ} (_hL : 0 < L) :
    Space Ω →L[ℂ] Space Ω :=
  mulMeasOp hΩ
    (Complex.continuous_ofReal.measurable.comp
      (((Collar.sd_cont Ω).measurable.pow_const 2).neg.div_const (16384 * L ^ 2) |>.exp))
    zero_le_one
    (fun x _ => by
      dsimp only [Function.comp_apply]
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact collarWeight_le_one Ω L x)

theorem collarWeightOp_ae {Ω : Set (V (n + 1))} (hΩ : Domain Ω) {L : ℝ} (hL : 0 < L) (u : Space Ω) :
    (collarWeightOp hΩ hL u : Func (n + 1)) =ᵐ[dx Ω] fun x => ((collarWeight Ω L x : ℝ) : ℂ) * u x :=
  mulMeasOp_ae hΩ _ zero_le_one _ u

theorem collarWeightOp_adjoint {Ω : Set (V (n + 1))} (hΩ : Domain Ω) {L : ℝ} (hL : 0 < L) :
    (collarWeightOp hΩ hL).adjoint = collarWeightOp hΩ hL :=
  mulMeasOp_adjoint_of_real hΩ
    (((Collar.sd_cont Ω).measurable.pow_const 2).neg.div_const (16384 * L ^ 2) |>.exp)
    zero_le_one _

theorem opNorm_collarWeightOp_le {Ω : Set (V (n + 1))} (hΩ : Domain Ω) {L : ℝ} (hL : 0 < L) :
    ‖collarWeightOp hΩ hL‖ ≤ 1 :=
  opNorm_mulMeasOp_le hΩ _ zero_le_one _

/-- Self-adjoint bounded collar-indicator multiplication operator `P_L u(y) = 1_{sd Ω y ≤ L} * u y`. -/
def collarIndFun (Ω : Set (V (n + 1))) (L : ℝ) (y : V (n + 1)) : ℝ :=
  ({z : V (n + 1) | sd Ω z ≤ L}).indicator (fun _ => (1 : ℝ)) y

theorem measurable_collarIndFun (Ω : Set (V (n + 1))) (L : ℝ) :
    Measurable (collarIndFun Ω L) :=
  measurable_const.indicator (isClosed_le (Collar.sd_cont Ω) continuous_const).measurableSet

def collarIndOp {Ω : Set (V (n + 1))} (hΩ : Domain Ω) (L : ℝ) :
    Space Ω →L[ℂ] Space Ω :=
  mulMeasOp hΩ
    (Complex.continuous_ofReal.measurable.comp (measurable_collarIndFun Ω L))
    zero_le_one
    (fun x _ => by
      dsimp only [Function.comp_apply, collarIndFun]
      rw [Complex.norm_real, Real.norm_eq_abs]
      by_cases hx : sd Ω x ≤ L
      · simp [indicator_of_mem (show x ∈ {z | sd Ω z ≤ L} from hx)]
      · simp [indicator_of_notMem (show x ∉ {z | sd Ω z ≤ L} from hx)])

theorem collarIndOp_ae {Ω : Set (V (n + 1))} (hΩ : Domain Ω) (L : ℝ) (u : Space Ω) :
    (collarIndOp hΩ L u : Func (n + 1)) =ᵐ[dx Ω] fun x => ((collarIndFun Ω L x : ℝ) : ℂ) * u x :=
  mulMeasOp_ae hΩ (Complex.continuous_ofReal.measurable.comp (measurable_collarIndFun Ω L)) zero_le_one _ u

theorem collarIndOp_adjoint {Ω : Set (V (n + 1))} (hΩ : Domain Ω) (L : ℝ) :
    (collarIndOp hΩ L).adjoint = collarIndOp hΩ L :=
  mulMeasOp_adjoint_of_real hΩ (measurable_collarIndFun Ω L) zero_le_one _

theorem opNorm_collarIndOp_le {Ω : Set (V (n + 1))} (hΩ : Domain Ω) (L : ℝ) :
    ‖collarIndOp hΩ L‖ ≤ 1 :=
  opNorm_mulMeasOp_le hΩ _ zero_le_one _

theorem collarIndOp_sq_integral {Ω D : Set (V (n + 1))} (hΩ : Domain Ω) (G : HeatGeom Ω D)
    {L : ℝ} (hL : 0 < L) :
    (∫ y, ‖((collarIndFun Ω L y : ℝ) : ℂ)‖ ^ 2 ∂dx Ω) ≤ G.C_col * L := by
  have := finite_dx hΩ.2.2.2.1
  let S_col : Set (V (n + 1)) := {z : V (n + 1) | sd Ω z ≤ L}
  have hS_meas : MeasurableSet S_col := (isClosed_le (Collar.sd_cont Ω) continuous_const).measurableSet
  have heq : (fun y => ‖((collarIndFun Ω L y : ℝ) : ℂ)‖ ^ 2) = S_col.indicator (fun _ => (1 : ℝ)) := by
    ext y; unfold collarIndFun
    by_cases hy : y ∈ S_col
    · simp [indicator_of_mem (show y ∈ {z | sd Ω z ≤ L} from hy), indicator_of_mem hy]
    · simp [indicator_of_notMem (show y ∉ {z | sd Ω z ≤ L} from hy), indicator_of_notMem hy]
  rw [heq, integral_indicator_const _ hS_meas, smul_eq_mul, mul_one]
  have hmeas_eq : (dx Ω).real S_col = (dx Ω).real {y : V (n + 1) | y ∈ Ω ∧ sd Ω y ≤ L} := by
    have hset : {y : V (n + 1) | y ∈ Ω ∧ sd Ω y ≤ L} = Ω ∩ S_col := rfl
    unfold Measure.real; congr 1
    unfold dx; rw [hset, Measure.restrict_apply hS_meas,
      Measure.restrict_apply (hΩ.2.2.1.measurableSet.inter hS_meas)]
    congr 1; ext y; simp [and_comm]
  rw [hmeas_eq]; exact G.hcol_vol L hL

/-- If `K x y = 0` for all `x, y ∈ Ω` with `¬ sd Ω y ≤ L`, then `collarIndOp hΩ L ∘ integralOp K = integralOp K`. -/
theorem collarIndOp_comp_integralOp_of_support {Ω : Set (V (n + 1))} (hΩ : Domain Ω)
    {L : ℝ} {K : V (n + 1) → V (n + 1) → ℂ}
    (hK_meas : Measurable (Function.uncurry K))
    {B_K : ℝ} (hBK : 0 ≤ B_K) (hK_bd : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖K x y‖ ≤ B_K)
    (hsupp : ∀ x ∈ Ω, ∀ y ∈ Ω, ¬ sd Ω y ≤ L → K x y = 0) :
    (collarIndOp hΩ L).comp (integralOp hΩ hK_meas hBK hK_bd) =
      integralOp hΩ hK_meas hBK hK_bd := by
  refine ContinuousLinearMap.ext fun u => Lp.ext ?_
  filter_upwards [collarIndOp_ae hΩ L (integralOp hΩ hK_meas hBK hK_bd u),
    integralOp_ae hΩ hK_meas hBK hK_bd u,
    ae_restrict_mem hΩ.2.2.1.measurableSet] with y hy1 hy2 hy
  rw [ContinuousLinearMap.comp_apply, hy1, hy2]
  dsimp only [collarIndFun]
  by_cases hle : sd Ω y ≤ L
  · simp [indicator_of_mem (show y ∈ {z | sd Ω z ≤ L} from hle)]
  · simp only [indicator_of_notMem (show y ∉ {z | sd Ω z ≤ L} from hle), Complex.ofReal_zero, zero_mul]
    symm
    exact integral_eq_zero_of_ae ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun x hx => by
      dsimp only; rw [hsupp x hx y hy hle, zero_mul]; rfl)

/-- Fast helper: for a bounded measurable kernel `K` on `Ω × Ω`, `x ↦ u x * pair Ω (K x) φ` is integrable
and `‖pair Ω (K x) φ‖ ≤ B * ∫ ‖φ‖`. -/
theorem norm_pair_kernel_le (hΩ : Domain Ω) {K : V d → V d → ℂ} {φ : Func d}
    (hK_meas : Measurable (Function.uncurry K)) (hφ : MemLp φ 2 (dx Ω))
    {B : ℝ} (_hB : 0 ≤ B) (hK_bd : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖K x y‖ ≤ B)
    {x : V d} (hx : x ∈ Ω) :
    Integrable (fun y => K x y * conj (φ y)) (dx Ω) ∧
    ‖pair Ω (K x) φ‖ ≤ B * ∫ y, ‖φ y‖ ∂dx Ω := by
  have := finite_dx hΩ.2.2.2.1
  have hφ_L1 : Integrable (fun y => ‖φ y‖) (dx Ω) := (hφ.integrable (by norm_num)).norm
  have hi : Integrable (fun y => K x y * conj (φ y)) (dx Ω) :=
    (hφ_L1.const_mul B).mono'
      ((measurable_slice_right hK_meas x).aestronglyMeasurable.mul hφ.star.aestronglyMeasurable)
      ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun y hy => by
        rw [norm_mul, Complex.norm_conj]
        exact mul_le_mul_of_nonneg_right (hK_bd x hx y hy) (norm_nonneg _))
  refine ⟨hi, ?_⟩
  calc ‖pair Ω (K x) φ‖
      ≤ ∫ y, ‖K x y * conj (φ y)‖ ∂dx Ω := norm_integral_le_integral_norm _
    _ ≤ ∫ y, B * ‖φ y‖ ∂dx Ω :=
        integral_mono_ae hi.norm (hφ_L1.const_mul B) ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun y hy => by
          dsimp only
          rw [norm_mul, Complex.norm_conj]
          exact mul_le_mul_of_nonneg_right (hK_bd x hx y hy) (norm_nonneg _))
    _ = B * ∫ y, ‖φ y‖ ∂dx Ω := integral_const_mul _ _

theorem integrable_mul_pair_kernel (hΩ : Domain Ω) {K : V d → V d → ℂ} {φ : Func d}
    (hK_meas : Measurable (Function.uncurry K)) (hφ : MemLp φ 2 (dx Ω))
    {B : ℝ} (hB : 0 ≤ B) (hK_bd : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖K x y‖ ≤ B) (u : Space Ω) :
    Integrable (fun x => u x * pair Ω (K x) φ) (dx Ω) := by
  have := finite_dx hΩ.2.2.2.1
  let Mφ : ℝ := ∫ y, ‖φ y‖ ∂dx Ω
  have hsm : AEStronglyMeasurable (fun x => pair Ω (K x) φ) (dx Ω) :=
    (hK_meas.aestronglyMeasurable.mul (hφ.star.aestronglyMeasurable.comp_snd (μ := dx Ω))).integral_prod_right'
  refine ((((Lp.memLp u).integrable (by norm_num)).norm).const_mul (B * Mφ)).mono'
    ((Lp.stronglyMeasurable u).aestronglyMeasurable.mul hsm)
    ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun x hx => ?_)
  rw [norm_mul]
  have hp := (norm_pair_kernel_le hΩ hK_meas hφ hB hK_bd hx).2
  calc ‖u x‖ * ‖pair Ω (K x) φ‖ ≤ ‖u x‖ * (B * Mφ) := mul_le_mul_of_nonneg_left hp (norm_nonneg _)
    _ = (B * Mφ) * ‖u x‖ := mul_comm _ _

/-- Exact spectral coefficient of an integral operator:
`coeff hS (integralOp K u) j = ∫ x, u x * pair Ω (K x) (S.φ j).f ∂dx Ω`. -/
theorem integralOp_coeff_eq (hΩ : Domain Ω) (hS : BasisFor Ω D σ S) {K : V d → V d → ℂ}
    (hK_meas : Measurable (Function.uncurry K))
    {B_K : ℝ} (hBK : 0 ≤ B_K) (hK_bd : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖K x y‖ ≤ B_K)
    (u : Space Ω) (j : ℕ) :
    coeff hS (integralOp hΩ hK_meas hBK hK_bd u) j =
      ∫ x, u x * pair Ω (K x) (S.φ j).f ∂dx Ω := by
  have := finite_dx hΩ.2.2.2.1
  rw [coeff_eq_inner, inner_pair,
    pair_congr (integralOp_ae hΩ hK_meas hBK hK_bd u) (modeVec_ae hS j)]
  unfold pair
  have hprod_int : Integrable (Function.uncurry fun y x : V d =>
      K x y * u x * conj ((S.φ j).f y)) ((dx Ω).prod (dx Ω)) := by
    have hm : AEStronglyMeasurable (Function.uncurry fun y x : V d => K x y * u x * conj ((S.φ j).f y))
        ((dx Ω).prod (dx Ω)) :=
      (((hK_meas.comp measurable_swap).aestronglyMeasurable.mul
        ((Lp.stronglyMeasurable u).aestronglyMeasurable.comp_snd (μ := dx Ω))).mul
        (((hS.1 j).1.1.1.star.aestronglyMeasurable).comp_fst (ν := dx Ω)))
    have hdom : Integrable (fun p : V d × V d => B_K * (‖(S.φ j).f p.1‖ * ‖u p.2‖)) ((dx Ω).prod (dx Ω)) :=
      (((((hS.1 j).1.1.1.integrable (by norm_num)).norm).mul_prod
        (((Lp.memLp u).integrable (by norm_num)).norm))).const_mul B_K
    refine hdom.mono' hm ?_
    have hpa : ∀ᵐ p : V d × V d ∂(dx Ω).prod (dx Ω), p.1 ∈ Ω ∧ p.2 ∈ Ω := by
      have h1 : (dx Ω).prod (dx Ω) = ((volume : Measure (V d)).prod volume).restrict (Ω ×ˢ Ω) := by
        unfold dx; rw [Measure.prod_restrict]
      rw [h1]; exact ae_restrict_mem (hΩ.2.2.1.measurableSet.prod hΩ.2.2.1.measurableSet)
    filter_upwards [hpa] with p hp
    dsimp only [Function.uncurry]
    rw [norm_mul, norm_mul, Complex.norm_conj]
    calc ‖K p.2 p.1‖ * ‖u p.2‖ * ‖(S.φ j).f p.1‖
        ≤ B_K * ‖u p.2‖ * ‖(S.φ j).f p.1‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hK_bd p.2 hp.2 p.1 hp.1) (norm_nonneg _)) (norm_nonneg _)
      _ = B_K * (‖(S.φ j).f p.1‖ * ‖u p.2‖) := by ring
  have hmul_in : (∫ y, (∫ x, K x y * u x ∂dx Ω) * conj ((S.φ j).f y) ∂dx Ω) =
      ∫ y, ∫ x, K x y * u x * conj ((S.φ j).f y) ∂dx Ω ∂dx Ω :=
    integral_congr_ae (Eventually.of_forall fun y => (integral_mul_const _ _).symm)
  rw [hmul_in, integral_integral_swap hprod_int]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only; rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y => by ring)

/-- Carathéodory joint `AEStronglyMeasurable` on `Ω × Ioc a b`: measurable in `x` for every `s ∈ Ioc a b`
and continuous in `s` on `Icc a b` for every `x ∈ Ω` implies jointly `AEStronglyMeasurable` on `(dx Ω).prod (volume.restrict (Ioc a b))`! -/
theorem aestronglyMeasurable_prod_caratheodory (hΩ : Domain Ω) {a b : ℝ} (hab : a < b)
    {f : V d → ℝ → ℂ}
    (hmeas_x : ∀ s ∈ Ioc a b, AEStronglyMeasurable (fun x => f x s) (dx Ω))
    (hcont_s : ∀ x ∈ Ω, ContinuousOn (f x) (Icc a b)) :
    AEStronglyMeasurable (Function.uncurry f) ((dx Ω).prod (volume.restrict (Ioc a b))) := by
  let μ := (dx Ω).prod (volume.restrict (Ioc a b))
  have hba : 0 < b - a := sub_pos.mpr hab
  -- Dyadic/uniform piecewise-constant step approximation on Ioc a b with N + 1 equal subintervals
  let pt : ℕ → ℕ → ℝ := fun N k => a + ((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) * (b - a)
  let seg : ℕ → ℕ → Set ℝ := fun N k =>
    Ioc (a + (k : ℝ) / ((N + 1 : ℕ) : ℝ) * (b - a)) (a + ((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) * (b - a))
  let approx : ℕ → V d × ℝ → ℂ := fun N p =>
    ∑ k ∈ Finset.range (N + 1), (seg N k).indicator (fun _ => (1 : ℂ)) p.2 * f p.1 (pt N k)
  have hpt_mem : ∀ N k, k < N + 1 → pt N k ∈ Ioc a b := fun N k hk => by
    dsimp only [pt]
    have hN : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hkle : ((k + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast hk
    have hpos : 0 < ((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) * (b - a) := by positivity
    refine ⟨by linarith, ?_⟩
    have hle1 : ((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ 1 := (div_le_one hN).mpr hkle
    nlinarith
  have happrox_asm : ∀ N, AEStronglyMeasurable (approx N) μ := fun N => by
    refine Finset.aestronglyMeasurable_fun_sum _ fun k hk => ?_
    have hk_lt : k < N + 1 := Finset.mem_range.mp hk
    have h1 : AEStronglyMeasurable (fun p : V d × ℝ => (seg N k).indicator (fun _ => (1 : ℂ)) p.2) μ :=
      (measurable_const.indicator measurableSet_Ioc).comp measurable_snd |>.aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun p : V d × ℝ => f p.1 (pt N k)) μ :=
      (hmeas_x (pt N k) (hpt_mem N k hk_lt)).comp_fst (ν := volume.restrict (Ioc a b))
    exact h1.mul h2
  refine aestronglyMeasurable_of_tendsto_ae atTop happrox_asm ?_
  have hpa : ∀ᵐ p : V d × ℝ ∂μ, p.1 ∈ Ω ∧ p.2 ∈ Ioc a b := by
    have h1 : μ = ((volume : Measure (V d)).prod volume).restrict (Ω ×ˢ Ioc a b) := by
      dsimp only [μ]; unfold dx; rw [Measure.prod_restrict]
    rw [h1]; exact ae_restrict_mem (hΩ.2.2.1.measurableSet.prod measurableSet_Ioc)
  filter_upwards [hpa] with p hp
  have hcont_at : ContinuousWithinAt (f p.1) (Icc a b) p.2 :=
    hcont_s p.1 hp.1 p.2 ⟨hp.2.1.le, hp.2.2⟩
  -- For each N, find the unique k < N + 1 with p.2 ∈ seg N k, so approx N p = f p.1 (pt N k) and |pt N k - p.2| ≤ (b - a)/(N + 1)
  have hstep : ∀ N : ℕ, ∃ k < N + 1, approx N p = f p.1 (pt N k) ∧ |pt N k - p.2| ≤ (b - a) / ((N + 1 : ℕ) : ℝ) := by
    intro N
    have hN : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    let u : ℝ := (p.2 - a) / (b - a) * ((N + 1 : ℕ) : ℝ)
    have hu_pos : 0 < u := by dsimp only [u]; have := sub_pos.mpr hp.2.1; positivity
    have hu_le : u ≤ ((N + 1 : ℕ) : ℝ) := by
      dsimp only [u]
      have h1 : (p.2 - a) / (b - a) ≤ 1 := (div_le_one hba).mpr (by linarith [hp.2.2])
      nlinarith
    let k : ℕ := Nat.ceil u - 1
    have hceil_pos : 1 ≤ Nat.ceil u := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hu_pos).ne'
    have hceil_le : Nat.ceil u ≤ N + 1 := Nat.ceil_le.mpr hu_le
    have hk_lt : k < N + 1 := by omega
    have hk1_eq : k + 1 = Nat.ceil u := by omega
    have hlt_u : (k : ℝ) < u := by
      have h1 : (k : ℝ) < (Nat.ceil u : ℝ) := by exact_mod_cast (show k < Nat.ceil u by omega)
      have h2 : ¬ (u ≤ (k : ℝ)) := fun hle => by
        have := Nat.ceil_le.mpr hle; omega
      exact lt_of_not_ge h2
    have hu_lek1 : u ≤ ((k + 1 : ℕ) : ℝ) := by rw [hk1_eq]; exact Nat.le_ceil u
    have hmem_k : p.2 ∈ seg N k := by
      dsimp only [seg]
      constructor
      · have h1 : (k : ℝ) / ((N + 1 : ℕ) : ℝ) < (p.2 - a) / (b - a) := by
          rw [div_lt_iff₀ hN]; dsimp only [u] at hlt_u; linarith
        have h2 := (lt_div_iff₀ hba).mp h1
        linarith
      · have h1 : (p.2 - a) / (b - a) ≤ ((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) := by
          rw [le_div_iff₀ hN]; dsimp only [u] at hu_lek1; linarith
        have h2 := (div_le_iff₀ hba).mp h1
        linarith
    have hdisj : ∀ j ∈ Finset.range (N + 1), j ≠ k → p.2 ∉ seg N j := fun j _ hjk hmj => by
      dsimp only [seg] at hmem_k hmj
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · have h1 : ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show j + 1 ≤ k by omega)
        have h2 : ((j + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) * (b - a) ≤ (k : ℝ) / ((N + 1 : ℕ) : ℝ) * (b - a) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 hN.le) hba.le
        linarith [hmj.2, hmem_k.1]
      · have h1 : ((k + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show k + 1 ≤ j by omega)
        have h2 : ((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) * (b - a) ≤ (j : ℝ) / ((N + 1 : ℕ) : ℝ) * (b - a) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 hN.le) hba.le
        linarith [hmem_k.2, hmj.1]
    refine ⟨k, hk_lt, ?_, ?_⟩
    · dsimp only [approx]
      rw [Finset.sum_eq_single k (fun j hj hjk => by simp [indicator_of_notMem (hdisj j hj hjk)])
        (fun hnot => False.elim (hnot (Finset.mem_range.mpr hk_lt)))]
      simp [indicator_of_mem hmem_k]
    · have hlo : a + (k : ℝ) / ((N + 1 : ℕ) : ℝ) * (b - a) < p.2 := hmem_k.1
      have hhi : p.2 ≤ pt N k := hmem_k.2
      rw [abs_of_nonneg (by linarith)]
      have hdiff : pt N k - (a + (k : ℝ) / ((N + 1 : ℕ) : ℝ) * (b - a)) = (b - a) / ((N + 1 : ℕ) : ℝ) := by
        dsimp only [pt]; push_cast; field_simp [hN.ne']; ring
      linarith
  let qseq : ℕ → ℝ := fun N => pt N (Classical.choose (hstep N))
  have hq_mem : ∀ N, qseq N ∈ Icc a b := fun N => by
    have h := hpt_mem N (Classical.choose (hstep N)) (Classical.choose_spec (hstep N)).1
    exact ⟨h.1.le, h.2⟩
  have hq_eq : ∀ N, approx N p = f p.1 (qseq N) := fun N => (Classical.choose_spec (hstep N)).2.1
  have hq_tend : Tendsto qseq atTop (𝓝[Icc a b] p.2) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall hq_mem⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((b - a) / ε)
    refine ⟨N₀, fun N hN => ?_⟩
    rw [Real.dist_eq]
    have hbd := (Classical.choose_spec (hstep N)).2.2
    have h1 : (b - a) / ((N + 1 : ℕ) : ℝ) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have hN1 : (b - a) / ε < ((N + 1 : ℕ) : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast (show N₀ ≤ N + 1 by omega))
      have := (div_lt_iff₀ hε).mp hN1
      linarith
    exact hbd.trans_lt h1
  simp_rw [hq_eq]
  exact hcont_at.tendsto.comp hq_tend

/-- Explicit uniform bound on `heatParamBase G α' 1 x y` over `Ω × Ω`. -/
theorem norm_heatParamBase_one_le {Ω D : Set (V (n + 1))} (hΩ : Domain Ω) (G : HeatGeom Ω D)
    {α' : ℂ} (hα : 0 < α'.re) {x y : V (n + 1)} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    ‖heatParamBase G α' 1 x y‖ ≤ 2 * (4 * Real.pi * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2) := by
  have h1 := norm_heatParamBase_le_gauss hΩ G hα zero_lt_one hx hy
  rw [one_mul] at h1
  have hexp : Real.exp (-(‖y - x‖ ^ 2) / (100 * 1 * gaussLen α' ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by have := gaussLen_pos hα; positivity))
  exact h1.trans (mul_le_of_le_one_right (by positivity) hexp)

/-! ## Section 2: Unified Operator Duhamel Decomposition (`exists_heatParam_duhamel_decomp`) -/

/-- **Unified Operator Duhamel Decomposition on `Space Ω`**:
for ALL `α' : ℂ` with `0 < α'.re` and `gaussLen α' ≤ G.r₁ / 8`:
`E_base - E_lw ∘ W_L - cHeatOp α' = D_cut + (D_lift₁ + D_lift₂) ∘ W_L`,
with HS bounds on `E_lw, D_cut, D_lift₂` AND the Bochner representation
`D_lift₁ u = ∫ s in Ioc 0 (1/2), cHeatOp ((1 - s) α') (R_s s u)` where `P_L ∘ R_s s = R_s s`
and `‖R_s s‖ ≤ C_d * (√s)⁻¹ * ρ^{d/2 + 3} * L`! -/
theorem exists_heatParam_duhamel_decomp {Ω D : Set (V (n + 1))} {S : Spectrum (n + 1)}
    (hΩ : Domain Ω) (hD : Partition Ω D) (hS : BasisFor Ω D 0 S) (G : HeatGeom Ω D) :
    ∃ C_d : ℝ, 0 < C_d ∧
      ∀ {α' : ℂ} (hα : 0 < α'.re) (hL : gaussLen α' ≤ G.r₁ / 8),
      let ρ : ℝ := ‖α'‖ / α'.re
      let L : ℝ := gaussLen α'
      let W_L := collarWeightOp hΩ (gaussLen_pos hα)
      let P_L := collarIndOp hΩ L
      let B_b : ℝ := 2 * (4 * Real.pi * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2)
      let E_base := integralOp hΩ (continuous_heatParamBase_uncurry hΩ hD G α' 1).measurable
        (by positivity : 0 ≤ B_b) (fun _ hx _ hy => norm_heatParamBase_one_le hΩ G hα hx hy)
      ∃ (E_lw D_cut D_lift₁ D_lift₂ : Space Ω →L[ℂ] Space Ω)
        (R_s : ℝ → (Space Ω →L[ℂ] Space Ω)),
        E_base - E_lw.comp W_L - cHeatOp hS α' hα.le =
          D_cut + (D_lift₁ + D_lift₂).comp W_L ∧
        IsHS hS E_lw ∧
        hsNorm hS E_lw ≤ C_d * ρ ^ (((n + 1 : ℕ) : ℝ) / 4 + 3) * L ^ (3 / 2 : ℝ) *
          ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4) ∧
        IsHS hS D_cut ∧
        hsNorm hS D_cut ≤ C_d * ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * L ^ 4 ∧
        IsHS hS D_lift₂ ∧
        hsNorm hS D_lift₂ ≤ C_d * ρ ^ (((n + 1 : ℕ) : ℝ) / 4 + 3) * L ^ (3 / 2 : ℝ) *
          ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4) ∧
        (∀ s ∈ Ioc (0 : ℝ) (1 / 2),
          ‖R_s s‖ ≤ C_d * (Real.sqrt s)⁻¹ * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * L ∧
          P_L.comp (R_s s) = R_s s) ∧
        (∀ u : Space Ω,
          IntegrableOn (fun s =>
            if hs : s ∈ Ioc (0 : ℝ) (1 / 2) then
              cHeatOp hS (((1 - s : ℝ) : ℂ) * α')
                (by rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
                    exact mul_nonneg (by linarith [hs.2]) hα.le) (R_s s u)
            else 0) (Ioc 0 (1 / 2)) ∧
          D_lift₁ u = ∫ s in Ioc (0 : ℝ) (1 / 2),
            if hs : s ∈ Ioc (0 : ℝ) (1 / 2) then
              cHeatOp hS (((1 - s : ℝ) : ℂ) * α')
                (by rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
                    exact mul_nonneg (by linarith [hs.2]) hα.le) (R_s s u)
            else 0) := by
  have := finite_dx hΩ.2.2.2.1
  obtain ⟨C_cut_op, hCcut_pos, hcut_all⟩ := exists_heatParamResCut_op_hs_bound hΩ hD hS G
  obtain ⟨C_op, hCop_pos, hlw_all⟩ := exists_heatParamLiftW_and_resW_op_hs_bounds hΩ hD hS G
  obtain ⟨C_pt, hCpt_pos, hpt_all⟩ := exists_heatParamLift_and_res_pointwise_bound hΩ G
  obtain ⟨C_cut_pt, _, hcut_pt⟩ := exists_heatParamResCut_bound hΩ G
  let C_d : ℝ := max C_cut_op C_op
  have hCd_pos : 0 < C_d := lt_of_lt_of_le hCcut_pos (le_max_left _ _)
  refine ⟨C_d, hCd_pos, fun {α'} hα hL => ?_⟩
  intro ρ L W_L P_L B_b E_base
  have hα0 : α' ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hα; linarith
  have hαn : 0 < ‖α'‖ := norm_pos_iff.mpr hα0
  have hL_pos : 0 < L := gaussLen_pos hα
  have hρ_pos : 0 < ρ := div_pos hαn hα
  -- Extract R_cut s and R_lw s for every s ∈ Ioc 0 1, and E_lw at s = 1
  have hcut_ex := fun s (hs : s ∈ Ioc (0 : ℝ) 1) => hcut_all hα hL hs.1 hs.2
  have hlw_ex := fun s (hs : s ∈ Ioc (0 : ℝ) 1) => hlw_all hα hL hs.1 hs.2
  let R_cut : ℝ → (Space Ω →L[ℂ] Space Ω) := fun s =>
    if hs : s ∈ Ioc (0 : ℝ) 1 then
      integralOp hΩ (measurable_heatParamResCut_uncurry hΩ hD G α' s)
        (Classical.choose (Classical.choose_spec (hcut_ex s hs)))
        (Classical.choose (Classical.choose_spec (Classical.choose_spec (hcut_ex s hs))))
    else 0
  let R_lw : ℝ → (Space Ω →L[ℂ] Space Ω) := fun s =>
    if hs : s ∈ Ioc (0 : ℝ) 1 then
      let h1 := hlw_ex s hs
      let h2 := Classical.choose_spec h1
      let h3 := Classical.choose_spec h2
      let h4 := Classical.choose_spec h3
      let h5 := Classical.choose_spec h4
      let h6 := Classical.choose_spec h5
      integralOp hΩ (measurable_heatParamResLiftW_uncurry hΩ hD G hα hL hs.1 hs.2)
        (Classical.choose h4) (Classical.choose h6)
    else 0
  let E_lw : Space Ω →L[ℂ] Space Ω :=
    let h1 := hlw_ex 1 ⟨zero_lt_one, le_rfl⟩
    let h2 := Classical.choose_spec h1
    let h3 := Classical.choose_spec h2
    let h4 := Classical.choose_spec h3
    let h5 := Classical.choose_spec h4
    integralOp hΩ (measurable_heatParamLiftW_uncurry hΩ hD G hα hL zero_lt_one le_rfl)
      (Classical.choose h3) (Classical.choose h5)
  -- Clean bound extractors for R_cut, R_lw, E_lw!
  have hRcut_props : ∀ s ∈ Ioc (0 : ℝ) 1,
      ‖R_cut s‖ ≤ C_cut_op * ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * L ^ 4 ∧
      IsHS hS (R_cut s) ∧
      hsNorm hS (R_cut s) ≤ C_cut_op * ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * L ^ 4 ∧
      (∀ u j, coeff hS (R_cut s u) j = ∫ x, u x * pair Ω (heatParamResCut G α' s x) (S.φ j).f ∂dx Ω) := by
    intro s hs
    have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hcut_ex s hs)))
    have hEq : R_cut s = integralOp hΩ (measurable_heatParamResCut_uncurry hΩ hD G α' s)
        (Classical.choose (Classical.choose_spec (hcut_ex s hs)))
        (Classical.choose (Classical.choose_spec (Classical.choose_spec (hcut_ex s hs)))) := by
      dsimp only [R_cut]; simp only [hs, ↓reduceDIte]
    refine ⟨by rw [hEq]; exact hspec.1, by rw [hEq]; exact hspec.2.1, by rw [hEq]; exact hspec.2.2,
      fun u j => by rw [hEq]; exact integralOp_coeff_eq hΩ hS _ _ _ u j⟩
  have hRlw_props : ∀ s ∈ Ioc (0 : ℝ) 1,
      ‖R_lw s‖ ≤ C_op * (Real.sqrt s)⁻¹ * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * L ∧
      P_L.comp (R_lw s) = R_lw s ∧
      ((1 / 2 : ℝ) ≤ s →
        IsHS hS (R_lw s) ∧
        hsNorm hS (R_lw s) ≤ C_op * ρ ^ (((n + 1 : ℕ) : ℝ) / 4 + 3) * L ^ (3 / 2 : ℝ) *
          ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4)) ∧
      (∀ u j, coeff hS (R_lw s u) j = ∫ x, u x * pair Ω (heatParamResLiftW G α' s x) (S.φ j).f ∂dx Ω) := by
    intro s hs
    have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hlw_ex s hs))))))
    have hEq : R_lw s = integralOp hΩ (measurable_heatParamResLiftW_uncurry hΩ hD G hα hL hs.1 hs.2)
        (Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hlw_ex s hs)))))
        (Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
          (Classical.choose_spec (Classical.choose_spec (hlw_ex s hs))))))) := by
      dsimp only [R_lw]; simp only [hs, ↓reduceDIte]
    refine ⟨by rw [hEq]; exact hspec.1, ?_, fun hs_half => by rw [hEq]; exact hspec.2.1 hs_half,
      fun u j => by rw [hEq]; exact integralOp_coeff_eq hΩ hS _ _ _ u j⟩
    rw [hEq]
    refine collarIndOp_comp_integralOp_of_support hΩ _ _ _ fun x _ y hy hnot => ?_
    have hnot_s : ¬ sd Ω y ≤ Real.sqrt s * L := fun hle =>
      hnot (hle.trans (mul_le_of_le_one_left hL_pos.le (Real.sqrt_le_one.mpr hs.2)))
    have hz := (heatParamLift_and_res_eq_zero_of_lt hΩ hD G hα hL hs.1 hs.2 (x := x) hy (not_le.mp hnot_s)).2
    unfold heatParamResLiftW; rw [hz, zero_div]
  have hElw_props : IsHS hS E_lw ∧
      hsNorm hS E_lw ≤ C_op * ρ ^ (((n + 1 : ℕ) : ℝ) / 4 + 3) * L ^ (3 / 2 : ℝ) *
        ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4) ∧
      (∀ u j, coeff hS (E_lw u) j = ∫ x, u x * pair Ω (heatParamLiftW G α' 1 x) (S.φ j).f ∂dx Ω) := by
    have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hlw_ex 1 ⟨zero_lt_one, le_rfl⟩))))))
    exact ⟨(hspec.2.2 rfl).1, (hspec.2.2 rfl).2, fun u j => integralOp_coeff_eq hΩ hS _ _ _ u j⟩
  -- Define integrands F_cut and F_lift on Ioc 0 1
  have h1s_re : ∀ {s : ℝ}, s ∈ Ioc (0 : ℝ) 1 → 0 ≤ (((1 - s : ℝ) : ℂ) * α').re := fun hs => by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (by linarith [hs.2]) hα.le
  let F_cut : ℝ → (Space Ω →L[ℂ] Space Ω) := fun s =>
    if hs : s ∈ Ioc (0 : ℝ) 1 then (cHeatOp hS (((1 - s : ℝ) : ℂ) * α') (h1s_re hs)).comp (R_cut s) else 0
  let F_lift : ℝ → (Space Ω →L[ℂ] Space Ω) := fun s =>
    if hs : s ∈ Ioc (0 : ℝ) 1 then (cHeatOp hS (((1 - s : ℝ) : ℂ) * α') (h1s_re hs)).comp (R_lw s) else 0
  -- Weak coordinate continuity on Ioc 0 1 → AEStronglyMeasurable of F_cut · u and F_lift · u!
  have hFcut_asm : ∀ u : Space Ω, AEStronglyMeasurable (fun s => F_cut s u) (volume.restrict (Ioc 0 1)) := by
    intro u
    refine aestronglyMeasurable_space_of_coeff hS fun j => ?_
    have hφ_L1 : Integrable (fun y => ‖(S.φ j).f y‖) (dx Ω) := (((hS.1 j).1.1.1.integrable (by norm_num)).norm)
    let Mφ : ℝ := ∫ y, ‖(S.φ j).f y‖ ∂dx Ω
    have hMφ_nn : 0 ≤ Mφ := integral_nonneg fun _ => norm_nonneg _
    let B_cut : ℝ := C_cut_pt * ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * L ^ 4
    have hBcut_nn : 0 ≤ B_cut := by dsimp only [B_cut]; positivity
    have hint_cont : ContinuousOn (fun s => ∫ x, u x * pair Ω (heatParamResCut G α' s x) (S.φ j).f ∂dx Ω) (Ioc 0 1) := by
      refine continuousOn_of_dominated (bound := fun x => (B_cut * Mφ) * ‖u x‖) ?_ ?_
        ((((Lp.memLp u).integrable (by norm_num)).norm).const_mul (B_cut * Mφ)) ?_
      · intro s hs
        have hmeas := measurable_heatParamResCut_uncurry hΩ hD G α' s
        have hsm : AEStronglyMeasurable (fun x => pair Ω (heatParamResCut G α' s x) (S.φ j).f) (dx Ω) := by
          have hp : AEStronglyMeasurable (fun p : V (n + 1) × V (n + 1) =>
              heatParamResCut G α' s p.1 p.2 * conj ((S.φ j).f p.2)) ((dx Ω).prod (dx Ω)) :=
            hmeas.aestronglyMeasurable.mul (((hS.1 j).1.1.1.star.aestronglyMeasurable).comp_snd (μ := dx Ω))
          exact hp.integral_prod_right'
        exact (Lp.stronglyMeasurable u).aestronglyMeasurable.mul hsm
      · intro s hs
        filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with x hx
        rw [norm_mul]
        have hpair : ‖pair Ω (heatParamResCut G α' s x) (S.φ j).f‖ ≤ B_cut * Mφ :=
          (norm_pair_kernel_le hΩ (measurable_heatParamResCut_uncurry hΩ hD G α' s) (hS.1 j).1.1.1 hBcut_nn
            (fun x' hx' y' hy' => hcut_pt hα hL hs.1 hs.2 x' hx' y' hy') hx).2
        calc ‖u x‖ * ‖pair Ω (heatParamResCut G α' s x) (S.φ j).f‖ ≤ ‖u x‖ * (B_cut * Mφ) :=
              mul_le_mul_of_nonneg_left hpair (norm_nonneg _)
          _ = (B_cut * Mφ) * ‖u x‖ := mul_comm _ _
      · filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with x hx
        exact continuousOn_const.mul (continuousOn_pair_heatParamRes hΩ hD hS G hα hL hx j).2
    have hce_cont : ContinuousOn (fun s : ℝ => cHeatMul S (((1 - s : ℝ) : ℂ) * α') j) (Ioc 0 1) := by
      unfold cHeatMul; fun_prop
    refine (hce_cont.mul hint_cont).aestronglyMeasurable measurableSet_Ioc |>.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    simp only [F_cut, hs, ↓reduceDIte, ContinuousLinearMap.comp_apply, coeff_cHeatOp,
      (hRcut_props s hs).2.2.2 u j, Pi.mul_apply]
  have hFlift_asm : ∀ u : Space Ω, AEStronglyMeasurable (fun s => F_lift s u) (volume.restrict (Ioc 0 1)) := by
    intro u
    refine aestronglyMeasurable_space_of_coeff hS fun j => ?_
    have hφ_L1 : Integrable (fun y => ‖(S.φ j).f y‖) (dx Ω) := (((hS.1 j).1.1.1.integrable (by norm_num)).norm)
    let Mφ : ℝ := ∫ y, ‖(S.φ j).f y‖ ∂dx Ω
    have hMφ_nn : 0 ≤ Mφ := integral_nonneg fun _ => norm_nonneg _
    have hint_cont : ContinuousOn (fun s => ∫ x, u x * pair Ω (heatParamResLiftW G α' s x) (S.φ j).f ∂dx Ω) (Ioc 0 1) := by
      intro s₀ hs₀
      have hs2_pos : 0 < s₀ / 2 := half_pos hs₀.1
      let B_lw : ℝ := C_pt * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * L ^ 4 +
        C_pt * (Real.sqrt (s₀ / 2))⁻¹ * ρ ^ 3 * L * (4 * Real.pi * ((s₀ / 2) * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2)
      have hBlw_nn : 0 ≤ B_lw := by dsimp only [B_lw]; positivity
      have hpt_lw : ∀ s ∈ Icc (s₀ / 2) 1, ∀ x ∈ Ω, ∀ y ∈ Ω, ‖heatParamResLiftW G α' s x y‖ ≤ B_lw := fun s hs x hx y hy => by
        have hs_pos : 0 < s := lt_of_lt_of_le hs2_pos hs.1
        unfold heatParamResLiftW
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (collarWeight_pos Ω L x).le]
        by_cases hsdy : sd Ω y ≤ Real.sqrt s * L
        · refine (hpt_all hα hL hs_pos hs.2 x hx y hy hsdy).2.trans ?_
          have hsq_le : (Real.sqrt s)⁻¹ ≤ (Real.sqrt (s₀ / 2))⁻¹ :=
            inv_anti₀ (Real.sqrt_pos.mpr hs2_pos) (Real.sqrt_le_sqrt hs.1)
          have hpre_le : (4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) ≤
              (4 * Real.pi * ((s₀ / 2) * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) :=
            Real.rpow_le_rpow_of_nonpos (by positivity)
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs.1 hαn.le) (by positivity))
              (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) zero_le_two)
          have hexp : Real.exp (-(‖y - x‖ ^ 2) / (96 * s * L ^ 2)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
          have h2 : C_pt * (Real.sqrt s)⁻¹ * ρ ^ 3 * L *
              ((4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
                Real.exp (-(‖y - x‖ ^ 2) / (96 * s * L ^ 2))) ≤
              C_pt * (Real.sqrt (s₀ / 2))⁻¹ * ρ ^ 3 * L *
                (4 * Real.pi * ((s₀ / 2) * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) := by
            have ha : C_pt * (Real.sqrt s)⁻¹ * ρ ^ 3 * L ≤ C_pt * (Real.sqrt (s₀ / 2))⁻¹ * ρ ^ 3 * L :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le hCpt_pos.le) (by positivity)) hL_pos.le
            have hb : (4 * Real.pi * (s * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
                Real.exp (-(‖y - x‖ ^ 2) / (96 * s * L ^ 2)) ≤
                (4 * Real.pi * ((s₀ / 2) * ‖α'‖)) ^ (-((n + 1 : ℕ) : ℝ) / 2) :=
              (mul_le_of_le_one_right (by positivity) hexp).trans hpre_le
            exact mul_le_mul ha hb (by positivity) (by positivity)
          dsimp only [B_lw]; linarith
        · have hz := (heatParamLift_and_res_eq_zero_of_lt hΩ hD G hα hL hs_pos hs.2 (x := x) hy (not_le.mp hsdy)).2
          rw [hz, norm_zero, zero_div]; exact hBlw_nn
      have hicc : ContinuousOn (fun s => ∫ x, u x * pair Ω (heatParamResLiftW G α' s x) (S.φ j).f ∂dx Ω) (Icc (s₀ / 2) 1) := by
        refine continuousOn_of_dominated (bound := fun x => (B_lw * Mφ) * ‖u x‖) ?_ ?_
          ((((Lp.memLp u).integrable (by norm_num)).norm).const_mul (B_lw * Mφ)) ?_
        · intro s hs
          have hmeas := measurable_heatParamResLiftW_uncurry hΩ hD G hα hL (lt_of_lt_of_le hs2_pos hs.1) hs.2
          have hp : AEStronglyMeasurable (fun p : V (n + 1) × V (n + 1) =>
              heatParamResLiftW G α' s p.1 p.2 * conj ((S.φ j).f p.2)) ((dx Ω).prod (dx Ω)) :=
            hmeas.aestronglyMeasurable.mul (((hS.1 j).1.1.1.star.aestronglyMeasurable).comp_snd (μ := dx Ω))
          exact (Lp.stronglyMeasurable u).aestronglyMeasurable.mul hp.integral_prod_right'
        · intro s hs
          filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with x hx
          rw [norm_mul]
          have hpair : ‖pair Ω (heatParamResLiftW G α' s x) (S.φ j).f‖ ≤ B_lw * Mφ :=
            (norm_pair_kernel_le hΩ (measurable_heatParamResLiftW_uncurry hΩ hD G hα hL (lt_of_lt_of_le hs2_pos hs.1) hs.2)
              (hS.1 j).1.1.1 hBlw_nn (hpt_lw s hs) hx).2
          calc ‖u x‖ * ‖pair Ω (heatParamResLiftW G α' s x) (S.φ j).f‖ ≤ ‖u x‖ * (B_lw * Mφ) :=
                mul_le_mul_of_nonneg_left hpair (norm_nonneg _)
            _ = (B_lw * Mφ) * ‖u x‖ := mul_comm _ _
        · filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with x hx
          have hpair_eq : EqOn (fun s => pair Ω (heatParamResLiftW G α' s x) (S.φ j).f)
              (fun s => ((collarWeight Ω L x : ℝ) : ℂ)⁻¹ *
                (pair Ω (heatParamRes G α' s x) (S.φ j).f - pair Ω (heatParamResCut G α' s x) (S.φ j).f)) (Icc (s₀ / 2) 1) := by
            intro s hs
            have hs_pos : 0 < s := lt_of_lt_of_le hs2_pos hs.1
            have hcw : ((collarWeight Ω L x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (collarWeight_pos Ω L x).ne'
            have hcut_int := (norm_pair_kernel_le hΩ (measurable_heatParamResCut_uncurry hΩ hD G α' s)
              (hS.1 j).1.1.1 (by positivity : 0 ≤ C_cut_pt * ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * L ^ 4)
              (fun x' hx' y' hy' => hcut_pt hα hL hs_pos hs.2 x' hx' y' hy') hx).1
            have hlw_int := (norm_pair_kernel_le hΩ (measurable_heatParamResLiftW_uncurry hΩ hD G hα hL hs_pos hs.2)
              (hS.1 j).1.1.1 hBlw_nn (hpt_lw s hs) hx).1
            have hres_split : pair Ω (heatParamRes G α' s x) (S.φ j).f =
                pair Ω (heatParamResCut G α' s x) (S.φ j).f +
                ((collarWeight Ω L x : ℝ) : ℂ) * pair Ω (heatParamResLiftW G α' s x) (S.φ j).f := by
              unfold pair
              rw [← integral_const_mul, ← integral_add hcut_int (hlw_int.const_mul _)]
              refine integral_congr_ae (Eventually.of_forall fun y => ?_)
              dsimp only
              have hdec := heatParamRes_eq_add hΩ hD G hα hL hs_pos hs.2 x y
              rw [hdec]; unfold heatParamResLiftW; dsimp only [L] at hcw ⊢; field_simp [hcw]
            dsimp only; rw [hres_split]; field_simp [hcw]; ring
          have hsub_c : ContinuousOn (fun s => pair Ω (heatParamRes G α' s x) (S.φ j).f -
              pair Ω (heatParamResCut G α' s x) (S.φ j).f) (Icc (s₀ / 2) 1) :=
            ((continuousOn_pair_heatParamRes hΩ hD hS G hα hL hx j).1.sub
              (continuousOn_pair_heatParamRes hΩ hD hS G hα hL hx j).2).mono (t := Icc (s₀ / 2) 1)
                fun r hr => ⟨lt_of_lt_of_le hs2_pos hr.1, hr.2⟩
          exact continuousOn_const.mul
            (((continuousOn_const (c := ((collarWeight Ω L x : ℝ) : ℂ)⁻¹)).mul hsub_c).congr hpair_eq)
      have hnhds : Icc (s₀ / 2) 1 ∈ 𝓝[Ioc (0 : ℝ) 1] s₀ :=
        mem_nhdsWithin.mpr ⟨Ioi (s₀ / 2), isOpen_Ioi, show s₀ / 2 < s₀ by linarith [hs₀.1], fun r hr => ⟨hr.1.le, hr.2.2⟩⟩
      exact (hicc s₀ ⟨by linarith [hs₀.1], hs₀.2⟩).mono_of_mem_nhdsWithin hnhds
    have hce_cont : ContinuousOn (fun s : ℝ => cHeatMul S (((1 - s : ℝ) : ℂ) * α') j) (Ioc 0 1) := by
      unfold cHeatMul; fun_prop
    refine (hce_cont.mul hint_cont).aestronglyMeasurable measurableSet_Ioc |>.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    simp only [F_lift, hs, ↓reduceDIte, ContinuousLinearMap.comp_apply, coeff_cHeatOp,
      (hRlw_props s hs).2.2.2 u j, Pi.mul_apply]
  -- Bochner integrability of F_cut · u on Ioc 0 1 and F_lift · u on Ioc 0 1, Ioc 0 (1/2), Ioc (1/2) 1!
  let M_cut : ℝ := C_cut_op * ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * L ^ 4
  let M_lw : ℝ := C_op * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * L
  have hMcut_nn : 0 ≤ M_cut := by dsimp only [M_cut]; positivity
  have hMlw_nn : 0 ≤ M_lw := by dsimp only [M_lw]; positivity
  have hFcut_norm : ∀ s ∈ Ioc (0 : ℝ) 1, ‖F_cut s‖ ≤ M_cut := fun s hs => by
    simp only [F_cut, hs, ↓reduceDIte]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (opNorm_cHeatOp_le hS (h1s_re hs)) (hRcut_props s hs).1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hFlift_norm : ∀ s ∈ Ioc (0 : ℝ) 1, ‖F_lift s‖ ≤ M_lw * (Real.sqrt s)⁻¹ := fun s hs => by
    simp only [F_lift, hs, ↓reduceDIte]
    have h1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (opNorm_cHeatOp_le hS (h1s_re hs)) (hRlw_props s hs).1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    exact h1.trans_eq (by dsimp only [M_lw]; ring)
  have hFcut_int : ∀ u : Space Ω, IntegrableOn (fun s => F_cut s u) (Ioc 0 1) := fun u =>
    (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := M_cut * ‖u‖)).mono' (hFcut_asm u)
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs =>
        ((F_cut s).le_opNorm u).trans (mul_le_mul_of_nonneg_right (hFcut_norm s hs) (norm_nonneg u)))
  have hFlift_int : ∀ u : Space Ω, IntegrableOn (fun s => F_lift s u) (Ioc 0 1) := fun u =>
    ((integrableOn_inv_sqrt_Ioc zero_le_one).const_mul (M_lw * ‖u‖)).mono' (hFlift_asm u)
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs =>
        ((F_lift s).le_opNorm u).trans ((mul_le_mul_of_nonneg_right (hFlift_norm s hs) (norm_nonneg u)).trans_eq (by ring)))
  have hFlift_int1 : ∀ u : Space Ω, IntegrableOn (fun s => F_lift s u) (Ioc 0 (1 / 2)) := fun u =>
    (hFlift_int u).mono_set (Ioc_subset_Ioc_right (by norm_num))
  have hFlift_int2 : ∀ u : Space Ω, IntegrableOn (fun s => F_lift s u) (Ioc (1 / 2) 1) := fun u =>
    (hFlift_int u).mono_set (Ioc_subset_Ioc_left (by norm_num))
  -- Construct the three bounded linear operators D_cut, D_lift₁, D_lift₂!
  let D_cut_lin : Space Ω →ₗ[ℂ] Space Ω :=
    { toFun := fun u => ∫ s in Ioc (0 : ℝ) 1, F_cut s u
      map_add' := fun u v => by
        simp_rw [map_add]; exact integral_add (hFcut_int u) (hFcut_int v)
      map_smul' := fun c u => by
        simp_rw [map_smul, RingHom.id_apply]; exact integral_smul c _ }
  let D_cut : Space Ω →L[ℂ] Space Ω := D_cut_lin.mkContinuous M_cut fun u => by
    change ‖∫ s in Ioc (0 : ℝ) 1, F_cut s u‖ ≤ M_cut * ‖u‖
    calc ‖∫ s in Ioc (0 : ℝ) 1, F_cut s u‖
        ≤ ∫ s in Ioc (0 : ℝ) 1, ‖F_cut s u‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _s in Ioc (0 : ℝ) 1, M_cut * ‖u‖ :=
          integral_mono_ae (hFcut_int u).norm (integrableOn_const (hs := measure_Ioc_lt_top.ne))
            ((ae_restrict_mem measurableSet_Ioc).mono fun s hs =>
              ((F_cut s).le_opNorm u).trans (mul_le_mul_of_nonneg_right (hFcut_norm s hs) (norm_nonneg u)))
      _ = M_cut * ‖u‖ := by simp
  let D_lift₁_lin : Space Ω →ₗ[ℂ] Space Ω :=
    { toFun := fun u => ∫ s in Ioc (0 : ℝ) (1 / 2), F_lift s u
      map_add' := fun u v => by
        simp_rw [map_add]; exact integral_add (hFlift_int1 u) (hFlift_int1 v)
      map_smul' := fun c u => by
        simp_rw [map_smul, RingHom.id_apply]; exact integral_smul c _ }
  let D_lift₁ : Space Ω →L[ℂ] Space Ω := D_lift₁_lin.mkContinuous (M_lw * Real.sqrt 2) fun u => by
    change ‖∫ s in Ioc (0 : ℝ) (1 / 2), F_lift s u‖ ≤ M_lw * Real.sqrt 2 * ‖u‖
    calc ‖∫ s in Ioc (0 : ℝ) (1 / 2), F_lift s u‖
        ≤ ∫ s in Ioc (0 : ℝ) (1 / 2), ‖F_lift s u‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ s in Ioc (0 : ℝ) (1 / 2), (M_lw * ‖u‖) * (Real.sqrt s)⁻¹ :=
          integral_mono_ae (hFlift_int1 u).norm ((integrableOn_inv_sqrt_Ioc (by norm_num)).const_mul (M_lw * ‖u‖))
            ((ae_restrict_mem measurableSet_Ioc).mono fun s hs =>
              ((F_lift s).le_opNorm u).trans ((mul_le_mul_of_nonneg_right
                (hFlift_norm s ⟨hs.1, hs.2.trans (by norm_num)⟩) (norm_nonneg u)).trans_eq (by ring)))
      _ = (M_lw * ‖u‖) * ∫ s in Ioc (0 : ℝ) (1 / 2), (Real.sqrt s)⁻¹ := integral_const_mul _ _
      _ = M_lw * Real.sqrt 2 * ‖u‖ := by rw [integral_inv_sqrt_Ioc_half]; ring
  let D_lift₂_lin : Space Ω →ₗ[ℂ] Space Ω :=
    { toFun := fun u => ∫ s in Ioc (1 / 2 : ℝ) 1, F_lift s u
      map_add' := fun u v => by
        simp_rw [map_add]; exact integral_add (hFlift_int2 u) (hFlift_int2 v)
      map_smul' := fun c u => by
        simp_rw [map_smul, RingHom.id_apply]; exact integral_smul c _ }
  let D_lift₂ : Space Ω →L[ℂ] Space Ω := D_lift₂_lin.mkContinuous (M_lw * Real.sqrt 2) fun u => by
    change ‖∫ s in Ioc (1 / 2 : ℝ) 1, F_lift s u‖ ≤ M_lw * Real.sqrt 2 * ‖u‖
    calc ‖∫ s in Ioc (1 / 2 : ℝ) 1, F_lift s u‖
        ≤ ∫ s in Ioc (1 / 2 : ℝ) 1, ‖F_lift s u‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _s in Ioc (1 / 2 : ℝ) 1, (M_lw * Real.sqrt 2) * ‖u‖ := by
          refine integral_mono_ae (hFlift_int2 u).norm (integrableOn_const (hs := measure_Ioc_lt_top.ne))
            ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => ?_)
          have hsq : (Real.sqrt s)⁻¹ ≤ Real.sqrt 2 := by
            have h1 : (Real.sqrt (1 / 2 : ℝ))⁻¹ = Real.sqrt 2 := by
              rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.sqrt_inv, inv_inv]
            rw [← h1]
            exact inv_anti₀ (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_le_sqrt hs.1.le)
          have hnorm := (hFlift_norm s ⟨lt_trans (by norm_num) hs.1, hs.2⟩).trans
            (mul_le_mul_of_nonneg_left hsq hMlw_nn)
          exact ((F_lift s).le_opNorm u).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg u))
      _ ≤ M_lw * Real.sqrt 2 * ‖u‖ := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1), smul_eq_mul]
          have : 0 ≤ M_lw * Real.sqrt 2 * ‖u‖ := by positivity
          linarith
  -- HS bounds on D_cut and D_lift₂ via hsNorm_bochner_integral_le!
  have hDcut_hs : IsHS hS D_cut ∧ hsNorm hS D_cut ≤ C_d * ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * L ^ 4 := by
    have h1 := hsNorm_bochner_integral_le measurableSet_Ioc hS (F := F_cut) (T := D_cut)
      (fun _ => rfl) hFcut_int (w := fun _ => (1 : ℝ)) measurable_const (fun _ _ => zero_lt_one)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hMcut_nn (fun s hs => by
        simp only [F_cut, hs, ↓reduceDIte, mul_one]
        have hcomp := isHS_comp_left hS (cHeatOp hS (((1 - s : ℝ) : ℂ) * α') (h1s_re hs)) (R_cut s) (hRcut_props s hs).2.1
        refine ⟨hcomp.1, hcomp.2.trans ?_⟩
        exact (mul_le_mul (opNorm_cHeatOp_le hS (h1s_re hs)) (hRcut_props s hs).2.2.1 (hsNorm_nonneg _ _) zero_le_one).trans_eq (one_mul _))
    refine ⟨h1.1, h1.2.trans ?_⟩
    rw [setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one, smul_eq_mul, sub_zero, one_mul, mul_one]
    dsimp only [M_cut, C_d]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)
  have hDlift2_hs : IsHS hS D_lift₂ ∧
      hsNorm hS D_lift₂ ≤ C_d * ρ ^ (((n + 1 : ℕ) : ℝ) / 4 + 3) * L ^ (3 / 2 : ℝ) *
        ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4) := by
    let B2 : ℝ := C_op * ρ ^ (((n + 1 : ℕ) : ℝ) / 4 + 3) * L ^ (3 / 2 : ℝ) * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4)
    have h1 := hsNorm_bochner_integral_le measurableSet_Ioc hS (F := F_lift) (T := D_lift₂)
      (fun _ => rfl) hFlift_int2 (w := fun _ => (1 : ℝ)) measurable_const (fun _ _ => zero_lt_one)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (B_F := B2) (by dsimp only [B2]; positivity) (fun s hs => by
        have hs01 : s ∈ Ioc (0 : ℝ) 1 := ⟨lt_trans (by norm_num) hs.1, hs.2⟩
        simp only [F_lift, hs01, ↓reduceDIte, mul_one]
        have hlw2 := (hRlw_props s hs01).2.2.1 hs.1.le
        have hcomp := isHS_comp_left hS (cHeatOp hS (((1 - s : ℝ) : ℂ) * α') (h1s_re hs01)) (R_lw s) hlw2.1
        refine ⟨hcomp.1, hcomp.2.trans ?_⟩
        exact (mul_le_mul (opNorm_cHeatOp_le hS (h1s_re hs01)) hlw2.2 (hsNorm_nonneg _ _) zero_le_one).trans_eq (one_mul _))
    refine ⟨h1.1, h1.2.trans ?_⟩
    rw [setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1), smul_eq_mul, mul_one]
    have hB2_nn : 0 ≤ B2 := by dsimp only [B2]; positivity
    have hB2_le : B2 * (1 - 1 / 2) ≤ B2 := by linarith
    refine hB2_le.trans ?_
    dsimp only [B2, C_d]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (by positivity)) (by positivity)) (by positivity)
  -- Exact Operator Identity via mode-by-mode Duhamel + δ₀ → 0⁺!
  have hid : E_base - E_lw.comp W_L - cHeatOp hS α' hα.le = D_cut + (D_lift₁ + D_lift₂).comp W_L := by
    refine ContinuousLinearMap.ext fun u => ?_
    apply (hilbertBasis hS).repr.injective
    ext j
    change coeff hS ((E_base - E_lw.comp W_L - cHeatOp hS α' hα.le) u) j =
      coeff hS ((D_cut + (D_lift₁ + D_lift₂).comp W_L) u) j
    have hφ_L1 : Integrable (fun y => ‖(S.φ j).f y‖) (dx Ω) := (((hS.1 j).1.1.1.integrable (by norm_num)).norm)
    let Mφ : ℝ := ∫ y, ‖(S.φ j).f y‖ ∂dx Ω
    -- Rewrite LHS = ∫ x, u x * pair Ω (heatParam G α' 1 x) φ - cHeatMul S α' j * coeff hS u j
    have hlhs : coeff hS ((E_base - E_lw.comp W_L - cHeatOp hS α' hα.le) u) j =
        (∫ x, u x * pair Ω (heatParam G α' 1 x) (S.φ j).f ∂dx Ω) - cHeatMul S α' j * coeff hS u j := by
      change coeff hS (E_base u - E_lw (W_L u) - cHeatOp hS α' hα.le u) j = _
      rw [coeff_eq_inner, inner_sub_right, inner_sub_right, ← coeff_eq_inner, ← coeff_eq_inner,
        ← coeff_eq_inner, coeff_cHeatOp]
      congr 1
      rw [integralOp_coeff_eq hΩ hS _ _ _ u j, hElw_props.2.2 (W_L u) j]
      have hi1 := integrable_mul_pair_kernel hΩ (continuous_heatParamBase_uncurry hΩ hD G α' 1).measurable
        (hS.1 j).1.1.1 (by positivity : 0 ≤ B_b) (fun _ hx _ hy => norm_heatParamBase_one_le hΩ G hα hx hy) u
      obtain ⟨B_l1, _, hBl1_nn, _, hbd_l1, _, _⟩ := hlw_ex 1 ⟨zero_lt_one, le_rfl⟩
      have hi2 := integrable_mul_pair_kernel hΩ (measurable_heatParamLiftW_uncurry hΩ hD G hα hL zero_lt_one le_rfl)
        (hS.1 j).1.1.1 hBl1_nn hbd_l1 (W_L u)
      rw [← integral_sub hi1 hi2]
      refine integral_congr_ae ?_
      filter_upwards [collarWeightOp_ae hΩ (gaussLen_pos hα) u, ae_restrict_mem hΩ.2.2.1.measurableSet] with x hxW hx
      rw [hxW]
      have hcw : ((collarWeight Ω L x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (collarWeight_pos Ω L x).ne'
      have hb_i := (norm_pair_kernel_le hΩ (continuous_heatParamBase_uncurry hΩ hD G α' 1).measurable
        (hS.1 j).1.1.1 (by positivity : 0 ≤ B_b) (fun _ hx' _ hy' => norm_heatParamBase_one_le hΩ G hα hx' hy') hx).1
      have hl_i := (norm_pair_kernel_le hΩ (measurable_heatParamLiftW_uncurry hΩ hD G hα hL zero_lt_one le_rfl)
        (hS.1 j).1.1.1 hBl1_nn hbd_l1 hx).1
      have hpair_sub : pair Ω (heatParamBase G α' 1 x) (S.φ j).f -
          ((collarWeight Ω L x : ℝ) : ℂ) * pair Ω (heatParamLiftW G α' 1 x) (S.φ j).f =
          pair Ω (heatParam G α' 1 x) (S.φ j).f := by
        unfold pair
        rw [← integral_const_mul, ← integral_sub hb_i (hl_i.const_mul _)]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only; unfold heatParam heatParamLiftW; dsimp only [L] at hcw ⊢; field_simp [hcw]
      rw [← hpair_sub]; ring
    -- Rewrite RHS = ∫ s in Ioc 0 1, cHeatMul S (((1 - s) : ℂ) * α') j * ∫ x, u x * pair Ω (heatParamRes G α' s x) φ
    let g_res : ℝ → ℂ := fun s => coeff hS (F_cut s u + F_lift s (W_L u)) j
    have hg_int : IntegrableOn g_res (Ioc 0 1) := by
      have h1 : IntegrableOn (fun s => F_cut s u + F_lift s (W_L u)) (Ioc 0 1) :=
        (hFcut_int u).add (hFlift_int (W_L u))
      let hL_clm : Space Ω →L[ℂ] ℂ := innerSL ℂ (modeVec hS j)
      have h2 : IntegrableOn (fun s => hL_clm (F_cut s u + F_lift s (W_L u))) (Ioc 0 1) :=
        hL_clm.integrable_comp h1
      exact h2.congr (Eventually.of_forall fun s => by dsimp only [g_res, hL_clm]; rw [coeff_eq_inner]; rfl)
    have hrhs : coeff hS ((D_cut + (D_lift₁ + D_lift₂).comp W_L) u) j = ∫ s in Ioc (0 : ℝ) 1, g_res s := by
      let L_j : Space Ω →L[ℂ] ℂ := innerSL ℂ (modeVec hS j)
      have hLj_eq : ∀ v : Space Ω, L_j v = coeff hS v j := fun v => (coeff_eq_inner hS v j).symm
      have hc1 : coeff hS (D_cut u) j = ∫ s in Ioc (0 : ℝ) 1, coeff hS (F_cut s u) j := by
        rw [← hLj_eq]; change L_j (∫ s in Ioc (0 : ℝ) 1, F_cut s u) = _
        rw [← L_j.integral_comp_comm (hFcut_int u)]; simp_rw [hLj_eq]
      have hc2 : coeff hS (D_lift₁ (W_L u)) j = ∫ s in Ioc (0 : ℝ) (1 / 2), coeff hS (F_lift s (W_L u)) j := by
        rw [← hLj_eq]; change L_j (∫ s in Ioc (0 : ℝ) (1 / 2), F_lift s (W_L u)) = _
        rw [← L_j.integral_comp_comm (hFlift_int1 (W_L u))]; simp_rw [hLj_eq]
      have hc3 : coeff hS (D_lift₂ (W_L u)) j = ∫ s in Ioc (1 / 2 : ℝ) 1, coeff hS (F_lift s (W_L u)) j := by
        rw [← hLj_eq]; change L_j (∫ s in Ioc (1 / 2 : ℝ) 1, F_lift s (W_L u)) = _
        rw [← L_j.integral_comp_comm (hFlift_int2 (W_L u))]; simp_rw [hLj_eq]
      have hi_c1 : IntegrableOn (fun s => coeff hS (F_cut s u) j) (Ioc 0 1) :=
        (L_j.integrable_comp (hFcut_int u)).congr (Eventually.of_forall fun s => hLj_eq _)
      have hi_l : IntegrableOn (fun s => coeff hS (F_lift s (W_L u)) j) (Ioc 0 1) :=
        (L_j.integrable_comp (hFlift_int (W_L u))).congr (Eventually.of_forall fun s => hLj_eq _)
      have hi_l1 : IntegrableOn (fun s => coeff hS (F_lift s (W_L u)) j) (Ioc 0 (1 / 2)) :=
        (L_j.integrable_comp (hFlift_int1 (W_L u))).congr (Eventually.of_forall fun s => hLj_eq _)
      have hi_l2 : IntegrableOn (fun s => coeff hS (F_lift s (W_L u)) j) (Ioc (1 / 2) 1) :=
        (L_j.integrable_comp (hFlift_int2 (W_L u))).congr (Eventually.of_forall fun s => hLj_eq _)
      have hunion : (∫ s in Ioc (0 : ℝ) (1 / 2), coeff hS (F_lift s (W_L u)) j) +
          (∫ s in Ioc (1 / 2 : ℝ) 1, coeff hS (F_lift s (W_L u)) j) =
          ∫ s in Ioc (0 : ℝ) 1, coeff hS (F_lift s (W_L u)) j := by
        rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hi_l1 hi_l2,
          Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)]
      change coeff hS (D_cut u + (D_lift₁ (W_L u) + D_lift₂ (W_L u))) j = _
      rw [coeff_eq_inner, inner_add_right, inner_add_right, ← coeff_eq_inner, ← coeff_eq_inner,
        ← coeff_eq_inner, hc1, hc2, hc3, hunion, ← integral_add hi_c1 hi_l]
      exact integral_congr_ae (Eventually.of_forall fun s => by
        dsimp only [g_res]; symm; rw [coeff_eq_inner, inner_add_right, ← coeff_eq_inner, ← coeff_eq_inner])
    have hg_eq : ∀ s ∈ Ioc (0 : ℝ) 1, g_res s = cHeatMul S (((1 - s : ℝ) : ℂ) * α') j *
        ∫ x, u x * pair Ω (heatParamRes G α' s x) (S.φ j).f ∂dx Ω := fun s hs => by
      dsimp only [g_res, F_cut, F_lift]
      simp only [hs, ↓reduceDIte, ContinuousLinearMap.comp_apply]
      rw [coeff_eq_inner, inner_add_right, ← coeff_eq_inner, ← coeff_eq_inner,
        coeff_cHeatOp, coeff_cHeatOp, (hRcut_props s hs).2.2.2 u j,
        (hRlw_props s hs).2.2.2 (W_L u) j, ← mul_add]
      congr 1
      obtain ⟨B_c, hBc_nn, hbd_c, _⟩ := hcut_ex s hs
      obtain ⟨_, B_r, _, hBr_nn, _, hbd_r, _⟩ := hlw_ex s hs
      have hi1 := integrable_mul_pair_kernel hΩ (measurable_heatParamResCut_uncurry hΩ hD G α' s)
        (hS.1 j).1.1.1 hBc_nn hbd_c u
      have hi2 := integrable_mul_pair_kernel hΩ (measurable_heatParamResLiftW_uncurry hΩ hD G hα hL hs.1 hs.2)
        (hS.1 j).1.1.1 hBr_nn hbd_r (W_L u)
      rw [← integral_add hi1 hi2]
      refine integral_congr_ae ?_
      filter_upwards [collarWeightOp_ae hΩ (gaussLen_pos hα) u, ae_restrict_mem hΩ.2.2.1.measurableSet] with x hxW hx
      rw [hxW]
      have hcw : ((collarWeight Ω L x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (collarWeight_pos Ω L x).ne'
      have hc_i := (norm_pair_kernel_le hΩ (measurable_heatParamResCut_uncurry hΩ hD G α' s)
        (hS.1 j).1.1.1 hBc_nn hbd_c hx).1
      have hl_i := (norm_pair_kernel_le hΩ (measurable_heatParamResLiftW_uncurry hΩ hD G hα hL hs.1 hs.2)
        (hS.1 j).1.1.1 hBr_nn hbd_r hx).1
      have hpair_add : pair Ω (heatParamResCut G α' s x) (S.φ j).f +
          ((collarWeight Ω L x : ℝ) : ℂ) * pair Ω (heatParamResLiftW G α' s x) (S.φ j).f =
          pair Ω (heatParamRes G α' s x) (S.φ j).f := by
        unfold pair
        rw [← integral_const_mul, ← integral_add hc_i (hl_i.const_mul _)]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only
        have hdec := heatParamRes_eq_add hΩ hD G hα hL hs.1 hs.2 x y
        rw [hdec]; unfold heatParamResLiftW; dsimp only [L] at hcw ⊢; field_simp [hcw]
      rw [← hpair_add]; ring
    -- For every δ₀ ∈ Ioo 0 1, integrated Duhamel identity holds by Fubini!
    have hduh_δ : ∀ δ₀ ∈ Ioo (0 : ℝ) 1,
        (∫ x, u x * pair Ω (heatParam G α' 1 x) (S.φ j).f ∂dx Ω) -
          cHeatMul S (((1 - δ₀ : ℝ) : ℂ) * α') j * (∫ x, u x * pair Ω (heatParam G α' δ₀ x) (S.φ j).f ∂dx Ω) =
          ∫ s in Ioc δ₀ 1, g_res s := by
      intro δ₀ hδ₀
      obtain ⟨M, hM_nn, hM_bd⟩ := exists_heatParam_unif_Icc_bound hΩ G hα hL hδ₀.1
      have hres_bd : ∀ s ∈ Icc δ₀ 1, ∀ x ∈ Ω,
          ‖pair Ω (heatParamRes G α' s x) (S.φ j).f‖ ≤ (M + ‖α'‖ * |S.μ j| * M) * Mφ := fun s hs x hx => by
        have hs_pos : 0 < s := lt_of_lt_of_le hδ₀.1 hs.1
        have hu_cd := heatParam_contDiff_y hΩ hD G hα hL hs_pos hs.2 x
        have hu_bc := heatParam_partitionBC hΩ hD G hα hL hs_pos hs.2 x
        have hut_m : Measurable (fun y => heatParamBaseDt G α' s x y - heatParamLiftDt G α' s x y) :=
          (measurable_slice_right (continuous_heatParamBaseDt_uncurry hΩ hD G α' s).measurable x).sub
            (measurable_slice_right (measurable_heatParamLiftDt_uncurry hΩ hD G hα hL hs_pos hs.2) x)
        have hi1 : Integrable (fun y => (heatParamBaseDt G α' s x y - heatParamLiftDt G α' s x y) * conj ((S.φ j).f y)) (dx Ω) :=
          (hφ_L1.const_mul M).mono' (hut_m.aestronglyMeasurable.mul (hS.1 j).1.1.1.star.aestronglyMeasurable)
            ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun y hy => by
              rw [norm_mul, Complex.norm_conj]; exact mul_le_mul_of_nonneg_right (hM_bd s hs x hx y hy).2 (norm_nonneg _))
        have hlap_mem := bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 (smooth_lap hu_cd).continuous
        have hi2 : Integrable (fun y => α' * (-lap (heatParam G α' s x) y) * conj ((S.φ j).f y)) (dx Ω) :=
          ((hlap_mem.neg).const_mul α').integrable_mul (hS.1 j).1.1.1.star
        have hgr : pair Ω (heatParamRes G α' s x) (S.φ j).f =
            pair Ω (fun y => heatParamBaseDt G α' s x y - heatParamLiftDt G α' s x y) (S.φ j).f +
            α' * (S.μ j : ℂ) * pair Ω (heatParam G α' s x) (S.φ j).f := by
          have hsp : pair Ω (heatParamRes G α' s x) (S.φ j).f =
              (∫ y, (heatParamBaseDt G α' s x y - heatParamLiftDt G α' s x y) * conj ((S.φ j).f y) ∂dx Ω) +
              (∫ y, α' * (-lap (heatParam G α' s x) y) * conj ((S.φ j).f y) ∂dx Ω) := by
            unfold pair; rw [← integral_add hi1 hi2]
            exact integral_congr_ae (Eventually.of_forall fun y => by unfold heatParamRes; ring)
          have h2 : (∫ y, α' * (-lap (heatParam G α' s x) y) * conj ((S.φ j).f y) ∂dx Ω) =
              α' * pair Ω (fun y => -lap (heatParam G α' s x) y) (S.φ j).f := by
            unfold pair; rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun y => by ring)
          rw [hsp, h2, green_mode_partition hΩ hD hS hu_cd hu_bc j]; unfold pair; ring
        rw [hgr]
        have hp1 : ‖pair Ω (fun y => heatParamBaseDt G α' s x y - heatParamLiftDt G α' s x y) (S.φ j).f‖ ≤ M * Mφ := by
          calc _ ≤ ∫ y, ‖(heatParamBaseDt G α' s x y - heatParamLiftDt G α' s x y) * conj ((S.φ j).f y)‖ ∂dx Ω :=
                norm_integral_le_integral_norm _
            _ ≤ ∫ y, M * ‖(S.φ j).f y‖ ∂dx Ω :=
                integral_mono_ae hi1.norm (hφ_L1.const_mul M) ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun y hy => by
                  dsimp only; rw [norm_mul, Complex.norm_conj]
                  exact mul_le_mul_of_nonneg_right (hM_bd s hs x hx y hy).2 (norm_nonneg _))
            _ = M * Mφ := integral_const_mul _ _
        have hi0 : Integrable (fun y => heatParam G α' s x y * conj ((S.φ j).f y)) (dx Ω) :=
          (hφ_L1.const_mul M).mono'
            (hu_cd.continuous.aestronglyMeasurable.mul (hS.1 j).1.1.1.star.aestronglyMeasurable)
            ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun y hy => by
              rw [norm_mul, Complex.norm_conj]; exact mul_le_mul_of_nonneg_right (hM_bd s hs x hx y hy).1 (norm_nonneg _))
        have hp2 : ‖pair Ω (heatParam G α' s x) (S.φ j).f‖ ≤ M * Mφ := by
          calc _ ≤ ∫ y, ‖heatParam G α' s x y * conj ((S.φ j).f y)‖ ∂dx Ω := norm_integral_le_integral_norm _
            _ ≤ ∫ y, M * ‖(S.φ j).f y‖ ∂dx Ω :=
                integral_mono_ae hi0.norm (hφ_L1.const_mul M) ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun y hy => by
                  dsimp only; rw [norm_mul, Complex.norm_conj]
                  exact mul_le_mul_of_nonneg_right (hM_bd s hs x hx y hy).1 (norm_nonneg _))
            _ = M * Mφ := integral_const_mul _ _
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h2 := mul_le_mul_of_nonneg_left hp2 (show 0 ≤ ‖α'‖ * |S.μ j| by positivity)
        linarith
      -- Joint integrability of (x, s) ↦ u x * cHeatMul ((1 - s) α') j * pair Ω (heatParamRes G α' s x) φ on Ω × Ioc δ₀ 1
      let F_prod : V (n + 1) → ℝ → ℂ := fun x s =>
        u x * (cHeatMul S (((1 - s : ℝ) : ℂ) * α') j * pair Ω (heatParamRes G α' s x) (S.φ j).f)
      have hF_asm : AEStronglyMeasurable (Function.uncurry F_prod) ((dx Ω).prod (volume.restrict (Ioc δ₀ 1))) := by
        refine aestronglyMeasurable_prod_caratheodory hΩ hδ₀.2 (fun s hs => ?_) (fun x hx => ?_)
        · have hs01 : s ∈ Ioc (0 : ℝ) 1 := ⟨lt_trans hδ₀.1 hs.1, hs.2⟩
          have hsm1 : AEStronglyMeasurable (fun x => pair Ω (heatParamResCut G α' s x) (S.φ j).f) (dx Ω) :=
            ((measurable_heatParamResCut_uncurry hΩ hD G α' s).aestronglyMeasurable.mul
              (((hS.1 j).1.1.1.star.aestronglyMeasurable).comp_snd (μ := dx Ω))).integral_prod_right'
          have hsm2 : AEStronglyMeasurable (fun x => pair Ω (heatParamResLiftW G α' s x) (S.φ j).f) (dx Ω) :=
            ((measurable_heatParamResLiftW_uncurry hΩ hD G hα hL hs01.1 hs01.2).aestronglyMeasurable.mul
              (((hS.1 j).1.1.1.star.aestronglyMeasurable).comp_snd (μ := dx Ω))).integral_prod_right'
          have hw_m : AEStronglyMeasurable (fun x => ((collarWeight Ω L x : ℝ) : ℂ)) (dx Ω) :=
            (Complex.continuous_ofReal.measurable.comp
              (((Collar.sd_cont Ω).measurable.pow_const 2).neg.div_const (16384 * L ^ 2) |>.exp)).aestronglyMeasurable
          have hsm_res : AEStronglyMeasurable (fun x => pair Ω (heatParamRes G α' s x) (S.φ j).f) (dx Ω) := by
            refine (hsm1.add (hw_m.mul hsm2)).congr ?_
            filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with x hx
            obtain ⟨B_c, hBc_nn, hbd_c, _⟩ := hcut_ex s hs01
            obtain ⟨_, B_r, _, hBr_nn, _, hbd_r, _⟩ := hlw_ex s hs01
            have hcw : ((collarWeight Ω L x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (collarWeight_pos Ω L x).ne'
            have hc_i := (norm_pair_kernel_le hΩ (measurable_heatParamResCut_uncurry hΩ hD G α' s)
              (hS.1 j).1.1.1 hBc_nn hbd_c hx).1
            have hl_i := (norm_pair_kernel_le hΩ (measurable_heatParamResLiftW_uncurry hΩ hD G hα hL hs01.1 hs01.2)
              (hS.1 j).1.1.1 hBr_nn hbd_r hx).1
            simp only [Pi.add_apply, Pi.mul_apply]; unfold pair
            rw [← integral_const_mul, ← integral_add hc_i (hl_i.const_mul _)]
            refine integral_congr_ae (Eventually.of_forall fun y => ?_)
            dsimp only
            have hdec := heatParamRes_eq_add hΩ hD G hα hL hs01.1 hs01.2 x y
            rw [hdec]; unfold heatParamResLiftW; dsimp only [L] at hcw ⊢; field_simp [hcw]
          exact (Lp.stronglyMeasurable u).aestronglyMeasurable.mul (aestronglyMeasurable_const.mul hsm_res)
        · have hce : ContinuousOn (fun s : ℝ => cHeatMul S (((1 - s : ℝ) : ℂ) * α') j) (Icc δ₀ 1) := by
            unfold cHeatMul; fun_prop
          exact continuousOn_const.mul (hce.mul
            ((continuousOn_pair_heatParamRes hΩ hD hS G hα hL hx j).1.mono (t := Icc δ₀ 1)
              fun s hs => ⟨lt_of_lt_of_le hδ₀.1 hs.1, hs.2⟩))
      let B_prod : ℝ := (M + ‖α'‖ * |S.μ j| * M) * Mφ
      have hF_int : Integrable (Function.uncurry F_prod) ((dx Ω).prod (volume.restrict (Ioc δ₀ 1))) := by
        have hdom : Integrable (fun p : V (n + 1) × ℝ => B_prod * ‖u p.1‖) ((dx Ω).prod (volume.restrict (Ioc δ₀ 1))) :=
          (((((Lp.memLp u).integrable (by norm_num)).norm).const_mul B_prod).mul_prod
            (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ)))).congr
              (Eventually.of_forall fun p => by simp)
        refine hdom.mono' hF_asm ?_
        have hpa : ∀ᵐ p : V (n + 1) × ℝ ∂(dx Ω).prod (volume.restrict (Ioc δ₀ 1)), p.1 ∈ Ω ∧ p.2 ∈ Ioc δ₀ 1 := by
          have h1 : (dx Ω).prod (volume.restrict (Ioc δ₀ 1)) =
              ((volume : Measure (V (n + 1))).prod volume).restrict (Ω ×ˢ Ioc δ₀ 1) := by
            unfold dx; rw [Measure.prod_restrict]
          rw [h1]; exact ae_restrict_mem (hΩ.2.2.1.measurableSet.prod measurableSet_Ioc)
        filter_upwards [hpa] with p hp
        dsimp only [Function.uncurry, F_prod]
        rw [norm_mul, norm_mul]
        have hce1 : ‖cHeatMul S (((1 - p.2 : ℝ) : ℂ) * α') j‖ ≤ 1 :=
          norm_cHeatMul_le_one hS (h1s_re ⟨lt_trans hδ₀.1 hp.2.1, hp.2.2⟩) j
        have h2 : ‖cHeatMul S (((1 - p.2 : ℝ) : ℂ) * α') j‖ * ‖pair Ω (heatParamRes G α' p.2 p.1) (S.φ j).f‖ ≤ B_prod :=
          (mul_le_mul hce1 (hres_bd p.2 ⟨hp.2.1.le, hp.2.2⟩ p.1 hp.1) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        calc ‖u p.1‖ * (‖cHeatMul S (((1 - p.2 : ℝ) : ℂ) * α') j‖ * ‖pair Ω (heatParamRes G α' p.2 p.1) (S.φ j).f‖)
            ≤ ‖u p.1‖ * B_prod := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
          _ = B_prod * ‖u p.1‖ := mul_comm _ _
      have hint_end : ∀ s ∈ Icc δ₀ 1, Integrable (fun x => u x * pair Ω (heatParam G α' s x) (S.φ j).f) (dx Ω) := fun s hs =>
        integrable_mul_pair_kernel hΩ (measurable_heatParam_uncurry hΩ hD G hα hL (lt_of_lt_of_le hδ₀.1 hs.1) hs.2)
          (hS.1 j).1.1.1 hM_nn (fun x hx y hy => (hM_bd s hs x hx y hy).1) u
      rw [← integral_const_mul, ← integral_sub (hint_end 1 ⟨hδ₀.2.le, le_rfl⟩)
        ((hint_end δ₀ ⟨le_rfl, hδ₀.2.le⟩).const_mul _)]
      calc (∫ x, (u x * pair Ω (heatParam G α' 1 x) (S.φ j).f -
              cHeatMul S (((1 - δ₀ : ℝ) : ℂ) * α') j * (u x * pair Ω (heatParam G α' δ₀ x) (S.φ j).f)) ∂dx Ω)
          = ∫ x, (∫ s in Ioc δ₀ 1, F_prod x s) ∂dx Ω := by
            refine integral_congr_ae ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun x hx => ?_)
            dsimp only [F_prod]
            rw [integral_const_mul, ← duhamel_heatParam_mode_Icc hΩ hD hS G hα hL hδ₀.1 hδ₀.2.le hx j]
            ring
        _ = ∫ s in Ioc δ₀ 1, ∫ x, F_prod x s ∂dx Ω := integral_integral_swap hF_int
        _ = ∫ s in Ioc δ₀ 1, g_res s := by
            refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
            have hs01 : s ∈ Ioc (0 : ℝ) 1 := ⟨lt_trans hδ₀.1 hs.1, hs.2⟩
            rw [hg_eq s hs01, ← integral_const_mul]
            exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only [F_prod]; ring)
    -- Pass δ₀ → 0⁺ via heatParamOp_tendsto_inner on LHS and DCT on RHS!
    have hlhs_tend : Tendsto (fun δ₀ : ℝ =>
        (∫ x, u x * pair Ω (heatParam G α' 1 x) (S.φ j).f ∂dx Ω) -
          cHeatMul S (((1 - δ₀ : ℝ) : ℂ) * α') j * (∫ x, u x * pair Ω (heatParam G α' δ₀ x) (S.φ j).f ∂dx Ω))
        (𝓝[>] 0) (𝓝 ((∫ x, u x * pair Ω (heatParam G α' 1 x) (S.φ j).f ∂dx Ω) - cHeatMul S α' j * coeff hS u j)) := by
      have hce : Tendsto (fun δ₀ : ℝ => cHeatMul S (((1 - δ₀ : ℝ) : ℂ) * α') j) (𝓝[>] 0) (𝓝 (cHeatMul S α' j)) := by
        have hc : Continuous fun r : ℝ => cHeatMul S (((1 - r : ℝ) : ℂ) * α') j := by unfold cHeatMul; fun_prop
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      have hmode : Tendsto (fun δ₀ : ℝ => ∫ x, u x * pair Ω (heatParam G α' δ₀ x) (S.φ j).f ∂dx Ω)
          (𝓝[>] 0) (𝓝 (coeff hS u j)) := by
        rw [coeff_eq_inner]
        have h1 := heatParamOp_tendsto_inner hΩ hD G hα hL u (modeVec hS j)
        refine h1.congr fun δ₀ => integral_congr_ae (Eventually.of_forall fun x => ?_)
        congr 1; exact pair_congr (EventuallyEq.rfl (f := heatParam G α' δ₀ x)) (modeVec_ae hS j)
      exact tendsto_const_nhds.sub (hce.mul hmode)
    have hrhs_tend : Tendsto (fun δ₀ : ℝ => ∫ s in Ioc δ₀ 1, g_res s)
        (𝓝[>] 0) (𝓝 (∫ s in Ioc (0 : ℝ) 1, g_res s)) := by
      have hrew : ∀ᶠ δ₀ in 𝓝[>] (0 : ℝ),
          (∫ s in Ioc δ₀ 1, g_res s) = ∫ s in Ioc (0 : ℝ) 1, (Ioc δ₀ 1).indicator g_res s := by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ₀ hδ₀
        rw [setIntegral_indicator measurableSet_Ioc, Ioc_inter_Ioc, max_eq_right hδ₀.1.le, min_self]
      refine Tendsto.congr' (hrew.mono fun _ h => h.symm) ?_
      refine tendsto_integral_filter_of_dominated_convergence (fun s => ‖g_res s‖)
        (Eventually.of_forall fun δ₀ => hg_int.aestronglyMeasurable.indicator measurableSet_Ioc)
        (Eventually.of_forall fun δ₀ => Eventually.of_forall fun s => by
          by_cases hs : s ∈ Ioc δ₀ 1
          · rw [indicator_of_mem hs]
          · rw [indicator_of_notMem hs, norm_zero]; exact norm_nonneg _)
        hg_int.norm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hs.1] with δ₀ hδ₀
      exact (indicator_of_mem (show s ∈ Ioc δ₀ 1 from ⟨hδ₀.2, hs.2⟩) g_res).symm
    have hlim_eq := tendsto_nhds_unique
      (hlhs_tend.congr' (Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) hduh_δ)) hrhs_tend
    rw [hlhs, hrhs]; exact hlim_eq
  -- Assemble all 8 conclusions!
  refine ⟨E_lw, D_cut, D_lift₁, D_lift₂, R_lw, hid,
    hElw_props.1, ?_, hDcut_hs.1, hDcut_hs.2, hDlift2_hs.1, hDlift2_hs.2, ?_, ?_⟩
  · refine hElw_props.2.1.trans ?_
    dsimp only [C_d]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (by positivity)) (by positivity)) (by positivity)
  · intro s hs
    have hs01 : s ∈ Ioc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans (by norm_num)⟩
    refine ⟨(hRlw_props s hs01).1.trans ?_, (hRlw_props s hs01).2.1⟩
    dsimp only [C_d]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (by positivity)) (by positivity)) hL_pos.le
  · intro u
    have hcongr : EqOn (fun s => F_lift s u)
        (fun s => if hs : s ∈ Ioc (0 : ℝ) (1 / 2) then
          cHeatOp hS (((1 - s : ℝ) : ℂ) * α')
            (by rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
                exact mul_nonneg (by linarith [hs.2]) hα.le) (R_lw s u)
        else 0) (Ioc 0 (1 / 2)) := fun s hs => by
      have hs01 : s ∈ Ioc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans (by norm_num)⟩
      simp only [F_lift, hs01, hs, ↓reduceDIte]
      rfl
    exact ⟨(hFlift_int1 u).congr_fun hcongr measurableSet_Ioc,
      setIntegral_congr_fun measurableSet_Ioc hcongr⟩

/-! ## Section 3: Pass 1 (Real `α' = β`) — Weighted Heat-Collar HS Bound -/

/-- **Real Heat Semigroup Weighted Collar HS Bound (Pass 1)**:
for EVERY real `β > 0` with `√β ≤ G.r₁ / 8` and EVERY bounded measurable `m : Func (n + 1)`
with `‖m‖ ≤ 1` on `Ω` and `∫_Ω ‖m‖² ≤ M_sq` (`√β ≤ M_sq`):
BOTH `hsNorm (M_m ∘ e^{-β A})` and `hsNorm (e^{-β A} ∘ M_m)` are `≤ C * √M_sq * β^{-d/4}`! -/
theorem exists_real_heat_collar_hs_bound {Ω D : Set (V (n + 1))} {S : Spectrum (n + 1)}
    (hΩ : Domain Ω) (hD : Partition Ω D) (hS : BasisFor Ω D 0 S) (G : HeatGeom Ω D) :
    ∃ C_col_hs : ℝ, 0 < C_col_hs ∧
      ∀ {β : ℝ} (hβ : 0 < β) (hβ_le : Real.sqrt β ≤ G.r₁ / 8),
      ∀ {m : Func (n + 1)} (hm : Measurable m) (hmbd : ∀ x ∈ Ω, ‖m x‖ ≤ 1)
        {M_sq : ℝ} (_hMsq : Real.sqrt β ≤ M_sq) (_hm_int : (∫ z, ‖m z‖ ^ 2 ∂dx Ω) ≤ M_sq),
        let W_m := mulMeasOp hΩ hm zero_le_one hmbd
        let H_β := cHeatOp hS (β : ℂ) (by simpa using hβ.le)
        IsHS hS (W_m.comp H_β) ∧
        hsNorm hS (W_m.comp H_β) ≤ C_col_hs * Real.sqrt M_sq * β ^ (-((n + 1 : ℕ) : ℝ) / 4) ∧
        IsHS hS (H_β.comp W_m) ∧
        hsNorm hS (H_β.comp W_m) ≤ C_col_hs * Real.sqrt M_sq * β ^ (-((n + 1 : ℕ) : ℝ) / 4) := by
  obtain ⟨C_d, hCd_pos, hdecomp⟩ := exists_heatParam_duhamel_decomp hΩ hD hS G
  obtain ⟨C_h, hCh_pos, hheat_hs⟩ := cHeatOp_isHS_bound (n + 1) hΩ.1
  obtain ⟨B_g, hBg_pos, hgrowth⟩ := count_growth_partition hΩ hD hS
  let C_b : ℝ := 2 * (100 / 8 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 4) * (4 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ) / 4)
  let C_1 : ℝ := Real.sqrt (C_h * B_g) * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 4) * C_d * Real.sqrt 2
  let C_col_hs : ℝ := C_b + 3 * C_d + C_1
  have hCcol_pos : 0 < C_col_hs := by dsimp only [C_col_hs, C_b, C_1]; positivity
  -- Prove the LEFT-weighted bound first for ANY bounded measurable m, then deduce RIGHT by adjoint!
  have hleft : ∀ {β : ℝ} (hβ : 0 < β) (hβ_le : Real.sqrt β ≤ G.r₁ / 8),
      ∀ {m : Func (n + 1)} (hm : Measurable m) (hmbd : ∀ x ∈ Ω, ‖m x‖ ≤ 1)
        {M_sq : ℝ} (_hMsq : Real.sqrt β ≤ M_sq) (_hm_int : (∫ z, ‖m z‖ ^ 2 ∂dx Ω) ≤ M_sq),
        let W_m := mulMeasOp hΩ hm zero_le_one hmbd
        let H_β := cHeatOp hS (β : ℂ) (by simpa using hβ.le)
        IsHS hS (W_m.comp H_β) ∧
        hsNorm hS (W_m.comp H_β) ≤ C_col_hs * Real.sqrt M_sq * β ^ (-((n + 1 : ℕ) : ℝ) / 4) := by
    intro β hβ hβ_le m hm hmbd M_sq hMsq hm_int W_m H_β
    have hα : 0 < (β : ℂ).re := by simpa using hβ
    have hnorm_β : ‖(β : ℂ)‖ = β := by rw [Complex.norm_real, Real.norm_of_nonneg hβ.le]
    have hρ_one : ‖(β : ℂ)‖ / (β : ℂ).re = 1 := by rw [hnorm_β, Complex.ofReal_re, div_self hβ.ne']
    have hL_eq : gaussLen (β : ℂ) = Real.sqrt β := by
      unfold gaussLen; rw [hnorm_β, Complex.ofReal_re, div_eq_iff (Real.sqrt_pos.mpr hβ).ne', Real.mul_self_sqrt hβ.le]
    have hL_r1 : gaussLen (β : ℂ) ≤ G.r₁ / 8 := by rwa [hL_eq]
    have hL_le1 : Real.sqrt β ≤ 1 := hβ_le.trans (by linarith [G.hr₁_one, G.hr₁])
    have hβ_le1 : β ≤ 1 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg β) hL_le1 2
      rwa [Real.sq_sqrt hβ.le, one_pow] at this
    have hMsq_pos : 0 < M_sq := lt_of_lt_of_le (Real.sqrt_pos.mpr hβ) hMsq
    have hL_le_sqM : Real.sqrt β ≤ Real.sqrt M_sq := by
      have h1 : Real.sqrt β ≤ Real.sqrt (Real.sqrt β) := by
        have hsq := Real.sq_sqrt (Real.sqrt_nonneg β)
        have hle : (Real.sqrt β) ^ 2 ≤ Real.sqrt β := by
          rw [sq]; exact mul_le_of_le_one_right (Real.sqrt_nonneg β) hL_le1
        exact le_of_sq_le_sq (by rw [hsq]; exact hle) (Real.sqrt_nonneg _)
      exact h1.trans (Real.sqrt_le_sqrt hMsq)
    have hL32_le_sqM : (Real.sqrt β) ^ (3 / 2 : ℝ) ≤ Real.sqrt M_sq := by
      have h1 : (Real.sqrt β) ^ (3 / 2 : ℝ) ≤ Real.sqrt β := by
        conv_rhs => rw [← Real.rpow_one (Real.sqrt β)]
        exact Real.rpow_le_rpow_of_exponent_ge (Real.sqrt_pos.mpr hβ) hL_le1 (by norm_num)
      exact h1.trans hL_le_sqM
    have hL4_le : (Real.sqrt β) ^ 4 ≤ Real.sqrt M_sq * β ^ (-((n + 1 : ℕ) : ℝ) / 4) := by
      have h1 : (Real.sqrt β) ^ 4 ≤ Real.sqrt β := by
        have := pow_le_pow_of_le_one (Real.sqrt_nonneg β) hL_le1 (show 1 ≤ 4 by omega); simpa using this
      have h2 : (1 : ℝ) ≤ β ^ (-((n + 1 : ℕ) : ℝ) / 4) := by
        rw [neg_div, Real.rpow_neg hβ.le, one_le_inv₀ (by positivity)]
        exact Real.rpow_le_one hβ.le hβ_le1 (by positivity)
      calc (Real.sqrt β) ^ 4 ≤ Real.sqrt M_sq * 1 := by linarith [h1.trans hL_le_sqM]
        _ ≤ Real.sqrt M_sq * β ^ (-((n + 1 : ℕ) : ℝ) / 4) := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
    -- Apply unified Duhamel decomposition at α' = (β : ℂ)!
    obtain ⟨E_lw, D_cut, D_lift₁, D_lift₂, R_s, hid, hElw_hs, hElw_bd, hDcut_hs, hDcut_bd,
      hDlift2_hs, hDlift2_bd, hRs_bd, hDlift1_rep⟩ := hdecomp hα hL_r1
    let W_L := collarWeightOp hΩ (gaussLen_pos hα)
    let E_base := integralOp hΩ (continuous_heatParamBase_uncurry hΩ hD G (β : ℂ) 1).measurable
      (by positivity : 0 ≤ 2 * (4 * Real.pi * ‖(β : ℂ)‖) ^ (-((n + 1 : ℕ) : ℝ) / 2))
      (fun _ hx _ hy => norm_heatParamBase_one_le hΩ G hα hx hy)
    -- Bound hsNorm hS D_lift₁ via hsNorm_bochner_integral_le + cHeatOp_isHS_bound!
    have hDlift1_hs : IsHS hS D_lift₁ ∧ hsNorm hS D_lift₁ ≤ C_1 * Real.sqrt M_sq * β ^ (-((n + 1 : ℕ) : ℝ) / 4) := by
      let F1 : ℝ → (Space Ω →L[ℂ] Space Ω) := fun s =>
        if hs : s ∈ Ioc (0 : ℝ) (1 / 2) then
          (cHeatOp hS (((1 - s : ℝ) : ℂ) * (β : ℂ))
            (by rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
                exact mul_nonneg (by linarith [hs.2]) hβ.le)).comp (R_s s)
        else 0
      let B_F : ℝ := Real.sqrt (C_h * B_g) * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 4) * C_d * Real.sqrt β *
        β ^ (-((n + 1 : ℕ) : ℝ) / 4)
      have h1 := hsNorm_bochner_integral_le measurableSet_Ioc hS (F := F1) (T := D_lift₁)
        (fun u => by
          rw [(hDlift1_rep u).2]
          exact setIntegral_congr_fun measurableSet_Ioc fun s hs => by
            simp only [F1, hs, ↓reduceDIte]; rfl)
        (fun u => (hDlift1_rep u).1.congr_fun (fun s hs => by
          simp only [F1, hs, ↓reduceDIte]; rfl) measurableSet_Ioc)
        (w := fun s => (Real.sqrt s)⁻¹) (Real.continuous_sqrt.measurable.inv)
        (fun s hs => inv_pos.mpr (Real.sqrt_pos.mpr hs.1))
        (integrableOn_inv_sqrt_Ioc (by norm_num)) (B_F := B_F) (by dsimp only [B_F]; positivity) (fun s hs => by
          simp only [F1, hs, ↓reduceDIte]
          have hre_val : (((1 - s : ℝ) : ℂ) * (β : ℂ)).re = (1 - s) * β := by
            rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          have hre_pos : 0 < (((1 - s : ℝ) : ℂ) * (β : ℂ)).re := by
            rw [hre_val]; exact mul_pos (by linarith [hs.2]) hβ
          have hre_le1 : (((1 - s : ℝ) : ℂ) * (β : ℂ)).re ≤ 1 := by
            rw [hre_val]; nlinarith [hs.1, hβ_le1]
          obtain ⟨hH_hs, hH_sq⟩ := hheat_hs hΩ hD hS hBg_pos hgrowth hre_pos hre_le1
          have hcomp := isHS_comp_right hS _ (R_s s) hH_hs
          refine ⟨hcomp.1, hcomp.2.trans ?_⟩
          have hH_norm : hsNorm hS (cHeatOp hS (((1 - s : ℝ) : ℂ) * (β : ℂ)) hre_pos.le) ≤
              Real.sqrt (C_h * B_g) * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 4) * β ^ (-((n + 1 : ℕ) : ℝ) / 4) := by
            unfold hsNorm
            have hhalf : β / 2 ≤ (((1 - s : ℝ) : ℂ) * (β : ℂ)).re := by rw [hre_val]; nlinarith [hs.2, hβ]
            have hrp : (((1 - s : ℝ) : ℂ) * (β : ℂ)).re ^ (-((n + 1 : ℕ) : ℝ) / 2) ≤
                (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) * β ^ (-((n + 1 : ℕ) : ℝ) / 2) := by
              have hle := Real.rpow_le_rpow_of_nonpos (div_pos hβ zero_lt_two) hhalf
                (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg (n + 1))) zero_le_two)
              refine hle.trans_eq ?_
              rw [Real.div_rpow hβ.le zero_le_two, div_eq_mul_inv, neg_div,
                Real.rpow_neg zero_le_two, inv_inv, mul_comm, ← neg_div]
            have hsq2 : hsNormSq hS (cHeatOp hS (((1 - s : ℝ) : ℂ) * (β : ℂ)) hre_pos.le) ≤
                (C_h * B_g) * ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) * β ^ (-((n + 1 : ℕ) : ℝ) / 2)) :=
              hH_sq.trans (mul_le_mul_of_nonneg_left hrp (by positivity))
            have hsq_rp : ∀ {a b : ℝ}, 0 ≤ a → Real.sqrt (a ^ b) = a ^ (b / 2) := fun {a b} ha => by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ha]; congr 1; ring
            refine (Real.sqrt_le_sqrt hsq2).trans_eq ?_
            rw [Real.sqrt_mul (by positivity : 0 ≤ C_h * B_g),
              Real.sqrt_mul (by positivity : 0 ≤ (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)),
              hsq_rp zero_le_two, hsq_rp hβ.le]
            have h1 : (((n + 1 : ℕ) : ℝ) / 2) / 2 = ((n + 1 : ℕ) : ℝ) / 4 := by ring
            have h2 : (-((n + 1 : ℕ) : ℝ) / 2) / 2 = -((n + 1 : ℕ) : ℝ) / 4 := by ring
            rw [h1, h2]; ring
          have hRs_n := (hRs_bd s hs).1
          rw [hρ_one, Real.one_rpow, mul_one, hL_eq] at hRs_n
          calc ‖R_s s‖ * hsNorm hS (cHeatOp hS (((1 - s : ℝ) : ℂ) * (β : ℂ)) hre_pos.le)
              ≤ (C_d * (Real.sqrt s)⁻¹ * Real.sqrt β) *
                  (Real.sqrt (C_h * B_g) * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 4) * β ^ (-((n + 1 : ℕ) : ℝ) / 4)) :=
                mul_le_mul hRs_n hH_norm (hsNorm_nonneg _ _) (by positivity)
            _ = B_F * (Real.sqrt s)⁻¹ := by dsimp only [B_F]; ring)
      refine ⟨h1.1, h1.2.trans ?_⟩
      rw [integral_inv_sqrt_Ioc_half]
      dsimp only [B_F, C_1]
      calc Real.sqrt (C_h * B_g) * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 4) * C_d * Real.sqrt β *
              β ^ (-((n + 1 : ℕ) : ℝ) / 4) * Real.sqrt 2
          = (Real.sqrt (C_h * B_g) * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 4) * C_d * Real.sqrt 2) *
              Real.sqrt β * β ^ (-((n + 1 : ℕ) : ℝ) / 4) := by ring
        _ ≤ (Real.sqrt (C_h * B_g) * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 4) * C_d * Real.sqrt 2) *
              Real.sqrt M_sq * β ^ (-((n + 1 : ℕ) : ℝ) / 4) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL_le_sqM (by positivity)) (by positivity)
    -- Express H_β = E_base - (E_lw + D_lift₁ + D_lift₂) ∘ W_L - D_cut!
    have hH_eq : W_m.comp H_β = (W_m.comp E_base) -
        ((W_m.comp ((E_lw + (D_lift₁ + D_lift₂)).comp W_L)) + (W_m.comp D_cut)) := by
      have h1 : H_β = E_base - ((E_lw + (D_lift₁ + D_lift₂)).comp W_L + D_cut) := by
        refine ContinuousLinearMap.ext fun u => ?_
        have h3 := congrArg (fun X : Space Ω →L[ℂ] Space Ω => X u) hid
        change E_base u - E_lw (W_L u) - H_β u = D_cut u + (D_lift₁ (W_L u) + D_lift₂ (W_L u)) at h3
        change H_β u = E_base u - (E_lw (W_L u) + (D_lift₁ (W_L u) + D_lift₂ (W_L u)) + D_cut u)
        rw [← sub_eq_zero] at h3 ⊢
        rw [← neg_zero, ← h3]; abel
      rw [h1, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_add]
    -- HS bounds for all 5 terms!
    have hEb := hsNorm_heatParamBase_weighted_le hΩ hD hS G hα zero_lt_one (by positivity)
      (fun _ hx _ hy => norm_heatParamBase_one_le hΩ G hα hx hy) hm zero_le_one hmbd hMsq_pos.le hm_int
    have hEb_norm : hsNorm hS (W_m.comp E_base) ≤ C_b * Real.sqrt M_sq * β ^ (-((n + 1 : ℕ) : ℝ) / 4) := by
      refine hEb.2.1.trans_eq ?_
      dsimp only [C_b]
      rw [hρ_one, Real.one_rpow, mul_one, one_mul, hnorm_β]
    have hElw_n : hsNorm hS E_lw ≤ C_d * Real.sqrt M_sq * β ^ (-((n + 1 : ℕ) : ℝ) / 4) := by
      rw [hρ_one, Real.one_rpow, mul_one, hL_eq, hnorm_β] at hElw_bd
      exact hElw_bd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL32_le_sqM hCd_pos.le) (by positivity))
    have hDlift2_n : hsNorm hS D_lift₂ ≤ C_d * Real.sqrt M_sq * β ^ (-((n + 1 : ℕ) : ℝ) / 4) := by
      rw [hρ_one, Real.one_rpow, mul_one, hL_eq, hnorm_β] at hDlift2_bd
      exact hDlift2_bd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL32_le_sqM hCd_pos.le) (by positivity))
    have hDcut_n : hsNorm hS D_cut ≤ C_d * Real.sqrt M_sq * β ^ (-((n + 1 : ℕ) : ℝ) / 4) := by
      rw [hρ_one, Real.one_rpow, mul_one, hL_eq] at hDcut_bd
      exact hDcut_bd.trans ((mul_le_mul_of_nonneg_left hL4_le hCd_pos.le).trans_eq (by ring))
    have hsum12 := isHS_add hS hDlift1_hs.1 hDlift2_hs
    have hsum_all := isHS_add hS hElw_hs hsum12.1
    have hcomp_W := isHS_comp_right hS _ W_L hsum_all.1
    have hcomp_L := isHS_comp_left hS W_m _ hcomp_W.1
    have hcomp_C := isHS_comp_left hS W_m D_cut hDcut_hs
    have hright_add := isHS_add hS hcomp_L.1 hcomp_C.1
    have htot := isHS_sub hS hEb.1 hright_add.1
    rw [hH_eq]
    refine ⟨htot.1, htot.2.trans ?_⟩
    have hW_n : ‖W_m‖ ≤ 1 := opNorm_mulMeasOp_le hΩ hm zero_le_one hmbd
    have hWL_n : ‖W_L‖ ≤ 1 := opNorm_collarWeightOp_le hΩ (gaussLen_pos hα)
    have h1 : hsNorm hS (W_m.comp ((E_lw + (D_lift₁ + D_lift₂)).comp W_L)) ≤
        (2 * C_d + C_1) * Real.sqrt M_sq * β ^ (-((n + 1 : ℕ) : ℝ) / 4) := by
      calc hsNorm hS (W_m.comp ((E_lw + (D_lift₁ + D_lift₂)).comp W_L))
          ≤ ‖W_m‖ * hsNorm hS ((E_lw + (D_lift₁ + D_lift₂)).comp W_L) := hcomp_L.2
        _ ≤ 1 * (‖W_L‖ * hsNorm hS (E_lw + (D_lift₁ + D_lift₂))) :=
            mul_le_mul hW_n hcomp_W.2 (hsNorm_nonneg _ _) zero_le_one
        _ ≤ 1 * hsNorm hS (E_lw + (D_lift₁ + D_lift₂)) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_right hWL_n (hsNorm_nonneg _ _)
        _ = hsNorm hS (E_lw + (D_lift₁ + D_lift₂)) := one_mul _
        _ ≤ hsNorm hS E_lw + (hsNorm hS D_lift₁ + hsNorm hS D_lift₂) :=
            hsum_all.2.trans (add_le_add le_rfl hsum12.2)
        _ ≤ (2 * C_d + C_1) * Real.sqrt M_sq * β ^ (-((n + 1 : ℕ) : ℝ) / 4) := by
            linarith [hElw_n, hDlift1_hs.2, hDlift2_n]
    have h2 : hsNorm hS (W_m.comp D_cut) ≤ C_d * Real.sqrt M_sq * β ^ (-((n + 1 : ℕ) : ℝ) / 4) :=
      hcomp_C.2.trans ((mul_le_mul hW_n hDcut_n (hsNorm_nonneg _ _) zero_le_one).trans_eq (one_mul _))
    dsimp only [C_col_hs]; linarith [hright_add.2, hEb_norm]
  refine ⟨C_col_hs, hCcol_pos, fun {β} hβ hβ_le {m} hm hmbd {M_sq} hMsq hm_int => ?_⟩
  intro W_m H_β
  have hL_res := hleft hβ hβ_le hm hmbd hMsq hm_int
  -- Deduce RIGHT-weighted bound by taking adjoints!
  have hconj_m := Complex.continuous_conj.measurable.comp hm
  have hconj_bd : ∀ x ∈ Ω, ‖(conj ∘ m) x‖ ≤ 1 := fun x hx => by
    dsimp only [Function.comp_apply]; rw [Complex.norm_conj]; exact hmbd x hx
  have hconj_int : (∫ z, ‖(conj ∘ m) z‖ ^ 2 ∂dx Ω) ≤ M_sq := by
    refine (integral_congr_ae (Eventually.of_forall fun z => by
      dsimp only [Function.comp_apply]; rw [Complex.norm_conj])).le.trans hm_int
  have hR_adj := hleft hβ hβ_le hconj_m hconj_bd hMsq hconj_int
  have hadj_eq : (H_β.comp W_m).adjoint =
      (mulMeasOp hΩ hconj_m zero_le_one hconj_bd).comp H_β := by
    rw [ContinuousLinearMap.adjoint_comp, mulMeasOp_adjoint, cHeatOp_adjoint]
    simp only [Complex.conj_ofReal]; rfl
  have hR_hs : IsHS hS (H_β.comp W_m) := by
    have h1 := (isHS_adjoint hS (H_β.comp W_m).adjoint (hadj_eq ▸ hR_adj.1)).1
    rwa [ContinuousLinearMap.adjoint_adjoint] at h1
  have hR_norm : hsNorm hS (H_β.comp W_m) ≤ C_col_hs * Real.sqrt M_sq * β ^ (-((n + 1 : ℕ) : ℝ) / 4) := by
    have h1 := (isHS_adjoint hS (H_β.comp W_m) hR_hs).2
    have h2 : hsNorm hS (H_β.comp W_m) = hsNorm hS (H_β.comp W_m).adjoint := by unfold hsNorm; rw [h1]
    rw [h2, hadj_eq]; exact hR_adj.2
  exact ⟨hL_res.1, hL_res.2, hR_hs, hR_norm⟩

/-! ## Section 4: Pass 2 (Complex `α'`) & Exact Trace Parametrix Approximation -/

/-- **Complex Heat Parametrix Difference Decomposition (Pass 2)**:
for EVERY `α' : ℂ` with `0 < α'.re` and `gaussLen α' ≤ G.r₁ / 8`:
`E_base - cHeatOp α' = D_cut + B_col ∘ W_L`, with:
- `hsNorm D_cut ≤ C * ρ^{d/2} * L^4`
- `hsNorm B_col ≤ C * ρ^{3d/4 + 3} * L^{3/2} * ‖α'‖^{-d/4}`
- `hsNorm E_base, hsNorm (cHeatOp α') ≤ C * ρ^{d/4} * ‖α'‖^{-d/4}`
- `hsNorm (E_base ∘ W_L), hsNorm (cHeatOp α' ∘ W_L) ≤ C * ρ^{d/4} * L^{1/2} * ‖α'‖^{-d/4}`! -/
theorem exists_complex_heatParam_diff_decomp {Ω D : Set (V (n + 1))} {S : Spectrum (n + 1)}
    (hΩ : Domain Ω) (hD : Partition Ω D) (hS : BasisFor Ω D 0 S) (G : HeatGeom Ω D) :
    ∃ C_p : ℝ, 0 < C_p ∧
      ∀ {α' : ℂ} (hα : 0 < α'.re) (hL : gaussLen α' ≤ G.r₁ / 8),
      let ρ : ℝ := ‖α'‖ / α'.re
      let L : ℝ := gaussLen α'
      let W_L := collarWeightOp hΩ (gaussLen_pos hα)
      let B_b : ℝ := 2 * (4 * Real.pi * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2)
      let E_base := integralOp hΩ (continuous_heatParamBase_uncurry hΩ hD G α' 1).measurable
        (by positivity : 0 ≤ B_b) (fun _ hx _ hy => norm_heatParamBase_one_le hΩ G hα hx hy)
      let H := cHeatOp hS α' hα.le
      ∃ (D_cut B_col : Space Ω →L[ℂ] Space Ω),
        E_base - H = D_cut + B_col.comp W_L ∧
        IsHS hS D_cut ∧ hsNorm hS D_cut ≤ C_p * ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * L ^ 4 ∧
        IsHS hS B_col ∧ hsNorm hS B_col ≤ C_p * ρ ^ (3 * ((n + 1 : ℕ) : ℝ) / 4 + 3) * L ^ (3 / 2 : ℝ) *
          ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4) ∧
        IsHS hS E_base ∧ hsNorm hS E_base ≤ C_p * ρ ^ (((n + 1 : ℕ) : ℝ) / 4) * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4) ∧
        IsHS hS H ∧ hsNorm hS H ≤ C_p * ρ ^ (((n + 1 : ℕ) : ℝ) / 4) * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4) ∧
        IsHS hS (E_base.comp W_L) ∧ hsNorm hS (E_base.comp W_L) ≤ C_p * ρ ^ (((n + 1 : ℕ) : ℝ) / 4) *
          Real.sqrt L * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4) ∧
        IsHS hS (H.comp W_L) ∧ hsNorm hS (H.comp W_L) ≤ C_p * ρ ^ (((n + 1 : ℕ) : ℝ) / 4) *
          Real.sqrt L * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4) := by
  have := finite_dx hΩ.2.2.2.1
  obtain ⟨C_d, hCd_pos, hdecomp⟩ := exists_heatParam_duhamel_decomp hΩ hD hS G
  obtain ⟨C_col_hs, hCcol_pos, hreal_hs⟩ := exists_real_heat_collar_hs_bound hΩ hD hS G
  obtain ⟨C_w, hCw_pos, hcw_int⟩ := exists_collarWeight_sq_integral_bound hΩ
  obtain ⟨C_h, hCh_pos, hheat_hs⟩ := cHeatOp_isHS_bound (n + 1) hΩ.1
  obtain ⟨B_g, hBg_pos, hgrowth⟩ := count_growth_partition hΩ hD hS
  let vol : ℝ := (dx Ω).real univ
  have hvol_nn : 0 ≤ vol := ENNReal.toReal_nonneg
  let C_b : ℝ := 2 * (100 / 8 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 4) * (4 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ) / 4)
  let K_lift1 : ℝ := C_col_hs * Real.sqrt (G.C_col + 1) * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 4) * C_d * Real.sqrt 2
  let C_p : ℝ := max (2 * C_d + K_lift1)
    (max (C_b * Real.sqrt (vol + 1) + Real.sqrt (C_h * B_g))
      ((C_b + C_col_hs) * Real.sqrt (C_w + 1)))
  have hCp_pos : 0 < C_p := by
    have : 0 < 2 * C_d + K_lift1 := by dsimp only [K_lift1]; have := G.hC_col; positivity
    exact this.trans_le (le_max_left _ _)
  refine ⟨C_p, hCp_pos, fun {α'} hα hL => ?_⟩
  intro ρ L W_L B_b E_base H
  have hα0 : α' ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hα; linarith
  have hαn : 0 < ‖α'‖ := norm_pos_iff.mpr hα0
  have hL_pos : 0 < L := gaussLen_pos hα
  have hL_le1 : L ≤ 1 := hL.trans (by linarith [G.hr₁_one, G.hr₁])
  have hρ_ge1 : 1 ≤ ρ := by dsimp only [ρ]; rw [one_le_div hα]; exact Complex.re_le_norm α'
  have hρ_pos : 0 < ρ := by linarith
  have hre_le_L2 : α'.re ≤ L ^ 2 := by
    dsimp only [L]; rw [gaussLen_sq_eq hα]
    have h1 := Complex.re_le_norm α'
    have h2 : α'.re * 1 ≤ ‖α'‖ * (‖α'‖ / α'.re) := mul_le_mul h1 hρ_ge1 zero_le_one hαn.le
    linarith
  have hsq_re_le_L : Real.sqrt α'.re ≤ L := by
    have := Real.sqrt_le_sqrt hre_le_L2
    rwa [Real.sqrt_sq hL_pos.le] at this
  have hre_le1 : α'.re ≤ 1 := hre_le_L2.trans (by nlinarith [hL_le1, hL_pos])
  have hre_rpow : (α'.re) ^ (-((n + 1 : ℕ) : ℝ) / 4) = ρ ^ (((n + 1 : ℕ) : ℝ) / 4) * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4) := by
    have h1 : α'.re = ‖α'‖ / ρ := by dsimp only [ρ]; field_simp [hα.ne', hαn.ne']
    rw [h1, Real.div_rpow hαn.le hρ_pos.le, div_eq_mul_inv, neg_div,
      Real.rpow_neg hρ_pos.le, inv_inv, mul_comm, ← neg_div]
  -- Apply unified Duhamel decomposition at α'!
  obtain ⟨E_lw, D_cut, D_lift₁, D_lift₂, R_s, hid, hElw_hs, hElw_bd, hDcut_hs, hDcut_bd,
    hDlift2_hs, hDlift2_bd, hRs_bd, hDlift1_rep⟩ := hdecomp hα hL
  -- Pass 2 HS bound on D_lift₁ via phase invariance + Pass 1 real collar HS bound!
  have hDlift1_hs : IsHS hS D_lift₁ ∧
      hsNorm hS D_lift₁ ≤ K_lift1 * ρ ^ (3 * ((n + 1 : ℕ) : ℝ) / 4 + 3) * L ^ (3 / 2 : ℝ) *
        ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4) := by
    let F1 : ℝ → (Space Ω →L[ℂ] Space Ω) := fun s =>
      if hs : s ∈ Ioc (0 : ℝ) (1 / 2) then
        (cHeatOp hS (((1 - s : ℝ) : ℂ) * α')
          (by rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
              exact mul_nonneg (by linarith [hs.2]) hα.le)).comp (R_s s)
      else 0
    let B_F : ℝ := C_col_hs * Real.sqrt (G.C_col + 1) * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 4) * C_d *
      ρ ^ (3 * ((n + 1 : ℕ) : ℝ) / 4 + 3) * L ^ (3 / 2 : ℝ) * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4)
    have h1 := hsNorm_bochner_integral_le measurableSet_Ioc hS (F := F1) (T := D_lift₁)
      (fun u => by
        rw [(hDlift1_rep u).2]
        exact setIntegral_congr_fun measurableSet_Ioc fun s hs => by
          simp only [F1, hs, ↓reduceDIte]; rfl)
      (fun u => (hDlift1_rep u).1.congr_fun (fun s hs => by
        simp only [F1, hs, ↓reduceDIte]; rfl) measurableSet_Ioc)
      (w := fun s => (Real.sqrt s)⁻¹) (Real.continuous_sqrt.measurable.inv)
      (fun s hs => inv_pos.mpr (Real.sqrt_pos.mpr hs.1))
      (integrableOn_inv_sqrt_Ioc (by norm_num)) (B_F := B_F) (by dsimp only [B_F]; have := G.hC_col; positivity) (fun s hs => by
        simp only [F1, hs, ↓reduceDIte]
        let z : ℂ := ((1 - s : ℝ) : ℂ) * α'
        have hz_re : z.re = (1 - s) * α'.re := by
          dsimp only [z]; rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        have hz_pos : 0 < z.re := by rw [hz_re]; exact mul_pos (by linarith [hs.2]) hα
        have hsq_z : Real.sqrt z.re ≤ G.r₁ / 8 :=
          (Real.sqrt_le_sqrt (by rw [hz_re]; nlinarith [hs.1, hα])).trans (hsq_re_le_L.trans hL)
        -- Apply Pass 1 real collar HS bound to H_{z.re} ∘ P_L!
        have hMsq_ge : Real.sqrt z.re ≤ (G.C_col + 1) * L := by
          have h1 : Real.sqrt z.re ≤ L := (Real.sqrt_le_sqrt (by rw [hz_re]; nlinarith [hs.1, hα])).trans hsq_re_le_L
          have h2 : 1 ≤ G.C_col + 1 := by linarith [G.hC_col]
          nlinarith [hL_pos]
        have hind_int : (∫ y, ‖((collarIndFun Ω L y : ℝ) : ℂ)‖ ^ 2 ∂dx Ω) ≤ (G.C_col + 1) * L :=
          (collarIndOp_sq_integral hΩ G hL_pos).trans (by nlinarith [hL_pos])
        have hreal := hreal_hs hz_pos hsq_z
          (Complex.continuous_ofReal.measurable.comp (measurable_collarIndFun Ω L))
          (fun x _ => by
            dsimp only [Function.comp_apply, collarIndFun]
            rw [Complex.norm_real, Real.norm_eq_abs]
            by_cases hx : sd Ω x ≤ L
            · simp [indicator_of_mem (show x ∈ {w | sd Ω w ≤ L} from hx)]
            · simp [indicator_of_notMem (show x ∉ {w | sd Ω w ≤ L} from hx)])
          hMsq_ge hind_int
        have hphase := isHS_cHeatOp_comp_iff_re hS hz_pos.le (collarIndOp hΩ L)
        have hHP_hs : IsHS hS ((cHeatOp hS z hz_pos.le).comp (collarIndOp hΩ L)) := hphase.1.mpr hreal.2.2.1
        have hHP_norm : hsNorm hS ((cHeatOp hS z hz_pos.le).comp (collarIndOp hΩ L)) ≤
            C_col_hs * Real.sqrt (G.C_col + 1) * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 4) *
              ρ ^ (((n + 1 : ℕ) : ℝ) / 4) * Real.sqrt L * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4) := by
          rw [hphase.2]
          refine hreal.2.2.2.trans ?_
          have hhalf : α'.re / 2 ≤ z.re := by rw [hz_re]; nlinarith [hs.2, hα]
          have hrp : z.re ^ (-((n + 1 : ℕ) : ℝ) / 4) ≤
              (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 4) * (ρ ^ (((n + 1 : ℕ) : ℝ) / 4) * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4)) := by
            rw [← hre_rpow]
            have hle := Real.rpow_le_rpow_of_nonpos (div_pos hα zero_lt_two) hhalf
              (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg (n + 1))) (by norm_num : (0 : ℝ) ≤ 4))
            refine hle.trans_eq ?_
            rw [Real.div_rpow hα.le zero_le_two, div_eq_mul_inv, neg_div,
              Real.rpow_neg zero_le_two, inv_inv, mul_comm, ← neg_div]
          rw [Real.sqrt_mul (by linarith [G.hC_col])]
          calc C_col_hs * (Real.sqrt (G.C_col + 1) * Real.sqrt L) * z.re ^ (-((n + 1 : ℕ) : ℝ) / 4)
              ≤ C_col_hs * (Real.sqrt (G.C_col + 1) * Real.sqrt L) *
                  ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 4) * (ρ ^ (((n + 1 : ℕ) : ℝ) / 4) * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4))) :=
                mul_le_mul_of_nonneg_left hrp (by positivity)
            _ = _ := by ring
        -- Factor cHeatOp z ∘ R_s s = (cHeatOp z ∘ P_L) ∘ R_s s!
        have hfac : (cHeatOp hS z hz_pos.le).comp (R_s s) =
            ((cHeatOp hS z hz_pos.le).comp (collarIndOp hΩ L)).comp (R_s s) := by
          rw [ContinuousLinearMap.comp_assoc, (hRs_bd s hs).2]
        rw [hfac]
        have hcomp := isHS_comp_right hS _ (R_s s) hHP_hs
        refine ⟨hcomp.1, hcomp.2.trans ?_⟩
        have hρ_sum : ρ ^ (((n + 1 : ℕ) : ℝ) / 4) * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) =
            ρ ^ (3 * ((n + 1 : ℕ) : ℝ) / 4 + 3) := by
          rw [← Real.rpow_add hρ_pos]; congr 1; ring
        have hL_sum : Real.sqrt L * L = L ^ (3 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hL_pos.ne']; congr 1; norm_num
        calc ‖R_s s‖ * hsNorm hS ((cHeatOp hS z hz_pos.le).comp (collarIndOp hΩ L))
            ≤ (C_d * (Real.sqrt s)⁻¹ * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3) * L) *
                (C_col_hs * Real.sqrt (G.C_col + 1) * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 4) *
                  ρ ^ (((n + 1 : ℕ) : ℝ) / 4) * Real.sqrt L * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4)) :=
              mul_le_mul (hRs_bd s hs).1 hHP_norm (hsNorm_nonneg _ _) (by positivity)
          _ = C_col_hs * Real.sqrt (G.C_col + 1) * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 4) * C_d *
                (ρ ^ (((n + 1 : ℕ) : ℝ) / 4) * ρ ^ (((n + 1 : ℕ) : ℝ) / 2 + 3)) *
                (Real.sqrt L * L) * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4) * (Real.sqrt s)⁻¹ := by ring
          _ = B_F * (Real.sqrt s)⁻¹ := by rw [hρ_sum, hL_sum])
    refine ⟨h1.1, h1.2.trans_eq ?_⟩
    rw [integral_inv_sqrt_Ioc_half]; dsimp only [B_F, K_lift1]; ring
  -- Combine B_col := E_lw + (D_lift₁ + D_lift₂)!
  let B_col : Space Ω →L[ℂ] Space Ω := E_lw + (D_lift₁ + D_lift₂)
  have hEq : E_base - H = D_cut + B_col.comp W_L := by
    refine ContinuousLinearMap.ext fun u => ?_
    have h1 := congrArg (fun X : Space Ω →L[ℂ] Space Ω => X u) hid
    change E_base u - E_lw (W_L u) - H u = D_cut u + (D_lift₁ (W_L u) + D_lift₂ (W_L u)) at h1
    change E_base u - H u = D_cut u + (E_lw (W_L u) + (D_lift₁ (W_L u) + D_lift₂ (W_L u)))
    rw [← sub_eq_zero] at h1 ⊢
    rw [← h1]; abel
  have hρ_mono : ρ ^ (((n + 1 : ℕ) : ℝ) / 4 + 3) ≤ ρ ^ (3 * ((n + 1 : ℕ) : ℝ) / 4 + 3) :=
    Real.rpow_le_rpow_of_exponent_le hρ_ge1 (by linarith [show (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by positivity])
  have hBcol_hs : IsHS hS B_col ∧
      hsNorm hS B_col ≤ C_p * ρ ^ (3 * ((n + 1 : ℕ) : ℝ) / 4 + 3) * L ^ (3 / 2 : ℝ) *
        ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4) := by
    have h12 := isHS_add hS hDlift1_hs.1 hDlift2_hs
    have hall := isHS_add hS hElw_hs h12.1
    refine ⟨hall.1, hall.2.trans ?_⟩
    have ha : hsNorm hS E_lw ≤ C_d * ρ ^ (3 * ((n + 1 : ℕ) : ℝ) / 4 + 3) * L ^ (3 / 2 : ℝ) * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4) :=
      hElw_bd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hρ_mono hCd_pos.le) (by positivity)) (by positivity))
    have hb : hsNorm hS D_lift₂ ≤ C_d * ρ ^ (3 * ((n + 1 : ℕ) : ℝ) / 4 + 3) * L ^ (3 / 2 : ℝ) * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4) :=
      hDlift2_bd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hρ_mono hCd_pos.le) (by positivity)) (by positivity))
    have hC_le : 2 * C_d + K_lift1 ≤ C_p := le_max_left _ _
    calc hsNorm hS E_lw + hsNorm hS (D_lift₁ + D_lift₂)
        ≤ hsNorm hS E_lw + (hsNorm hS D_lift₁ + hsNorm hS D_lift₂) := add_le_add le_rfl h12.2
      _ ≤ (2 * C_d + K_lift1) * (ρ ^ (3 * ((n + 1 : ℕ) : ℝ) / 4 + 3) * L ^ (3 / 2 : ℝ) * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4)) := by
          linarith [ha, hb, hDlift1_hs.2]
      _ ≤ C_p * (ρ ^ (3 * ((n + 1 : ℕ) : ℝ) / 4 + 3) * L ^ (3 / 2 : ℝ) * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_right hC_le (by positivity)
      _ = _ := by ring
  -- Unweighted HS bounds for E_base and H!
  have hEb_unw : IsHS hS E_base ∧
      hsNorm hS E_base ≤ C_p * ρ ^ (((n + 1 : ℕ) : ℝ) / 4) * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4) := by
    have h1 := hsNorm_heatParamBase_weighted_le hΩ hD hS G hα zero_lt_one (by positivity)
      (fun _ hx _ hy => norm_heatParamBase_one_le hΩ G hα hx hy)
      (m := fun _ => (1 : ℂ)) measurable_const zero_le_one (fun _ _ => by simp)
      (M_sq := vol + 1) (by positivity) (by simp [vol])
    have hid_op : mulMeasOp hΩ (m := fun _ => (1 : ℂ)) measurable_const zero_le_one (fun _ _ => by simp) =
        ContinuousLinearMap.id ℂ (Space Ω) := by
      refine ContinuousLinearMap.ext fun u => Lp.ext ?_
      filter_upwards [mulMeasOp_ae hΩ (m := fun _ => (1 : ℂ)) measurable_const zero_le_one (fun _ _ => by simp) u] with x hx
      simp [hx]
    have hEq_Eb : (mulMeasOp hΩ (m := fun _ => (1 : ℂ)) measurable_const zero_le_one (fun _ _ => by simp)).comp E_base = E_base := by
      rw [hid_op, ContinuousLinearMap.id_comp]
    dsimp only at h1
    rw [hEq_Eb] at h1
    refine ⟨h1.1, ?_⟩
    have h2 := h1.2.1; rw [one_mul] at h2
    refine h2.trans ?_
    have hC : C_b * Real.sqrt (vol + 1) ≤ C_p :=
      (by have : 0 ≤ Real.sqrt (C_h * B_g) := Real.sqrt_nonneg _; linarith :
          C_b * Real.sqrt (vol + 1) ≤ C_b * Real.sqrt (vol + 1) + Real.sqrt (C_h * B_g)).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    calc C_b * ρ ^ (((n + 1 : ℕ) : ℝ) / 4) * Real.sqrt (vol + 1) * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4)
        = (C_b * Real.sqrt (vol + 1)) * (ρ ^ (((n + 1 : ℕ) : ℝ) / 4) * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4)) := by ring
      _ ≤ C_p * (ρ ^ (((n + 1 : ℕ) : ℝ) / 4) * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_right hC (by positivity)
      _ = _ := by ring
  have hH_unw : IsHS hS H ∧
      hsNorm hS H ≤ C_p * ρ ^ (((n + 1 : ℕ) : ℝ) / 4) * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4) := by
    obtain ⟨hH_hs, hH_sq⟩ := hheat_hs hΩ hD hS hBg_pos hgrowth hα hre_le1
    refine ⟨hH_hs, ?_⟩
    have h1 : hsNorm hS H ≤ Real.sqrt (C_h * B_g) * ρ ^ (((n + 1 : ℕ) : ℝ) / 4) * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4) := by
      unfold hsNorm
      have hsq_rp : Real.sqrt ((α'.re) ^ (-((n + 1 : ℕ) : ℝ) / 2)) = (α'.re) ^ (-((n + 1 : ℕ) : ℝ) / 4) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hα.le]; congr 1; ring
      refine (Real.sqrt_le_sqrt hH_sq).trans_eq ?_
      rw [Real.sqrt_mul (by positivity), hsq_rp, hre_rpow]
      ring
    refine h1.trans ?_
    have hCb_pos : 0 < C_b := by dsimp only [C_b]; positivity
    have hC : Real.sqrt (C_h * B_g) ≤ C_p :=
      (le_add_of_nonneg_left (by positivity : 0 ≤ C_b * Real.sqrt (vol + 1))).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity)) (by positivity)
  -- Right-weighted by W_L HS bounds for E_base and H!
  have hcw_norm_int : (∫ z, ‖((collarWeight Ω L z : ℝ) : ℂ)‖ ^ 2 ∂dx Ω) ≤ (C_w + 1) * L := by
    have heq : (fun z => ‖((collarWeight Ω L z : ℝ) : ℂ)‖ ^ 2) = fun z => (collarWeight Ω L z) ^ 2 := by
      ext z; rw [Complex.norm_real, Real.norm_of_nonneg (collarWeight_pos Ω L z).le]
    rw [heq]; exact (hcw_int L hL_pos).trans (by nlinarith [hL_pos])
  have hEb_w : IsHS hS (E_base.comp W_L) ∧
      hsNorm hS (E_base.comp W_L) ≤ C_p * ρ ^ (((n + 1 : ℕ) : ℝ) / 4) * Real.sqrt L *
        ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4) := by
    have h1 := hsNorm_heatParamBase_weighted_le hΩ hD hS G hα zero_lt_one (by positivity)
      (fun _ hx _ hy => norm_heatParamBase_one_le hΩ G hα hx hy)
      (m := fun x => ((collarWeight Ω L x : ℝ) : ℂ))
      (Complex.continuous_ofReal.measurable.comp
        (((Collar.sd_cont Ω).measurable.pow_const 2).neg.div_const (16384 * L ^ 2) |>.exp))
      zero_le_one
      (fun x _ => by
        rw [Complex.norm_real, Real.norm_of_nonneg (collarWeight_pos Ω L x).le]
        exact collarWeight_le_one Ω L x)
      (M_sq := (C_w + 1) * L) (by positivity) hcw_norm_int
    refine ⟨h1.2.2.1, ?_⟩
    have h2 := h1.2.2.2; rw [one_mul, Real.sqrt_mul (by linarith [hCw_pos])] at h2
    refine h2.trans ?_
    have hC : C_b * Real.sqrt (C_w + 1) ≤ C_p :=
      (mul_le_mul_of_nonneg_right (by linarith [hCcol_pos] : C_b ≤ C_b + C_col_hs) (Real.sqrt_nonneg _)).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    calc C_b * ρ ^ (((n + 1 : ℕ) : ℝ) / 4) * (Real.sqrt (C_w + 1) * Real.sqrt L) * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4)
        = (C_b * Real.sqrt (C_w + 1)) * (ρ ^ (((n + 1 : ℕ) : ℝ) / 4) * Real.sqrt L * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4)) := by ring
      _ ≤ C_p * (ρ ^ (((n + 1 : ℕ) : ℝ) / 4) * Real.sqrt L * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_right hC (by positivity)
      _ = _ := by ring
  have hH_w : IsHS hS (H.comp W_L) ∧
      hsNorm hS (H.comp W_L) ≤ C_p * ρ ^ (((n + 1 : ℕ) : ℝ) / 4) * Real.sqrt L *
        ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4) := by
    have hMsq_ge : Real.sqrt α'.re ≤ (C_w + 1) * L := by nlinarith [hsq_re_le_L, hCw_pos, hL_pos]
    have hreal := hreal_hs hα (hsq_re_le_L.trans hL)
      (Complex.continuous_ofReal.measurable.comp
        (((Collar.sd_cont Ω).measurable.pow_const 2).neg.div_const (16384 * L ^ 2) |>.exp))
      (fun x _ => by
        dsimp only [Function.comp_apply]
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact collarWeight_le_one Ω L x)
      hMsq_ge hcw_norm_int
    have hphase := isHS_cHeatOp_comp_iff_re hS hα.le W_L
    refine ⟨hphase.1.mpr hreal.2.2.1, ?_⟩
    rw [hphase.2]
    refine hreal.2.2.2.trans ?_
    rw [Real.sqrt_mul (by linarith [hCw_pos]), hre_rpow]
    have hCb_pos : 0 < C_b := by dsimp only [C_b]; positivity
    have hC : C_col_hs * Real.sqrt (C_w + 1) ≤ C_p :=
      (mul_le_mul_of_nonneg_right (by linarith [hCb_pos] : C_col_hs ≤ C_b + C_col_hs)
        (Real.sqrt_nonneg _)).trans ((le_max_right _ _).trans (le_max_right _ _))
    calc C_col_hs * (Real.sqrt (C_w + 1) * Real.sqrt L) * (ρ ^ (((n + 1 : ℕ) : ℝ) / 4) * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4))
        = (C_col_hs * Real.sqrt (C_w + 1)) * (ρ ^ (((n + 1 : ℕ) : ℝ) / 4) * Real.sqrt L * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4)) := by ring
      _ ≤ C_p * (ρ ^ (((n + 1 : ℕ) : ℝ) / 4) * Real.sqrt L * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_right hC (by positivity)
      _ = _ := by ring
  refine ⟨D_cut, B_col, hEq, hDcut_hs, ?_, hBcol_hs.1, hBcol_hs.2,
    hEb_unw.1, hEb_unw.2, hH_unw.1, hH_unw.2, hEb_w.1, hEb_w.2, hH_w.1, hH_w.2⟩
  refine hDcut_bd.trans ?_
  have hKlift1_nn : 0 ≤ K_lift1 := by dsimp only [K_lift1]; have := G.hC_col; positivity
  have hCd_le : C_d ≤ C_p :=
    (by linarith [hCd_pos, hKlift1_nn] : C_d ≤ 2 * C_d + K_lift1).trans (le_max_left _ _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCd_le (by positivity)) (by positivity)

/-- **MAIN TRACE APPROXIMATION THEOREM (Operator Parametrix Replacement)**:
for EVERY `Domain Ω`, `Partition Ω D`, `BasisFor Ω D 0 S`, `HeatGeom Ω D`, continuous `ψ`,
and complex `α` with `0 < α.re` and `gaussLen α ≤ G.r₁ / 8`:
`‖Tr(ψ e^{-α A}) - ∫_Ω ψ(y) (∫_Ω (heatParamBase G (α/2) 1 x y)² dx) dy‖ ≤ C * M_ψ * ρ^{d+3} * L² * ‖α‖^{-d/2}`! -/
theorem exists_complex_heat_trace_param_approx {Ω D : Set (V (n + 1))} {S : Spectrum (n + 1)}
    (hΩ : Domain Ω) (hD : Partition Ω D) (hS : BasisFor Ω D 0 S) (G : HeatGeom Ω D) :
    ∃ C_tr : ℝ, 0 < C_tr ∧
      ∀ (ψ : Func (n + 1)) (hψ : Continuous ψ) {M_ψ : ℝ}, 0 ≤ M_ψ → (∀ x ∈ Ω, ‖ψ x‖ ≤ M_ψ) →
      ∀ {α : ℂ}, 0 < α.re → gaussLen α ≤ G.r₁ / 8 →
        ‖(∑' j, cHeatMul S α j * inner ℂ (modeVec hS j) (mulOp hΩ ψ hψ (modeVec hS j))) -
          (∫ y, ψ y * (∫ x, (heatParamBase G (α / 2) 1 x y) ^ 2 ∂dx Ω) ∂dx Ω)‖ ≤
          C_tr * M_ψ * (‖α‖ / α.re) ^ (n + 4) * (gaussLen α) ^ 2 *
            ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) := by
  obtain ⟨C_p, hCp_pos, hdiff⟩ := exists_complex_heatParam_diff_decomp hΩ hD hS G
  let C_tr : ℝ := 4 * C_p ^ 2 * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)
  refine ⟨C_tr, by dsimp only [C_tr]; positivity, fun ψ hψ {M_ψ} hMψ hψ_bd {α} hα hL => ?_⟩
  let α' : ℂ := α / 2
  have hα'_re : α'.re = α.re / 2 := by dsimp only [α']; simp
  have hα' : 0 < α'.re := by rw [hα'_re]; exact half_pos hα
  have hα0 : α ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hα; linarith
  have hαn : 0 < ‖α‖ := norm_pos_iff.mpr hα0
  have hα'n : ‖α'‖ = ‖α‖ / 2 := by dsimp only [α']; rw [norm_div, Complex.norm_ofNat]
  have hα'n_pos : 0 < ‖α'‖ := by rw [hα'n]; positivity
  have hρ_eq : ‖α'‖ / α'.re = ‖α‖ / α.re := by rw [hα'n, hα'_re]; field_simp [hα.ne']
  have hL'_sq : gaussLen α' ^ 2 = gaussLen α ^ 2 / 2 := by
    rw [gaussLen_sq_eq hα', gaussLen_sq_eq hα, hα'n, hα'_re]; field_simp [hα.ne']
  have hL'_le : gaussLen α' ≤ gaussLen α := by
    have hsq : gaussLen α' ^ 2 ≤ gaussLen α ^ 2 := by rw [hL'_sq]; linarith [sq_nonneg (gaussLen α)]
    exact le_of_sq_le_sq hsq (gaussLen_pos hα).le
  have hL'_r1 : gaussLen α' ≤ G.r₁ / 8 := hL'_le.trans hL
  have hL'_le1 : gaussLen α' ≤ 1 := hL'_r1.trans (by linarith [G.hr₁_one, G.hr₁])
  have hL'_pos : 0 < gaussLen α' := gaussLen_pos hα'
  -- Also check conj α' has identical re, norm, ρ, and gaussLen!
  have hcα' : 0 < (conj α').re := by simpa using hα'
  have hcL'_eq : gaussLen (conj α') = gaussLen α' := by unfold gaussLen; simp
  have hcL'_r1 : gaussLen (conj α') ≤ G.r₁ / 8 := by rwa [hcL'_eq]
  have hcρ_eq : ‖conj α'‖ / (conj α').re = ‖α'‖ / α'.re := by simp
  -- Apply Pass 2 decomposition to BOTH conj α' and α'!
  obtain ⟨D_c1, B_1, heq1, hDc1_hs, hDc1_bd, hB1_hs, hB1_bd, hE1_hs, hE1_bd, hH1_hs, hH1_bd,
    hE1w_hs, hE1w_bd, hH1w_hs, hH1w_bd⟩ := hdiff hcα' hcL'_r1
  obtain ⟨D_c2, B_2, heq2, hDc2_hs, hDc2_bd, hB2_hs, hB2_bd, hE2_hs, hE2_bd, hH2_hs, hH2_bd,
    hE2w_hs, hE2w_bd, hH2w_hs, hH2w_bd⟩ := hdiff hα' hL'_r1
  let W_L := collarWeightOp hΩ (gaussLen_pos hα')
  have hW_eq : collarWeightOp hΩ (gaussLen_pos hcα') = W_L := by
    refine ContinuousLinearMap.ext fun u => Lp.ext ?_
    filter_upwards [collarWeightOp_ae hΩ (gaussLen_pos hcα') u, collarWeightOp_ae hΩ (gaussLen_pos hα') u] with x h1 h2
    rw [h1, h2, hcL'_eq]
  rw [hW_eq] at heq1 hE1w_hs hE1w_bd hH1w_hs hH1w_bd
  let Mψ := mulOp hΩ ψ hψ
  have hMψ_norm : ‖Mψ‖ ≤ M_ψ := opNorm_mulOp_le hΩ hψ hMψ hψ_bd
  let H₁ := cHeatOp hS (conj α') hcα'.le
  let H₂ := cHeatOp hS α' hα'.le
  let E₁ := integralOp hΩ (continuous_heatParamBase_uncurry hΩ hD G (conj α') 1).measurable
    (by positivity : 0 ≤ 2 * (4 * Real.pi * ‖conj α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2))
    (fun _ hx _ hy => norm_heatParamBase_one_le hΩ G hcα' hx hy)
  let E₂ := integralOp hΩ (continuous_heatParamBase_uncurry hΩ hD G α' 1).measurable
    (by positivity : 0 ≤ 2 * (4 * Real.pi * ‖α'‖) ^ (-((n + 1 : ℕ) : ℝ) / 2))
    (fun _ hx _ hy => norm_heatParamBase_one_le hΩ G hα' hx hy)
  -- Identify the spectral heat trace with ∑' j, inner ℂ (H₁ e_j) (Mψ (H₂ e_j))!
  have htr_H : (∑' j, cHeatMul S α j * inner ℂ (modeVec hS j) (Mψ (modeVec hS j))) =
      ∑' j, inner ℂ (H₁ (modeVec hS j)) (Mψ (H₂ (modeVec hS j))) := by
    refine tsum_congr fun j => ?_
    have hmode : ∀ (w : ℂ) (hw : 0 ≤ w.re), cHeatOp hS w hw (modeVec hS j) = cHeatMul S w j • modeVec hS j := fun w hw => by
      apply (hilbertBasis hS).repr.injective; ext i
      change coeff hS (cHeatOp hS w hw (modeVec hS j)) i = coeff hS (cHeatMul S w j • modeVec hS j) i
      rw [coeff_cHeatOp, coeff_eq_inner, coeff_eq_inner, inner_smul_right]
      have ho := (orthonormal_iff_ite.mp (modeVec_orthonormal hS)) i j
      change cHeatMul S w i * inner ℂ (modeVec hS i) (modeVec hS j) =
        cHeatMul S w j * inner ℂ (modeVec hS i) (modeVec hS j)
      rw [ho]; split_ifs with hij
      · subst hij; rfl
      · simp
    dsimp only [H₁, H₂]
    rw [hmode (conj α') hcα'.le, hmode α' hα'.le, map_smul, inner_smul_left, inner_smul_right,
      cHeatMul_conj, starRingEnd_self_apply, ← mul_assoc, ← cHeatMul_add,
      show α' + α' = α by dsimp only [α']; ring]
  -- Identify the parametrix integral with ∑' j, inner ℂ (E₁ e_j) (Mψ (E₂ e_j))!
  have htr_E : (∫ y, ψ y * (∫ x, (heatParamBase G (α / 2) 1 x y) ^ 2 ∂dx Ω) ∂dx Ω) =
      ∑' j, inner ℂ (E₁ (modeVec hS j)) (Mψ (E₂ (modeVec hS j))) := by
    rw [trace_integralOp_mul hΩ hS hψ]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only; congr 1
    exact integral_congr_ae (Eventually.of_forall fun x => by
      dsimp only; rw [heatParamBase_conj G hα' zero_lt_one x y, sq])
  rw [htr_H, htr_E]
  -- Helper: summability of inner ℂ (A e_j) (B e_j) for any two HS operators A, B!
  have hsumm_in : ∀ (A B : Space Ω →L[ℂ] Space Ω), IsHS hS A → IsHS hS B →
      Summable fun j => inner ℂ (A (modeVec hS j)) (B (modeVec hS j)) := fun A B hA hB => by
    refine Summable.of_norm (((hA.add hB).div_const 2).of_nonneg_of_le (fun _ => norm_nonneg _) fun j => ?_)
    have h1 := norm_inner_le_norm (𝕜 := ℂ) (A (modeVec hS j)) (B (modeVec hS j))
    nlinarith [sq_nonneg (‖A (modeVec hS j)‖ - ‖B (modeVec hS j)‖)]
  -- Split ∑ ⟪H₁ e_j, Mψ (H₂ e_j)⟫ - ∑ ⟪E₁ e_j, Mψ (E₂ e_j)⟫ = -(T1 + T2 + T3 + T4)!
  have hME2_hs : IsHS hS (Mψ.comp E₂) := (isHS_comp_left hS Mψ E₂ hE2_hs).1
  have hMDc2_hs : IsHS hS (Mψ.comp D_c2) := (isHS_comp_left hS Mψ D_c2 hDc2_hs).1
  have hMB2_hs : IsHS hS (Mψ.comp B_2) := (isHS_comp_left hS Mψ B_2 hB2_hs).1
  have hB1W_hs : IsHS hS (B_1.comp W_L) := (isHS_comp_right hS B_1 W_L hB1_hs).1
  have hMB2W_hs : IsHS hS ((Mψ.comp B_2).comp W_L) := (isHS_comp_right hS _ W_L hMB2_hs).1
  have hMH2_hs : IsHS hS (Mψ.comp H₂) := (isHS_comp_left hS Mψ H₂ hH2_hs).1
  have hsplit : (∑' j, inner ℂ (E₁ (modeVec hS j)) (Mψ (E₂ (modeVec hS j)))) -
      (∑' j, inner ℂ (H₁ (modeVec hS j)) (Mψ (H₂ (modeVec hS j)))) =
      ((∑' j, inner ℂ (D_c1 (modeVec hS j)) ((Mψ.comp E₂) (modeVec hS j))) +
       (∑' j, inner ℂ ((B_1.comp W_L) (modeVec hS j)) ((Mψ.comp E₂) (modeVec hS j)))) +
      ((∑' j, inner ℂ (H₁ (modeVec hS j)) ((Mψ.comp D_c2) (modeVec hS j))) +
       (∑' j, inner ℂ (H₁ (modeVec hS j)) (((Mψ.comp B_2).comp W_L) (modeVec hS j)))) := by
    have hs1 := hsumm_in E₁ (Mψ.comp E₂) hE1_hs hME2_hs
    have hs2 := hsumm_in H₁ (Mψ.comp H₂) hH1_hs hMH2_hs
    have ht1 := hsumm_in D_c1 (Mψ.comp E₂) hDc1_hs hME2_hs
    have ht2 := hsumm_in (B_1.comp W_L) (Mψ.comp E₂) hB1W_hs hME2_hs
    have ht3 := hsumm_in H₁ (Mψ.comp D_c2) hH1_hs hMDc2_hs
    have ht4 := hsumm_in H₁ ((Mψ.comp B_2).comp W_L) hH1_hs hMB2W_hs
    change (∑' j, inner ℂ (E₁ (modeVec hS j)) ((Mψ.comp E₂) (modeVec hS j))) -
      (∑' j, inner ℂ (H₁ (modeVec hS j)) ((Mψ.comp H₂) (modeVec hS j))) = _
    rw [← Summable.tsum_sub hs1 hs2, ← Summable.tsum_add ht1 ht2, ← Summable.tsum_add ht3 ht4,
      ← Summable.tsum_add (ht1.add ht2) (ht3.add ht4)]
    refine tsum_congr fun j => ?_
    have h1 : E₁ (modeVec hS j) = H₁ (modeVec hS j) + (D_c1 (modeVec hS j) + (B_1.comp W_L) (modeVec hS j)) := by
      have h := congrArg (fun X : Space Ω →L[ℂ] Space Ω => X (modeVec hS j)) heq1
      change E₁ (modeVec hS j) - H₁ (modeVec hS j) = D_c1 (modeVec hS j) + (B_1.comp W_L) (modeVec hS j) at h
      rw [← sub_eq_zero] at h ⊢; rw [← h]; abel
    have h2 : E₂ (modeVec hS j) = H₂ (modeVec hS j) + (D_c2 (modeVec hS j) + (B_2.comp W_L) (modeVec hS j)) := by
      have h := congrArg (fun X : Space Ω →L[ℂ] Space Ω => X (modeVec hS j)) heq2
      change E₂ (modeVec hS j) - H₂ (modeVec hS j) = D_c2 (modeVec hS j) + (B_2.comp W_L) (modeVec hS j) at h
      rw [← sub_eq_zero] at h ⊢; rw [← h]; abel
    simp only [ContinuousLinearMap.comp_apply]
    rw [h1, inner_add_left, inner_add_left, h2, map_add, map_add, inner_add_right, inner_add_right]
    simp only [ContinuousLinearMap.comp_apply]
    ring
  rw [norm_sub_rev, hsplit]
  -- Bound each of the 4 terms by C_p² * M_ψ * ρ^{n+4} * (L')² * ‖α'‖^{-d/2}!
  let ρ : ℝ := ‖α‖ / α.re
  have hρ_ge1 : 1 ≤ ρ := by dsimp only [ρ]; rw [one_le_div hα]; exact Complex.re_le_norm α
  have hρ_pos : 0 < ρ := by linarith
  have hα'n_le1 : ‖α'‖ ≤ 1 := by
    have h1 : ‖α'‖ ≤ gaussLen α' ^ 2 := by
      rw [gaussLen_sq_eq hα']
      exact le_mul_of_one_le_right hα'n_pos.le (by rw [hρ_eq]; exact hρ_ge1)
    exact h1.trans (by nlinarith [hL'_le1, hL'_pos])
  have hcut_aux : ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * ρ ^ (((n + 1 : ℕ) : ℝ) / 4) *
      gaussLen α' ^ 4 * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4) ≤
      ρ ^ (n + 4) * gaussLen α' ^ 2 * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) := by
    have h1 : ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * ρ ^ (((n + 1 : ℕ) : ℝ) / 4) ≤ ρ ^ (n + 4) := by
      rw [← Real.rpow_add hρ_pos, ← Real.rpow_natCast ρ (n + 4)]
      exact Real.rpow_le_rpow_of_exponent_le hρ_ge1 (by push_cast; linarith)
    have h2 : gaussLen α' ^ 4 ≤ gaussLen α' ^ 2 := by
      rw [show (4 : ℕ) = 2 + 2 by omega, pow_add]
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hL'_pos.le hL'_le1)
    have h3 : ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4) ≤ ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_ge hα'n_pos hα'n_le1 (by linarith [show (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by positivity])
    exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by positivity) (by positivity)
  have hcol_aux : ρ ^ (3 * ((n + 1 : ℕ) : ℝ) / 4 + 3) * ρ ^ (((n + 1 : ℕ) : ℝ) / 4) *
      (gaussLen α' ^ (3 / 2 : ℝ) * Real.sqrt (gaussLen α')) *
      (‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4) * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4)) =
      ρ ^ (n + 4) * gaussLen α' ^ 2 * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) := by
    have h1 : ρ ^ (3 * ((n + 1 : ℕ) : ℝ) / 4 + 3) * ρ ^ (((n + 1 : ℕ) : ℝ) / 4) = ρ ^ (n + 4) := by
      rw [← Real.rpow_add hρ_pos, ← Real.rpow_natCast ρ (n + 4)]; congr 1; push_cast; ring
    have h2 : gaussLen α' ^ (3 / 2 : ℝ) * Real.sqrt (gaussLen α') = gaussLen α' ^ 2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hL'_pos, ← Real.rpow_natCast _ 2]; congr 1; norm_num
    have h3 : ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4) * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4) = ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) := by
      rw [← Real.rpow_add hα'n_pos]; congr 1; ring
    rw [h1, h2, h3]
  have hinner_cs : ∀ (A B : Space Ω →L[ℂ] Space Ω), IsHS hS A → IsHS hS B →
      ‖∑' j, inner ℂ (A (modeVec hS j)) (B (modeVec hS j))‖ ≤ hsNorm hS A * hsNorm hS B := fun A B hA hB => by
    have hrew : (fun j => inner ℂ (A (modeVec hS j)) (B (modeVec hS j))) =
        fun j => inner ℂ (modeVec hS j) ((A.adjoint.comp B) (modeVec hS j)) := by
      ext j; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    rw [hrew]
    have hA_adj := isHS_adjoint hS A hA
    have hbd := (trace_comp_hs_bound hS A.adjoint B hA_adj.1 hB).2
    have hAeq : hsNorm hS A.adjoint = hsNorm hS A := by unfold hsNorm; rw [hA_adj.2]
    rwa [hAeq] at hbd
  let B_unit : ℝ := C_p ^ 2 * M_ψ * ρ ^ (n + 4) * gaussLen α' ^ 2 * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 2)
  have ht1 : ‖∑' j, inner ℂ (D_c1 (modeVec hS j)) ((Mψ.comp E₂) (modeVec hS j))‖ ≤ B_unit := by
    refine (hinner_cs D_c1 (Mψ.comp E₂) hDc1_hs hME2_hs).trans ?_
    rw [hcρ_eq, hρ_eq, hcL'_eq] at hDc1_bd
    rw [hρ_eq] at hE2_bd
    have hME2 := (isHS_comp_left hS Mψ E₂ hE2_hs).2.trans
      (mul_le_mul hMψ_norm hE2_bd (hsNorm_nonneg _ _) hMψ)
    calc hsNorm hS D_c1 * hsNorm hS (Mψ.comp E₂)
        ≤ (C_p * ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * gaussLen α' ^ 4) *
            (M_ψ * (C_p * ρ ^ (((n + 1 : ℕ) : ℝ) / 4) * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4))) :=
          mul_le_mul hDc1_bd hME2 (hsNorm_nonneg _ _) (by positivity)
      _ = (C_p ^ 2 * M_ψ) * (ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * ρ ^ (((n + 1 : ℕ) : ℝ) / 4) *
            gaussLen α' ^ 4 * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4)) := by ring
      _ ≤ (C_p ^ 2 * M_ψ) * (ρ ^ (n + 4) * gaussLen α' ^ 2 * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hcut_aux (by positivity)
      _ = B_unit := by dsimp only [B_unit]; ring
  have ht2 : ‖∑' j, inner ℂ ((B_1.comp W_L) (modeVec hS j)) ((Mψ.comp E₂) (modeVec hS j))‖ ≤ B_unit := by
    refine (trace_inner_right_weight_left hS hB1_hs hME2_hs (collarWeightOp_adjoint hΩ (gaussLen_pos hα'))).trans ?_
    rw [ContinuousLinearMap.comp_assoc]
    rw [hcρ_eq, hρ_eq, hcL'_eq, Complex.norm_conj] at hB1_bd
    rw [hρ_eq] at hE2w_bd
    have hME2w := (isHS_comp_left hS Mψ (E₂.comp W_L) hE2w_hs).2.trans
      (mul_le_mul hMψ_norm hE2w_bd (hsNorm_nonneg _ _) hMψ)
    calc hsNorm hS B_1 * hsNorm hS (Mψ.comp (E₂.comp W_L))
        ≤ (C_p * ρ ^ (3 * ((n + 1 : ℕ) : ℝ) / 4 + 3) * gaussLen α' ^ (3 / 2 : ℝ) * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4)) *
            (M_ψ * (C_p * ρ ^ (((n + 1 : ℕ) : ℝ) / 4) * Real.sqrt (gaussLen α') * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4))) :=
          mul_le_mul hB1_bd hME2w (hsNorm_nonneg _ _) (by positivity)
      _ = (C_p ^ 2 * M_ψ) * (ρ ^ (3 * ((n + 1 : ℕ) : ℝ) / 4 + 3) * ρ ^ (((n + 1 : ℕ) : ℝ) / 4) *
            (gaussLen α' ^ (3 / 2 : ℝ) * Real.sqrt (gaussLen α')) *
            (‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4) * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4))) := by ring
      _ = B_unit := by rw [hcol_aux]; dsimp only [B_unit]; ring
  have ht3 : ‖∑' j, inner ℂ (H₁ (modeVec hS j)) ((Mψ.comp D_c2) (modeVec hS j))‖ ≤ B_unit := by
    refine (hinner_cs H₁ (Mψ.comp D_c2) hH1_hs hMDc2_hs).trans ?_
    rw [hcρ_eq, hρ_eq, Complex.norm_conj] at hH1_bd
    rw [hρ_eq] at hDc2_bd
    have hMDc2 := (isHS_comp_left hS Mψ D_c2 hDc2_hs).2.trans
      (mul_le_mul hMψ_norm hDc2_bd (hsNorm_nonneg _ _) hMψ)
    calc hsNorm hS H₁ * hsNorm hS (Mψ.comp D_c2)
        ≤ (C_p * ρ ^ (((n + 1 : ℕ) : ℝ) / 4) * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4)) *
            (M_ψ * (C_p * ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * gaussLen α' ^ 4)) :=
          mul_le_mul hH1_bd hMDc2 (hsNorm_nonneg _ _) (by positivity)
      _ = (C_p ^ 2 * M_ψ) * (ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * ρ ^ (((n + 1 : ℕ) : ℝ) / 4) *
            gaussLen α' ^ 4 * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4)) := by ring
      _ ≤ (C_p ^ 2 * M_ψ) * (ρ ^ (n + 4) * gaussLen α' ^ 2 * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hcut_aux (by positivity)
      _ = B_unit := by dsimp only [B_unit]; ring
  have ht4 : ‖∑' j, inner ℂ (H₁ (modeVec hS j)) (((Mψ.comp B_2).comp W_L) (modeVec hS j))‖ ≤ B_unit := by
    refine (trace_inner_right_weight_right hS hH1_hs hMB2_hs (collarWeightOp_adjoint hΩ (gaussLen_pos hα'))).trans ?_
    rw [hcρ_eq, hρ_eq, hcL'_eq, Complex.norm_conj] at hH1w_bd
    rw [hρ_eq] at hB2_bd
    have hMB2 := (isHS_comp_left hS Mψ B_2 hB2_hs).2.trans
      (mul_le_mul hMψ_norm hB2_bd (hsNorm_nonneg _ _) hMψ)
    calc hsNorm hS (H₁.comp W_L) * hsNorm hS (Mψ.comp B_2)
        ≤ (C_p * ρ ^ (((n + 1 : ℕ) : ℝ) / 4) * Real.sqrt (gaussLen α') * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4)) *
            (M_ψ * (C_p * ρ ^ (3 * ((n + 1 : ℕ) : ℝ) / 4 + 3) * gaussLen α' ^ (3 / 2 : ℝ) * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4))) :=
          mul_le_mul hH1w_bd hMB2 (hsNorm_nonneg _ _) (by positivity)
      _ = (C_p ^ 2 * M_ψ) * (ρ ^ (3 * ((n + 1 : ℕ) : ℝ) / 4 + 3) * ρ ^ (((n + 1 : ℕ) : ℝ) / 4) *
            (gaussLen α' ^ (3 / 2 : ℝ) * Real.sqrt (gaussLen α')) *
            (‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4) * ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 4))) := by ring
      _ = B_unit := by rw [hcol_aux]; dsimp only [B_unit]; ring
  have h4B : 4 * B_unit ≤ C_tr * M_ψ * ρ ^ (n + 4) * gaussLen α ^ 2 * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) := by
    have hα'_rp : ‖α'‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) =
        (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) := by
      rw [hα'n, Real.div_rpow hαn.le zero_le_two, div_eq_mul_inv, neg_div,
        Real.rpow_neg zero_le_two, inv_inv, mul_comm, ← neg_div]
    dsimp only [B_unit, C_tr]
    rw [hα'_rp, hL'_sq]
    have hle : gaussLen α ^ 2 / 2 ≤ gaussLen α ^ 2 := by linarith [sq_nonneg (gaussLen α)]
    calc 4 * (C_p ^ 2 * M_ψ * ρ ^ (n + 4) * (gaussLen α ^ 2 / 2) *
            ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2)))
        = (4 * C_p ^ 2 * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) * M_ψ * ρ ^ (n + 4) *
            ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2)) * (gaussLen α ^ 2 / 2) := by ring
      _ ≤ (4 * C_p ^ 2 * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) * M_ψ * ρ ^ (n + 4) *
            ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2)) * gaussLen α ^ 2 :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = _ := by ring
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))).trans
    (by linarith [ht1, ht2, ht3, ht4, h4B])

end Weyl.Dyn
