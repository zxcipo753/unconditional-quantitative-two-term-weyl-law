module

public import TwoTermWeylLawLean.R10DynPacketAux
public import TwoTermWeylLawLean.R10DynTauber

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal BigOperators ComplexConjugate ComplexInnerProductSpace SchwartzMap

namespace Weyl.Dyn

open Dirichlet Boundary MeasureId GaussDiv

variable {d n : ℕ}

/-! ## Section 1: Global `L²`, `liftWall`, continuity, differentiation, and logarithmic helpers -/

/-- Continuity of a finite sum of continuous functions (Mathlib-version independent). -/
theorem continuous_sum_finset {α ι E : Type*} [TopologicalSpace α] [TopologicalSpace E]
    [AddCommMonoid E] [ContinuousAdd E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Evaluation of a finite sum of continuous linear maps. -/
theorem clm_sum_apply {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ι) (L : ι → (E →L[ℝ] F)) (v : E) :
    (∑ i ∈ s, L i) v = ∑ i ∈ s, L i v := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- Elementary log-vs-power bound: for all `r > 0` and `h > 0`, `Real.log h⁻¹ ≤ h ^ (-r) / r`. -/
theorem log_inv_le_rpow_div {r h : ℝ} (hr : 0 < r) (hh : 0 < h) :
    Real.log h⁻¹ ≤ h ^ (-r) / r := by
  have h1 : Real.log ((h⁻¹) ^ r) ≤ (h⁻¹) ^ r - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (inv_pos.mpr hh) r)
  rw [Real.log_rpow (inv_pos.mpr hh)] at h1
  have h2 : (h⁻¹) ^ r = h ^ (-r) := by
    rw [Real.inv_rpow hh.le, Real.rpow_neg hh.le]
  rw [h2] at h1
  rw [le_div_iff₀ hr]
  linarith only [h1]

/-- Whole-space `L²` norm identity for `freeWave`: `∫ ‖freeWave h y p t₀ F t x‖² = normL2S F ^ 2`. -/
theorem freeWave_L2_sq {h : ℝ} (hh : 0 < h) (y p : V d) (t₀ : ℝ)
    (F : 𝓢(V d, ℂ)) (t : ℝ) :
    Integrable (fun x : V d => ‖freeWave h y p t₀ F t x‖ ^ 2) volume ∧
    (∫ x : V d, ‖freeWave h y p t₀ F t x‖ ^ 2) = normL2S F ^ 2 := by
  let δ : ℝ := Real.sqrt h
  have hδ : 0 < δ := Real.sqrt_pos.mpr hh
  let c : V d := y + (2 * (t - t₀)) • p
  have hpt : ∀ x : V d, ‖freeWave h y p t₀ F t x‖ ^ 2 =
      δ ^ (-(d : ℝ)) * ‖freeEvol (t - t₀) F (δ⁻¹ • (x - c))‖ ^ 2 := fun x => by
    unfold freeWave
    rw [norm_mul, norm_mul, Complex.norm_real,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_of_nonneg (Real.rpow_nonneg hδ.le _), mul_pow,
      ← Real.rpow_natCast (δ ^ _), ← Real.rpow_mul hδ.le]
    have hsub : x - y - (2 * (t - t₀)) • p = x - c := by dsimp only [c]; abel
    rw [hsub]
    congr 2; ring
  have hF_sq_int : Integrable (fun Z : V d => ‖freeEvol (t - t₀) F Z‖ ^ 2) volume :=
    ((freeEvol (t - t₀) F).memLp 2 (by norm_num)).norm.integrable_sq
  have hint : Integrable (fun x : V d => ‖freeWave h y p t₀ F t x‖ ^ 2) volume := by
    simp_rw [hpt]
    exact ((hF_sq_int.comp_smul (inv_ne_zero hδ.ne')).comp_sub_right c).const_mul _
  refine ⟨hint, ?_⟩
  simp_rw [hpt]
  rw [integral_const_mul]
  have hshift := MeasureTheory.integral_add_left_eq_self (μ := volume)
    (fun u : V d => ‖freeEvol (t - t₀) F (δ⁻¹ • (u - c))‖ ^ 2) c
  rw [← hshift]
  have hscale := Measure.integral_comp_smul (μ := (volume : Measure (V d)))
    (fun u : V d => ‖freeEvol (t - t₀) F (δ⁻¹ • (c + u - c))‖ ^ 2) δ
  rw [finrank_euclideanSpace_fin, abs_inv, abs_of_pos (pow_pos hδ d)] at hscale
  have h1 : (∫ Z : V d, ‖freeEvol (t - t₀) F (δ⁻¹ • (c + δ • Z - c))‖ ^ 2) =
      ∫ Z : V d, ‖freeEvol (t - t₀) F Z‖ ^ 2 := by
    refine integral_congr_ae (Eventually.of_forall fun Z => ?_)
    dsimp only
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hδ.ne', one_smul]
  rw [h1] at hscale
  have hinv : (∫ u : V d, ‖freeEvol (t - t₀) F (δ⁻¹ • (c + u - c))‖ ^ 2) =
      δ ^ d * ∫ Z : V d, ‖freeEvol (t - t₀) F Z‖ ^ 2 := by
    rw [hscale, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_pos hδ d).ne', one_mul]
  rw [hinv, ← mul_assoc, Real.rpow_neg hδ.le, Real.rpow_natCast,
    inv_mul_cancel₀ (pow_pos hδ d).ne', one_mul, norm_L2_sq_freeEvol, normL2S_sq]

/-- `L²(Ω)` norm bound from a uniform pointwise bound on `Ω`. -/
theorem norm_toLp_le_of_bound {Ω : Set (V d)} (hΩ : Domain Ω) {f : Func d}
    (hf : MemLp f 2 (dx Ω)) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ x ∈ Ω, ‖f x‖ ≤ M) :
    ‖hf.toLp f‖ ≤ Real.sqrt (vol Ω) * M := by
  have hvol_nn : 0 ≤ vol Ω := measureReal_nonneg
  have hsq : ‖hf.toLp f‖ ^ 2 ≤ (Real.sqrt (vol Ω) * M) ^ 2 := by
    have hnorm : ‖hf.toLp f‖ ^ 2 = ∫ x in Ω, ‖f x‖ ^ 2 := by
      have h1 : ‖hf.toLp f‖ ^ 2 = (inner ℂ (hf.toLp f) (hf.toLp f)).re := by
        rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
          Complex.ofReal_re]
      rw [h1, inner_pair, pair_congr hf.coeFn_toLp hf.coeFn_toLp]
      unfold pair dx
      have hint : Integrable (fun y => f y * conj (f y)) (volume.restrict Ω) :=
        hf.integrable_mul hf.star
      rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [Complex.reCLM_apply, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hnorm, mul_pow, Real.sq_sqrt hvol_nn]
    have hfi : IntegrableOn (fun x => ‖f x‖ ^ 2) Ω volume := hf.integrable_norm_pow (by norm_num)
    have hci : IntegrableOn (fun _ : V d => M ^ 2) Ω volume :=
      integrableOn_const (hs := hΩ.2.2.2.1.measure_lt_top.ne)
    calc (∫ x in Ω, ‖f x‖ ^ 2)
        ≤ ∫ _x in Ω, M ^ 2 := setIntegral_mono_on hfi hci hΩ.2.2.1.measurableSet fun x hx =>
            pow_le_pow_left₀ (norm_nonneg _) (hb x hx) 2
      _ = vol Ω * M ^ 2 := by rw [setIntegral_const, smul_eq_mul]; rfl
  nlinarith [norm_nonneg (hf.toLp f), mul_nonneg (Real.sqrt_nonneg (vol Ω)) hM]

/-- Linearity of `wallTraceVal Ω w` under addition of smooth functions. -/
theorem wallTraceVal_add (Ω : Set (V d)) (w : Wall) {f g : Func d}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (y : V d) :
    wallTraceVal Ω w (fun x => f x + g x) y = wallTraceVal Ω w f y + wallTraceVal Ω w g y := by
  cases w with
  | dirichlet => rfl
  | neumann =>
    change fderiv ℝ (f + g) y (normal Ω y) =
      fderiv ℝ f y (normal Ω y) + fderiv ℝ g y (normal Ω y)
    rw [((hf.differentiable (by simp) y).hasFDerivAt.add (hg.differentiable (by simp) y).hasFDerivAt).fderiv]
    rfl

/-- Linearity of `wallTraceVal Ω w` under scalar multiplication of smooth functions. -/
theorem wallTraceVal_const_mul (Ω : Set (V d)) (w : Wall) (c : ℂ) {f : Func d}
    (hf : ContDiff ℝ ∞ f) (y : V d) :
    wallTraceVal Ω w (fun x => c * f x) y = c * wallTraceVal Ω w f y := by
  cases w with
  | dirichlet => rfl
  | neumann =>
    change fderiv ℝ (fun x => c * f x) y (normal Ω y) = c * fderiv ℝ f y (normal Ω y)
    rw [((hf.differentiable (by simp) y).hasFDerivAt.const_mul c).fderiv]
    rfl

/-- Linearity of `wallTraceVal Ω w` under finite sums of smooth functions. -/
theorem wallTraceVal_finset_sum {ι : Type*} (s : Finset ι) (Ω : Set (V d)) (w : Wall)
    (f : ι → Func d) (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) (y : V d) :
    wallTraceVal Ω w (fun x => ∑ i ∈ s, f i x) y = ∑ i ∈ s, wallTraceVal Ω w (f i) y := by
  classical
  induction s using Finset.induction with
  | empty =>
    cases w with
    | dirichlet => simp [wallTraceVal]
    | neumann => change fderiv ℝ (fun _ => (0 : ℂ)) y (normal Ω y) = 0; simp
  | insert a s ha ih =>
    have hfa : ContDiff ℝ ∞ (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ContDiff ℝ ∞ (fun x => ∑ i ∈ s, f i x) :=
      ContDiff.sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [heq, wallTraceVal_add Ω w hfa hfs y, Finset.sum_insert ha,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Linearity of `liftWall Ω r_c hr_c w` under addition, scalar multiplication, and finite sums. -/
theorem liftWall_add (Ω : Set (V d)) {r_c : ℝ} (hr_c : 0 < r_c) (w : Wall) {f g : Func d}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : V d) :
    liftWall Ω r_c hr_c w (fun z => f z + g z) x =
      liftWall Ω r_c hr_c w f x + liftWall Ω r_c hr_c w g x := by
  unfold liftWall
  split_ifs
  · rw [wallTraceVal_add Ω w hf hg, mul_add]
  · simp

theorem liftWall_const_mul (Ω : Set (V d)) {r_c : ℝ} (hr_c : 0 < r_c) (w : Wall) (c : ℂ) {f : Func d}
    (hf : ContDiff ℝ ∞ f) (x : V d) :
    liftWall Ω r_c hr_c w (fun z => c * f z) x = c * liftWall Ω r_c hr_c w f x := by
  unfold liftWall
  split_ifs
  · rw [wallTraceVal_const_mul Ω w c hf]; ring
  · simp

theorem liftWall_finset_sum {ι : Type*} (s : Finset ι) (Ω : Set (V d)) {r_c : ℝ} (hr_c : 0 < r_c)
    (w : Wall) (f : ι → Func d) (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) (x : V d) :
    liftWall Ω r_c hr_c w (fun z => ∑ i ∈ s, f i z) x =
      ∑ i ∈ s, liftWall Ω r_c hr_c w (f i) x := by
  unfold liftWall
  split_ifs
  · rw [wallTraceVal_finset_sum s Ω w f hf, Finset.mul_sum]
  · simp

/-- Linearity of `lap` under addition, scalar multiplication, and finite sums of smooth functions. -/
theorem lap_add {f g : Func d} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : V d) :
    lap (fun z => f z + g z) x = lap f x + lap g x := by
  rw [lap_eq_sum_partialAt (hf.add hg) x, lap_eq_sum_partialAt hf x, lap_eq_sum_partialAt hg x,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp1 : partialAt i (fun z => f z + g z) = fun z => partialAt i f z + partialAt i g z := by
    ext z; change fderiv ℝ (f + g) z (axis i) = _
    rw [((hf.differentiable (by simp) z).hasFDerivAt.add (hg.differentiable (by simp) z).hasFDerivAt).fderiv]; rfl
  rw [hp1]; change fderiv ℝ (partialAt i f + partialAt i g) x (axis i) = _
  rw [(((smooth_partial hf i).differentiable (by simp) x).hasFDerivAt.add
    ((smooth_partial hg i).differentiable (by simp) x).hasFDerivAt).fderiv]; rfl

theorem lap_const_mul (c : ℂ) {f : Func d} (hf : ContDiff ℝ ∞ f) (x : V d) :
    lap (fun z => c * f z) x = c * lap f x := by
  rw [lap_eq_sum_partialAt (contDiff_const.mul hf) x, lap_eq_sum_partialAt hf x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp1 : partialAt i (fun z => c * f z) = fun z => c * partialAt i f z := by
    ext z; change fderiv ℝ (fun w => c * f w) z (axis i) = _
    rw [((hf.differentiable (by simp) z).hasFDerivAt.const_mul c).fderiv]; rfl
  rw [hp1]; change fderiv ℝ (fun z => c * partialAt i f z) x (axis i) = _
  rw [(((smooth_partial hf i).differentiable (by simp) x).hasFDerivAt.const_mul c).fderiv]; rfl

theorem lap_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Func d)
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) (x : V d) :
    lap (fun z => ∑ i ∈ s, f i z) x = ∑ i ∈ s, lap (f i) x := by
  classical
  induction s using Finset.induction with
  | empty =>
    have h0 : lap (fun _ : V d => (0 : ℂ)) x = 0 := by
      rw [lap_eq_sum_partialAt contDiff_const x]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hp : partialAt i (fun _ : V d => (0 : ℂ)) = fun _ => 0 := by
        ext z; change fderiv ℝ (fun _ => (0 : ℂ)) z (axis i) = 0; simp
      rw [hp]; change fderiv ℝ (fun _ => (0 : ℂ)) x (axis i) = 0; simp
    simpa using h0
  | insert a s ha ih =>
    have hfa : ContDiff ℝ ∞ (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ContDiff ℝ ∞ (fun z => ∑ i ∈ s, f i z) :=
      ContDiff.sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun z => ∑ i ∈ insert a s, f i z) = fun z => f a z + ∑ i ∈ s, f i z :=
      funext fun z => Finset.sum_insert ha
    rw [heq, lap_add hfa hfs x, Finset.sum_insert ha,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Continuity in time `t` of `freeWave h y p t₀ F t x`. -/
theorem continuous_freeWave_time {h : ℝ} (hh : 0 < h) (y p : V d) (t₀ : ℝ)
    (F : 𝓢(V d, ℂ)) (x : V d) :
    Continuous (fun t : ℝ => freeWave h y p t₀ F t x) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_freeWave hh y p t₀ F t x).continuousAt

/-- Continuity in time `t` of `lap (freeWave h y p t₀ F t) x`. -/
theorem continuous_lap_freeWave_time {h : ℝ} (hh : 0 < h) (y p : V (n + 1)) (t₀ : ℝ)
    (F : 𝓢(V (n + 1), ℂ)) (x : V (n + 1)) :
    Continuous (fun t : ℝ => lap (freeWave h y p t₀ F t) x) := by
  have hci : Complex.I * (h : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hh.ne')
  have heq : (fun t : ℝ => lap (freeWave h y p t₀ F t) x) =
      fun t => (Complex.I * (h : ℂ))⁻¹ * (Complex.I * (h : ℂ) * lap (freeWave h y p t₀ F t) x) :=
    funext fun t => by rw [← mul_assoc, inv_mul_cancel₀ hci, one_mul]
  rw [heq]
  simp_rw [mul_lap_freeWave hh y p t₀ F _ x]
  refine continuous_const.mul ((continuous_const.mul (continuous_freeWave_time hh y p t₀ F x)).add
    (continuous_const.mul (continuous_sum_finset _ fun i _ =>
      continuous_const.mul (continuous_freeWave_time hh y p t₀ (coordDeriv i F) x))) |>.add
    (continuous_const.mul (continuous_sum_finset _ fun i _ =>
      continuous_freeWave_time hh y p t₀ (coordDeriv i (coordDeriv i F)) x)))

/-- Pointwise 2nd-order chain/Leibniz formula for `partialAt i (partialAt i g) x` when
`g =ᶠ[𝓝 x] fun z => a z * f (r z)` with `a`, `r` smooth at `x` and `f` smooth at `r x`. -/
private theorem partialAt_two_mul_comp_eq {x : V (n + 1)} {g a f : Func (n + 1)}
    {r : V (n + 1) → V (n + 1)}
    (ha : ContDiffAt ℝ ∞ a x) (hr : ContDiffAt ℝ ∞ r x) (hf : ContDiffAt ℝ ∞ f (r x))
    (hg : g =ᶠ[𝓝 x] fun z => a z * f (r z)) (i : Fin (n + 1)) :
    let dr : V (n + 1) → V (n + 1) := fun z => fderiv ℝ r z (axis i)
    let ddr : V (n + 1) := fderiv ℝ dr x (axis i)
    partialAt i (partialAt i g) x =
      partialAt i (partialAt i a) x * f (r x) +
      2 * partialAt i a x * (∑ k : Fin (n + 1), ((dr x k : ℝ) : ℂ) * partialAt k f (r x)) +
      a x * ((∑ k : Fin (n + 1), ((ddr k : ℝ) : ℂ) * partialAt k f (r x)) +
        ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
          ((dr x k * dr x l : ℝ) : ℂ) * partialAt l (partialAt k f) (r x)) := by
  intro dr ddr
  have ha_ev : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 1 a z :=
    (ha.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).eventually (by simp)
  have hr_ev : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 1 r z :=
    (hr.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).eventually (by simp)
  have hf_ev : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 1 f (r z) :=
    hr.continuousAt.eventually ((hf.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).eventually (by simp))
  have hcomp_deriv : ∀ {z : V (n + 1)}, ContDiffAt ℝ 1 r z → ContDiffAt ℝ 1 f (r z) →
      partialAt i (fun w => f (r w)) z = ∑ k : Fin (n + 1), ((dr z k : ℝ) : ℂ) * partialAt k f (r z) := fun {z} hrz hfz => by
    change fderiv ℝ (f ∘ r) z (axis i) = _
    rw [((hfz.differentiableAt (by simp)).hasFDerivAt.comp z (hrz.differentiableAt (by simp)).hasFDerivAt).fderiv]
    change fderiv ℝ f (r z) (dr z) = _
    have hexp : dr z = ∑ k : Fin (n + 1), (dr z k) • axis k := by
      ext m; simp [axis, EuclideanSpace.single, Pi.single_apply]
    conv_lhs => rw [hexp, map_sum]
    refine Finset.sum_congr rfl fun k _ => by rw [map_smul, Complex.real_smul]; rfl
  have hp1_ev : partialAt i g =ᶠ[𝓝 x] fun z =>
      partialAt i a z * f (r z) + a z * ∑ k : Fin (n + 1), ((dr z k : ℝ) : ℂ) * partialAt k f (r z) := by
    filter_upwards [hg.eventuallyEq_nhds, ha_ev, hr_ev, hf_ev] with z hz haz hrz hfz
    change fderiv ℝ g z (axis i) = _
    rw [hz.fderiv_eq]
    have hfr : HasFDerivAt (fun w => f (r w)) ((fderiv ℝ f (r z)).comp (fderiv ℝ r z)) z :=
      (hfz.differentiableAt (by simp)).hasFDerivAt.comp z (hrz.differentiableAt (by simp)).hasFDerivAt
    have hd := (haz.differentiableAt (by simp)).hasFDerivAt.mul hfr
    change fderiv ℝ (a * fun w => f (r w)) z (axis i) = _
    rw [hd.fderiv, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, ← hfr.fderiv]
    change a z * partialAt i (fun w => f (r w)) z + f (r z) * partialAt i a z = _
    rw [hcomp_deriv hrz hfz]
    ring
  change fderiv ℝ (partialAt i g) x (axis i) = _
  rw [hp1_ev.fderiv_eq]
  have hpa_cd : ContDiffAt ℝ ∞ (partialAt i a) x := (ha.fderiv_right (by simp)).clm_apply contDiffAt_const
  have hdr_cd : ContDiffAt ℝ ∞ dr x := (hr.fderiv_right (by simp)).clm_apply contDiffAt_const
  have hfr_cd : ContDiffAt ℝ ∞ (fun z => f (r z)) x := hf.comp x hr
  have hpf_cd : ∀ k : Fin (n + 1), ContDiffAt ℝ ∞ (fun z => partialAt k f (r z)) x := fun k =>
    ((hf.fderiv_right (by simp)).clm_apply contDiffAt_const).comp x hr
  have hsum_cd : ContDiffAt ℝ ∞ (fun z => ∑ k : Fin (n + 1), ((dr z k : ℝ) : ℂ) * partialAt k f (r z)) x :=
    ContDiffAt.sum fun k _ =>
      (Complex.ofRealCLM.contDiff.contDiffAt.comp x
        ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt.comp x hdr_cd)).mul (hpf_cd k)
  have hd_term1 : HasFDerivAt (fun z => partialAt i a z * f (r z))
      (partialAt i a x • fderiv ℝ (fun z => f (r z)) x + f (r x) • fderiv ℝ (partialAt i a) x) x :=
    (hpa_cd.differentiableAt (by simp)).hasFDerivAt.mul (hfr_cd.differentiableAt (by simp)).hasFDerivAt
  have hd_term2 : HasFDerivAt (fun z => a z * ∑ k : Fin (n + 1), ((dr z k : ℝ) : ℂ) * partialAt k f (r z))
      (a x • fderiv ℝ (fun z => ∑ k : Fin (n + 1), ((dr z k : ℝ) : ℂ) * partialAt k f (r z)) x +
        (∑ k : Fin (n + 1), ((dr x k : ℝ) : ℂ) * partialAt k f (r x)) • fderiv ℝ a x) x :=
    (ha.differentiableAt (by simp)).hasFDerivAt.mul (hsum_cd.differentiableAt (by simp)).hasFDerivAt
  change fderiv ℝ ((fun z => partialAt i a z * f (r z)) +
    fun z => a z * ∑ k : Fin (n + 1), ((dr z k : ℝ) : ℂ) * partialAt k f (r z)) x (axis i) = _
  rw [(hd_term1.add hd_term2).fderiv]
  change (partialAt i a x * partialAt i (fun z => f (r z)) x + f (r x) * partialAt i (partialAt i a) x) +
    (a x * fderiv ℝ (fun z => ∑ k : Fin (n + 1), ((dr z k : ℝ) : ℂ) * partialAt k f (r z)) x (axis i) +
      (∑ k : Fin (n + 1), ((dr x k : ℝ) : ℂ) * partialAt k f (r x)) * partialAt i a x) = _
  rw [hcomp_deriv (hr.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))) (hf.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω)))]
  have hd_sum : fderiv ℝ (fun z => ∑ k : Fin (n + 1), ((dr z k : ℝ) : ℂ) * partialAt k f (r z)) x (axis i) =
      (∑ k : Fin (n + 1), ((ddr k : ℝ) : ℂ) * partialAt k f (r x)) +
      ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
        ((dr x k * dr x l : ℝ) : ℂ) * partialAt l (partialAt k f) (r x) := by
    have hproj_d : ∀ k : Fin (n + 1), HasFDerivAt (fun z => ((dr z k : ℝ) : ℂ))
        ((Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) k)).comp (fderiv ℝ dr x)) x := fun k =>
      (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) k)).hasFDerivAt.comp x
        (hdr_cd.differentiableAt (by simp)).hasFDerivAt
    have hterm_d : ∀ k : Fin (n + 1), HasFDerivAt (fun z => ((dr z k : ℝ) : ℂ) * partialAt k f (r z))
        (((dr x k : ℝ) : ℂ) • fderiv ℝ (fun z => partialAt k f (r z)) x +
          partialAt k f (r x) • ((Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) k)).comp (fderiv ℝ dr x))) x :=
      fun k => (hproj_d k).mul ((hpf_cd k).differentiableAt (by simp)).hasFDerivAt
    rw [(HasFDerivAt.fun_sum fun k _ => hterm_d k).fderiv, clm_sum_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    change ((dr x k : ℝ) : ℂ) * partialAt i (fun z => partialAt k f (r z)) x +
      partialAt k f (r x) * ((ddr k : ℝ) : ℂ) = _
    have hpk_cd : ContDiffAt ℝ ∞ (partialAt k f) (r x) :=
      (hf.fderiv_right (by simp)).clm_apply contDiffAt_const
    have hpk_comp : partialAt i (fun z => partialAt k f (r z)) x =
        ∑ l : Fin (n + 1), ((dr x l : ℝ) : ℂ) * partialAt l (partialAt k f) (r x) := by
      change fderiv ℝ ((partialAt k f) ∘ r) x (axis i) = _
      rw [((hpk_cd.differentiableAt (by simp)).hasFDerivAt.comp x (hr.differentiableAt (by simp)).hasFDerivAt).fderiv]
      change fderiv ℝ (partialAt k f) (r x) (dr x) = _
      have hexp : dr x = ∑ l : Fin (n + 1), (dr x l) • axis l := by
        ext m; simp [axis, EuclideanSpace.single, Pi.single_apply]
      conv_lhs => rw [hexp, map_sum]
      refine Finset.sum_congr rfl fun l _ => by rw [map_smul, Complex.real_smul]; rfl
    rw [hpk_comp, Finset.mul_sum]
    have hmul_sum : ∑ l : Fin (n + 1), ((dr x k : ℝ) : ℂ) * (((dr x l : ℝ) : ℂ) * partialAt l (partialAt k f) (r x)) =
        ∑ l : Fin (n + 1), ((dr x k * dr x l : ℝ) : ℂ) * partialAt l (partialAt k f) (r x) :=
      Finset.sum_congr rfl fun l _ => by push_cast; ring
    rw [hmul_sum]; ring
  rw [hd_sum]; ring

/-- Continuity in time `t` of `partialAt` up to order 3 of `freeWave h y p t₀ F t` at fixed `z`. -/
private theorem continuous_partialAt_freeWave_orders {h : ℝ} (hh : 0 < h) (y p : V (n + 1)) (t₀ : ℝ)
    (F : 𝓢(V (n + 1), ℂ)) (z : V (n + 1)) :
    (∀ a : Fin (n + 1), Continuous fun t : ℝ => partialAt a (freeWave h y p t₀ F t) z) ∧
    (∀ a b : Fin (n + 1), Continuous fun t : ℝ => partialAt a (partialAt b (freeWave h y p t₀ F t)) z) ∧
    (∀ a b c : Fin (n + 1), Continuous fun t : ℝ =>
      partialAt a (partialAt b (partialAt c (freeWave h y p t₀ F t))) z) := by
  have h1 : ∀ (H : 𝓢(V (n + 1), ℂ)) (a : Fin (n + 1)),
      Continuous fun t : ℝ => partialAt a (freeWave h y p t₀ H t) z := fun H a => by
    simp_rw [partialAt_freeWave hh y p t₀ H _ a z]
    exact (continuous_const.mul (continuous_freeWave_time hh y p t₀ H z)).add
      (continuous_const.mul (continuous_freeWave_time hh y p t₀ (coordDeriv a H) z))
  have h2_eq : ∀ (H : 𝓢(V (n + 1), ℂ)) (a b : Fin (n + 1)) (t : ℝ),
      partialAt a (partialAt b (freeWave h y p t₀ H t)) z =
        (Complex.I * ((p b / h : ℝ) : ℂ)) * partialAt a (freeWave h y p t₀ H t) z +
          (((Real.sqrt h)⁻¹ : ℝ) : ℂ) * partialAt a (freeWave h y p t₀ (coordDeriv b H) t) z := fun H a b t => by
    have hfn : partialAt b (freeWave h y p t₀ H t) =
        fun w => (Complex.I * ((p b / h : ℝ) : ℂ)) * freeWave h y p t₀ H t w +
          (((Real.sqrt h)⁻¹ : ℝ) : ℂ) * freeWave h y p t₀ (coordDeriv b H) t w :=
      funext (partialAt_freeWave hh y p t₀ H t b)
    rw [hfn]
    change fderiv ℝ ((fun w => (Complex.I * ((p b / h : ℝ) : ℂ)) * freeWave h y p t₀ H t w) +
      fun w => (((Real.sqrt h)⁻¹ : ℝ) : ℂ) * freeWave h y p t₀ (coordDeriv b H) t w) z (axis a) = _
    have hd := ((freeWave_contDiff_space h y p t₀ H t).differentiable (by simp) z).hasFDerivAt.const_mul
      (Complex.I * ((p b / h : ℝ) : ℂ)) |>.add
      (((freeWave_contDiff_space h y p t₀ (coordDeriv b H) t).differentiable (by simp) z).hasFDerivAt.const_mul
        (((Real.sqrt h)⁻¹ : ℝ) : ℂ))
    rw [hd.fderiv]; rfl
  have h2 : ∀ (H : 𝓢(V (n + 1), ℂ)) (a b : Fin (n + 1)),
      Continuous fun t : ℝ => partialAt a (partialAt b (freeWave h y p t₀ H t)) z := fun H a b => by
    simp_rw [h2_eq H a b]
    exact (continuous_const.mul (h1 H a)).add (continuous_const.mul (h1 (coordDeriv b H) a))
  refine ⟨h1 F, h2 F, fun a b c => ?_⟩
  have h3_eq : ∀ t : ℝ, partialAt a (partialAt b (partialAt c (freeWave h y p t₀ F t))) z =
      (Complex.I * ((p c / h : ℝ) : ℂ)) * partialAt a (partialAt b (freeWave h y p t₀ F t)) z +
        (((Real.sqrt h)⁻¹ : ℝ) : ℂ) * partialAt a (partialAt b (freeWave h y p t₀ (coordDeriv c F) t)) z := fun t => by
    have hfn : partialAt b (partialAt c (freeWave h y p t₀ F t)) =
        fun w => (Complex.I * ((p c / h : ℝ) : ℂ)) * partialAt b (freeWave h y p t₀ F t) w +
          (((Real.sqrt h)⁻¹ : ℝ) : ℂ) * partialAt b (freeWave h y p t₀ (coordDeriv c F) t) w :=
      funext fun w => by
        have hfn' : partialAt c (freeWave h y p t₀ F t) =
            fun q => (Complex.I * ((p c / h : ℝ) : ℂ)) * freeWave h y p t₀ F t q +
              (((Real.sqrt h)⁻¹ : ℝ) : ℂ) * freeWave h y p t₀ (coordDeriv c F) t q :=
          funext (partialAt_freeWave hh y p t₀ F t c)
        rw [hfn']
        change fderiv ℝ ((fun q => (Complex.I * ((p c / h : ℝ) : ℂ)) * freeWave h y p t₀ F t q) +
          fun q => (((Real.sqrt h)⁻¹ : ℝ) : ℂ) * freeWave h y p t₀ (coordDeriv c F) t q) w (axis b) = _
        have hd := ((freeWave_contDiff_space h y p t₀ F t).differentiable (by simp) w).hasFDerivAt.const_mul
          (Complex.I * ((p c / h : ℝ) : ℂ)) |>.add
          (((freeWave_contDiff_space h y p t₀ (coordDeriv c F) t).differentiable (by simp) w).hasFDerivAt.const_mul
            (((Real.sqrt h)⁻¹ : ℝ) : ℂ))
        rw [hd.fderiv]; rfl
    rw [hfn]
    change fderiv ℝ ((fun w => (Complex.I * ((p c / h : ℝ) : ℂ)) * partialAt b (freeWave h y p t₀ F t) w) +
      fun w => (((Real.sqrt h)⁻¹ : ℝ) : ℂ) * partialAt b (freeWave h y p t₀ (coordDeriv c F) t) w) z (axis a) = _
    have hd := ((smooth_partial (freeWave_contDiff_space h y p t₀ F t) b).differentiable (by simp) z).hasFDerivAt.const_mul
      (Complex.I * ((p c / h : ℝ) : ℂ)) |>.add
      (((smooth_partial (freeWave_contDiff_space h y p t₀ (coordDeriv c F) t) b).differentiable (by simp) z).hasFDerivAt.const_mul
        (((Real.sqrt h)⁻¹ : ℝ) : ℂ))
    rw [hd.fderiv]; rfl
  simp_rw [h3_eq]
  exact (continuous_const.mul (h2 F a b)).add (continuous_const.mul (h2 (coordDeriv c F) a b))

/-- Continuity in time `t` of `lap (liftWall Ω r_c hr_c w (freeWave h y p t₀ F t)) x` at every `x : V (n + 1)`! -/
theorem continuous_lap_liftWall_freeWave_time {Ω : Set (V (n + 1))} (hΩ : Domain Ω)
    {r_c : ℝ} (hr_c : 0 < r_c)
    (hcol : ∀ x : V (n + 1), |sd Ω x| ≤ r_c → ContDiffAt ℝ ∞ (sd Ω) x ∧ retract Ω x ∈ frontier Ω)
    (w : Wall) {h : ℝ} (hh : 0 < h) (y p : V (n + 1)) (t₀ : ℝ) (F : 𝓢(V (n + 1), ℂ)) (x : V (n + 1)) :
    Continuous (fun t : ℝ => lap (liftWall Ω r_c hr_c w (freeWave h y p t₀ F t)) x) := by
  by_cases hx : |sd Ω x| ≤ r_c / 2
  · have hx_lt : |sd Ω x| < r_c := lt_of_le_of_lt hx (by linarith)
    have ha_cd : ContDiffAt ℝ ∞ (liftWeight Ω r_c hr_c w) x :=
      (liftWeight_contDiff hr_c (fun z hz => (hcol z hz).1) w).contDiffAt
    have hret_cd : ContDiffAt ℝ ∞ (retract Ω) x := retract_contDiffAt (fun z hz => (hcol z hz).1) hx_lt
    have hret_fr : retract Ω x ∈ frontier Ω := (hcol x hx_lt.le).2
    have hopen : IsOpen {z : V (n + 1) | |sd Ω z| < r_c} :=
      isOpen_lt (Collar.sd_cont Ω).abs continuous_const
    have htr_cd : ∀ t : ℝ, ContDiffAt ℝ ∞ (wallTraceVal Ω w (freeWave h y p t₀ F t)) (retract Ω x) := fun t => by
      cases w with
      | dirichlet => exact (freeWave_contDiff_space h y p t₀ F t).contDiffAt
      | neumann =>
        have hsd_cd : ContDiffAt ℝ ∞ (sd Ω) (retract Ω x) := hΩ.2.2.2.2 _ hret_fr
        have hn_cd : ContDiffAt ℝ ∞ (normal Ω) (retract Ω x) := by
          have heq : normal Ω = fun z => -gradient (sd Ω) z := by ext z; simp [normal]
          rw [heq]
          exact ((InnerProductSpace.toDual ℝ (V (n + 1))).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp _
            (hsd_cd.fderiv_right (by simp))).neg
        exact ((freeWave_contDiff_space h y p t₀ F t).contDiffAt.fderiv_right (by simp)).clm_apply hn_cd
    have hlap_eq : ∀ t : ℝ, lap (liftWall Ω r_c hr_c w (freeWave h y p t₀ F t)) x =
        ∑ i : Fin (n + 1), partialAt i (partialAt i (liftWall Ω r_c hr_c w (freeWave h y p t₀ F t))) x := fun t =>
      lap_eq_sum_partialAt (liftWall_contDiff hΩ hr_c hcol w (freeWave_contDiff_space h y p t₀ F t)) x
    simp_rw [hlap_eq]
    -- Show t ↦ D^≤2 (wallTraceVal (freeWave t)) (retract Ω x) is continuous
    obtain ⟨hc1, hc2, hc3⟩ := continuous_partialAt_freeWave_orders hh y p t₀ F (retract Ω x)
    have htr_cont : (Continuous fun t : ℝ => wallTraceVal Ω w (freeWave h y p t₀ F t) (retract Ω x)) ∧
        (∀ k : Fin (n + 1), Continuous fun t : ℝ =>
          partialAt k (wallTraceVal Ω w (freeWave h y p t₀ F t)) (retract Ω x)) ∧
        (∀ k l : Fin (n + 1), Continuous fun t : ℝ =>
          partialAt l (partialAt k (wallTraceVal Ω w (freeWave h y p t₀ F t))) (retract Ω x)) := by
      cases w with
      | dirichlet =>
        exact ⟨continuous_freeWave_time hh y p t₀ F (retract Ω x), hc1, fun k l => hc2 l k⟩
      | neumann =>
        have hsd_cd : ContDiffAt ℝ ∞ (sd Ω) (retract Ω x) := hΩ.2.2.2.2 _ hret_fr
        have hn_cd : ContDiffAt ℝ ∞ (normal Ω) (retract Ω x) := by
          have heq : normal Ω = fun z => -gradient (sd Ω) z := by ext z; simp [normal]
          rw [heq]
          exact ((InnerProductSpace.toDual ℝ (V (n + 1))).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp _
            (hsd_cd.fderiv_right (by simp))).neg
        let nC : Fin (n + 1) → Func (n + 1) := fun b z => ((normal Ω z b : ℝ) : ℂ)
        have hnC_cd : ∀ b : Fin (n + 1), ContDiffAt ℝ ∞ (nC b) (retract Ω x) := fun b =>
          Complex.ofRealCLM.contDiff.contDiffAt.comp _
            ((EuclideanSpace.proj (𝕜 := ℝ) b).contDiff.contDiffAt.comp _ hn_cd)
        have htr_eq : ∀ (t : ℝ) (z : V (n + 1)), wallTraceVal Ω .neumann (freeWave h y p t₀ F t) z =
            ∑ b : Fin (n + 1), nC b z * partialAt b (freeWave h y p t₀ F t) z := fun t z => by
          change fderiv ℝ (freeWave h y p t₀ F t) z (normal Ω z) = _
          have hexp : normal Ω z = ∑ b : Fin (n + 1), (normal Ω z b) • axis b := by
            ext m; simp [axis, EuclideanSpace.single, Pi.single_apply]
          conv_lhs => rw [hexp, map_sum]
          refine Finset.sum_congr rfl fun b _ => by rw [map_smul, Complex.real_smul]; rfl
        have htr_p1 : ∀ (k : Fin (n + 1)) (t : ℝ),
            partialAt k (wallTraceVal Ω .neumann (freeWave h y p t₀ F t)) (retract Ω x) =
              ∑ b : Fin (n + 1), (partialAt k (nC b) (retract Ω x) * partialAt b (freeWave h y p t₀ F t) (retract Ω x) +
                nC b (retract Ω x) * partialAt k (partialAt b (freeWave h y p t₀ F t)) (retract Ω x)) := fun k t => by
          change fderiv ℝ (fun z => wallTraceVal Ω .neumann (freeWave h y p t₀ F t) z) (retract Ω x) (axis k) = _
          simp_rw [htr_eq t]
          have hd := HasFDerivAt.fun_sum (u := Finset.univ) fun b _ =>
            ((hnC_cd b).differentiableAt (by simp)).hasFDerivAt.mul
              ((smooth_partial (freeWave_contDiff_space h y p t₀ F t) b).differentiable (by simp) _).hasFDerivAt
          change fderiv ℝ (fun a => ∑ c : Fin (n + 1), (nC c * partialAt c (freeWave h y p t₀ F t)) a) (retract Ω x) (axis k) = _
          rw [hd.fderiv, clm_sum_apply]
          refine Finset.sum_congr rfl fun b _ => by
            change nC b (retract Ω x) * partialAt k (partialAt b (freeWave h y p t₀ F t)) (retract Ω x) +
              partialAt b (freeWave h y p t₀ F t) (retract Ω x) * partialAt k (nC b) (retract Ω x) = _
            ring
        have htr_p2 : ∀ (k l : Fin (n + 1)) (t : ℝ),
            partialAt l (partialAt k (wallTraceVal Ω .neumann (freeWave h y p t₀ F t))) (retract Ω x) =
              ∑ b : Fin (n + 1),
                (partialAt l (partialAt k (nC b)) (retract Ω x) * partialAt b (freeWave h y p t₀ F t) (retract Ω x) +
                 partialAt k (nC b) (retract Ω x) * partialAt l (partialAt b (freeWave h y p t₀ F t)) (retract Ω x) +
                 partialAt l (nC b) (retract Ω x) * partialAt k (partialAt b (freeWave h y p t₀ F t)) (retract Ω x) +
                 nC b (retract Ω x) * partialAt l (partialAt k (partialAt b (freeWave h y p t₀ F t))) (retract Ω x)) := fun k l t => by
          have hev_p1 : partialAt k (wallTraceVal Ω .neumann (freeWave h y p t₀ F t)) =ᶠ[𝓝 (retract Ω x)]
              fun z => ∑ b : Fin (n + 1),
                (partialAt k (nC b) z * partialAt b (freeWave h y p t₀ F t) z +
                  nC b z * partialAt k (partialAt b (freeWave h y p t₀ F t)) z) := by
            have hn_ev : ∀ᶠ z in 𝓝 (retract Ω x), ∀ b : Fin (n + 1), ContDiffAt ℝ 1 (nC b) z :=
              Filter.eventually_all.mpr fun b =>
                ((hnC_cd b).of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).eventually (by simp)
            filter_upwards [hn_ev] with z hz
            change fderiv ℝ (fun w => wallTraceVal Ω .neumann (freeWave h y p t₀ F t) w) z (axis k) = _
            simp_rw [htr_eq t]
            have hd := HasFDerivAt.fun_sum (u := Finset.univ) fun b _ =>
              ((hz b).differentiableAt (by simp)).hasFDerivAt.mul
                ((smooth_partial (freeWave_contDiff_space h y p t₀ F t) b).differentiable (by simp) z).hasFDerivAt
            change fderiv ℝ (fun a => ∑ c : Fin (n + 1), (nC c * partialAt c (freeWave h y p t₀ F t)) a) z (axis k) = _
            rw [hd.fderiv, clm_sum_apply]
            refine Finset.sum_congr rfl fun b _ => by
              change nC b z * partialAt k (partialAt b (freeWave h y p t₀ F t)) z +
                partialAt b (freeWave h y p t₀ F t) z * partialAt k (nC b) z = _
              ring
          change fderiv ℝ (partialAt k (wallTraceVal Ω .neumann (freeWave h y p t₀ F t))) (retract Ω x) (axis l) = _
          rw [hev_p1.fderiv_eq]
          have hd := HasFDerivAt.fun_sum (u := Finset.univ) fun b _ =>
            ((((hnC_cd b).fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).clm_apply
                (contDiffAt_const (c := axis k))).differentiableAt (by simp)).hasFDerivAt.mul
              ((smooth_partial (freeWave_contDiff_space h y p t₀ F t) b).differentiable (by simp) _).hasFDerivAt |>.add
            (((hnC_cd b).differentiableAt (by simp)).hasFDerivAt.mul
              ((smooth_partial (smooth_partial (freeWave_contDiff_space h y p t₀ F t) b) k).differentiable (by simp) _).hasFDerivAt)
          change fderiv ℝ (fun a => ∑ b : Fin (n + 1),
            ((fun z => fderiv ℝ (nC b) z (axis k)) * partialAt b (freeWave h y p t₀ F t) +
              nC b * partialAt k (partialAt b (freeWave h y p t₀ F t))) a) (retract Ω x) (axis l) = _
          rw [hd.fderiv, clm_sum_apply]
          refine Finset.sum_congr rfl fun b _ => by
            change (partialAt k (nC b) (retract Ω x) * partialAt l (partialAt b (freeWave h y p t₀ F t)) (retract Ω x) +
                partialAt b (freeWave h y p t₀ F t) (retract Ω x) * partialAt l (partialAt k (nC b)) (retract Ω x)) +
              (nC b (retract Ω x) * partialAt l (partialAt k (partialAt b (freeWave h y p t₀ F t))) (retract Ω x) +
                partialAt k (partialAt b (freeWave h y p t₀ F t)) (retract Ω x) * partialAt l (nC b) (retract Ω x)) = _
            ring
        refine ⟨?_, fun k => ?_, fun k l => ?_⟩
        · simp_rw [htr_eq _ (retract Ω x)]
          exact continuous_sum_finset _ fun b _ => continuous_const.mul (hc1 b)
        · simp_rw [htr_p1 k]
          exact continuous_sum_finset _ fun b _ =>
            (continuous_const.mul (hc1 b)).add (continuous_const.mul (hc2 k b))
        · simp_rw [htr_p2 k l]
          exact continuous_sum_finset _ fun b _ =>
            (((continuous_const.mul (hc1 b)).add (continuous_const.mul (hc2 l b))).add
              (continuous_const.mul (hc2 k b))).add (continuous_const.mul (hc3 l k b))
    refine continuous_sum_finset _ fun i _ => ?_
    have hev_g : ∀ t : ℝ, liftWall Ω r_c hr_c w (freeWave h y p t₀ F t) =ᶠ[𝓝 x]
        fun z => liftWeight Ω r_c hr_c w z * wallTraceVal Ω w (freeWave h y p t₀ F t) (retract Ω z) := fun t =>
      Filter.Eventually.mono (hopen.mem_nhds hx_lt) fun z hz => by simp [liftWall, hz]
    simp_rw [fun t => partialAt_two_mul_comp_eq ha_cd hret_cd (htr_cd t) (hev_g t) i]
    exact ((continuous_const.mul htr_cont.1).add
      (continuous_const.mul (continuous_sum_finset _ fun k _ => continuous_const.mul (htr_cont.2.1 k)))).add
      (continuous_const.mul ((continuous_sum_finset _ fun k _ => continuous_const.mul (htr_cont.2.1 k)).add
        (continuous_sum_finset _ fun k _ => continuous_sum_finset _ fun l _ =>
          continuous_const.mul (htr_cont.2.2 k l))))
  · have hx_gt : r_c / 2 < |sd Ω x| := not_le.mp hx
    have hopen : IsOpen {z : V (n + 1) | r_c / 2 < |sd Ω z|} :=
      isOpen_lt continuous_const (Collar.sd_cont Ω).abs
    have hzero : ∀ t : ℝ, lap (liftWall Ω r_c hr_c w (freeWave h y p t₀ F t)) x = 0 := fun t => by
      have hev : liftWall Ω r_c hr_c w (freeWave h y p t₀ F t) =ᶠ[𝓝 x] fun _ => 0 :=
        Filter.Eventually.mono (hopen.mem_nhds hx_gt) fun z hz =>
          liftWall_eq_zero_of_le Ω hr_c w _ hz.le
      rw [lap_eq_sum_partialAt (liftWall_contDiff hΩ hr_c hcol w (freeWave_contDiff_space h y p t₀ F t)) x]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hp1 : partialAt i (liftWall Ω r_c hr_c w (freeWave h y p t₀ F t)) =ᶠ[𝓝 x] fun _ => 0 :=
        hev.eventuallyEq_nhds.mono fun z hz => by change fderiv ℝ _ z (axis i) = 0; rw [hz.fderiv_eq]; simp
      change fderiv ℝ _ x (axis i) = 0; rw [hp1.fderiv_eq]; simp
    simp_rw [hzero]
    exact continuous_const

/-- Uniform pointwise `C^3` bound on `freeWave h y p t₀ F t` (for all `x : V (n + 1)` and `k ≤ 3`). -/
theorem freeWave_iteratedFDeriv_le_unif {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (y : V (n + 1)) {p : V (n + 1)} (hp : ‖p‖ ≤ 2) (t₀ : ℝ) (F : 𝓢(V (n + 1), ℂ))
    (t : ℝ) (x : V (n + 1)) :
    let d' : ℕ := n + 1
    let δ : ℝ := Real.sqrt h
    ∀ k ≤ 3, ‖iteratedFDeriv ℝ k (freeWave h y p t₀ F t) x‖ ≤
      (4 * (1 + (d' : ℝ))) ^ 3 * Real.pi ^ ((d' : ℝ) / 2) *
        δ ^ (-(d' : ℝ) / 2 - 6) * (1 + 2 * |t - t₀|) ^ (d' + 3) * schwartzL2 (d' + 3) F := by
  intro d' δ
  have hδ : 0 < δ := Real.sqrt_pos.mpr hh
  have hδ1 : δ ≤ 1 := Real.sqrt_le_one.mpr hh1
  have hδ2 : δ ^ 2 = h := Real.sq_sqrt hh.le
  have h1t : 1 ≤ 1 + 2 * |t - t₀| := by linarith [abs_nonneg (t - t₀)]
  have h0_bound : ∀ H : 𝓢(V (n + 1), ℂ), ‖freeWave h y p t₀ H t x‖ ≤
      Real.pi ^ ((d' : ℝ) / 2) * δ ^ (-(d' : ℝ) / 2) * (1 + 2 * |t - t₀|) ^ d' * schwartzL2 d' H := fun H => by
    unfold freeWave
    rw [norm_mul, norm_mul, Complex.norm_real, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_of_nonneg (Real.rpow_nonneg hδ.le _)]
    have hsup := sup_le_schwartzL2 (freeEvol (t - t₀) H) (δ⁻¹ • (x - y - (2 * (t - t₀)) • p))
    have hfe := schwartzL2_freeEvol d' (t - t₀) H
    refine (mul_le_mul_of_nonneg_left (hsup.trans (mul_le_mul_of_nonneg_left hfe (by positivity)))
      (Real.rpow_nonneg hδ.le _)).trans_eq ?_
    ring
  have hpart_ind : ∀ (k : ℕ) (H : 𝓢(V (n + 1), ℂ)) (I : Fin k → Fin (n + 1)),
      ‖iteratedFDeriv ℝ k (freeWave h y p t₀ H t) x (fun r => axis (I r))‖ ≤
        3 ^ k * Real.pi ^ ((d' : ℝ) / 2) * δ ^ (-(d' : ℝ) / 2 - 2 * (k : ℝ)) *
          (1 + 2 * |t - t₀|) ^ (d' + k) * schwartzL2 (d' + k) H := by
    intro k
    induction k with
    | zero =>
      intro H I; rw [iteratedFDeriv_zero_apply]; simpa using h0_bound H
    | succ k ih =>
      intro H I
      have hstep_eq : iteratedFDeriv ℝ (k + 1) (freeWave h y p t₀ H t) x (fun r => axis (I r)) =
          iteratedFDeriv ℝ k (partialAt (I (Fin.last k)) (freeWave h y p t₀ H t)) x (fun r => axis (I r.castSucc)) := by
        rw [iteratedFDeriv_succ_apply_right]
        have hcomp : partialAt (I (Fin.last k)) (freeWave h y p t₀ H t) =
            (ContinuousLinearMap.apply ℝ ℂ (axis (I (Fin.last k)))) ∘ fderiv ℝ (freeWave h y p t₀ H t) := rfl
        rw [hcomp, (ContinuousLinearMap.apply ℝ ℂ (axis (I (Fin.last k)))).iteratedFDeriv_comp_left
          (((freeWave_contDiff_space h y p t₀ H t).fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).of_le
            (by simp : (k : ℕ∞ω) ≤ (∞ : ℕ∞ω)) |>.contDiffAt) le_rfl]
        rfl
      rw [hstep_eq]
      have hfun : partialAt (I (Fin.last k)) (freeWave h y p t₀ H t) =
          (Complex.I * ((p (I (Fin.last k)) / h : ℝ) : ℂ)) • freeWave h y p t₀ H t +
            (((Real.sqrt h)⁻¹ : ℝ) : ℂ) • freeWave h y p t₀ (coordDeriv (I (Fin.last k)) H) t := by
        ext z; exact partialAt_freeWave hh y p t₀ H t (I (Fin.last k)) z
      rw [hfun]
      have hcd1 : ContDiff ℝ k (freeWave h y p t₀ H t) :=
        (freeWave_contDiff_space h y p t₀ H t).of_le (by simp : (k : ℕ∞ω) ≤ (∞ : ℕ∞ω))
      have hcd2 : ContDiff ℝ k (freeWave h y p t₀ (coordDeriv (I (Fin.last k)) H) t) :=
        (freeWave_contDiff_space h y p t₀ (coordDeriv (I (Fin.last k)) H) t).of_le (by simp : (k : ℕ∞ω) ≤ (∞ : ℕ∞ω))
      have hadd : iteratedFDeriv ℝ k ((Complex.I * ((p (I (Fin.last k)) / h : ℝ) : ℂ)) • freeWave h y p t₀ H t +
            (((Real.sqrt h)⁻¹ : ℝ) : ℂ) • freeWave h y p t₀ (coordDeriv (I (Fin.last k)) H) t) x =
          iteratedFDeriv ℝ k ((Complex.I * ((p (I (Fin.last k)) / h : ℝ) : ℂ)) • freeWave h y p t₀ H t) x +
          iteratedFDeriv ℝ k ((((Real.sqrt h)⁻¹ : ℝ) : ℂ) • freeWave h y p t₀ (coordDeriv (I (Fin.last k)) H) t) x :=
        congrFun (iteratedFDeriv_add
          (hcd1.const_smul (Complex.I * ((p (I (Fin.last k)) / h : ℝ) : ℂ)))
          (hcd2.const_smul (((Real.sqrt h)⁻¹ : ℝ) : ℂ))) x
      rw [hadd, add_apply, iteratedFDeriv_const_smul_apply hcd1.contDiffAt,
        iteratedFDeriv_const_smul_apply hcd2.contDiffAt, smul_apply, smul_apply]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul]
      have hc1 : ‖Complex.I * ((p (I (Fin.last k)) / h : ℝ) : ℂ)‖ ≤ 2 * δ ^ (-(2 : ℝ)) := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
          abs_of_pos hh, ← hδ2, div_eq_mul_inv, show (δ ^ 2)⁻¹ = δ ^ (-(2 : ℝ)) by rw [Real.rpow_neg hδ.le, Real.rpow_two]]
        have hpi : |p (I (Fin.last k))| ≤ 2 :=
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p (I (Fin.last k)) : |p (I (Fin.last k))| ≤ ‖p‖).trans hp
        exact mul_le_mul_of_nonneg_right hpi (Real.rpow_nonneg hδ.le _)
      have hc2 : ‖(((Real.sqrt h)⁻¹ : ℝ) : ℂ)‖ ≤ δ ^ (-(2 : ℝ)) := by
        rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le), ← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by norm_num)
      have hb1 := ih H (fun r => I r.castSucc)
      have hb2 := ih (coordDeriv (I (Fin.last k)) H) (fun r => I r.castSucc)
      have hsem1 : schwartzL2 (d' + k) H ≤ schwartzL2 (d' + (k + 1)) H := schwartzL2_mono (by omega) H
      have hsem2 : schwartzL2 (d' + k) (coordDeriv (I (Fin.last k)) H) ≤ schwartzL2 (d' + (k + 1)) H :=
        (schwartzL2_coordDeriv_le (d' + k) (I (Fin.last k)) H).trans_eq (by rw [show d' + k + 1 = d' + (k + 1) by omega])
      have ht_mono : (1 + 2 * |t - t₀|) ^ (d' + k) ≤ (1 + 2 * |t - t₀|) ^ (d' + (k + 1)) :=
        pow_le_pow_right₀ h1t (by omega)
      have hpow_comb : δ ^ (-(2 : ℝ)) * δ ^ (-(d' : ℝ) / 2 - 2 * (k : ℝ)) =
          δ ^ (-(d' : ℝ) / 2 - 2 * ((k + 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_add hδ]; congr 1; push_cast; ring
      have hA : ‖Complex.I * ((p (I (Fin.last k)) / h : ℝ) : ℂ)‖ *
          ‖iteratedFDeriv ℝ k (freeWave h y p t₀ H t) x (fun r => axis (I r.castSucc))‖ ≤
          2 * 3 ^ k * Real.pi ^ ((d' : ℝ) / 2) * δ ^ (-(d' : ℝ) / 2 - 2 * ((k + 1 : ℕ) : ℝ)) *
            (1 + 2 * |t - t₀|) ^ (d' + (k + 1)) * schwartzL2 (d' + (k + 1)) H := by
        refine (mul_le_mul hc1 hb1 (norm_nonneg _) (by positivity)).trans ?_
        have hstep : 2 * δ ^ (-(2 : ℝ)) * (3 ^ k * Real.pi ^ ((d' : ℝ) / 2) * δ ^ (-(d' : ℝ) / 2 - 2 * (k : ℝ)) *
              (1 + 2 * |t - t₀|) ^ (d' + k) * schwartzL2 (d' + k) H) =
            2 * 3 ^ k * Real.pi ^ ((d' : ℝ) / 2) * δ ^ (-(d' : ℝ) / 2 - 2 * ((k + 1 : ℕ) : ℝ)) *
              ((1 + 2 * |t - t₀|) ^ (d' + k) * schwartzL2 (d' + k) H) := by rw [← hpow_comb]; ring
        rw [hstep, mul_assoc (2 * 3 ^ k * Real.pi ^ ((d' : ℝ) / 2) * δ ^ _)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul ht_mono hsem1 (schwartzL2_nonneg _ _) (by positivity)) (by positivity)
      have hB : ‖(((Real.sqrt h)⁻¹ : ℝ) : ℂ)‖ *
          ‖iteratedFDeriv ℝ k (freeWave h y p t₀ (coordDeriv (I (Fin.last k)) H) t) x (fun r => axis (I r.castSucc))‖ ≤
          1 * 3 ^ k * Real.pi ^ ((d' : ℝ) / 2) * δ ^ (-(d' : ℝ) / 2 - 2 * ((k + 1 : ℕ) : ℝ)) *
            (1 + 2 * |t - t₀|) ^ (d' + (k + 1)) * schwartzL2 (d' + (k + 1)) H := by
        refine (mul_le_mul hc2 hb2 (norm_nonneg _) (by positivity)).trans ?_
        have hstep : δ ^ (-(2 : ℝ)) * (3 ^ k * Real.pi ^ ((d' : ℝ) / 2) * δ ^ (-(d' : ℝ) / 2 - 2 * (k : ℝ)) *
              (1 + 2 * |t - t₀|) ^ (d' + k) * schwartzL2 (d' + k) (coordDeriv (I (Fin.last k)) H)) =
            1 * 3 ^ k * Real.pi ^ ((d' : ℝ) / 2) * δ ^ (-(d' : ℝ) / 2 - 2 * ((k + 1 : ℕ) : ℝ)) *
              ((1 + 2 * |t - t₀|) ^ (d' + k) * schwartzL2 (d' + k) (coordDeriv (I (Fin.last k)) H)) := by
          rw [← hpow_comb]; ring
        rw [hstep, mul_assoc (1 * 3 ^ k * Real.pi ^ ((d' : ℝ) / 2) * δ ^ _)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul ht_mono hsem2 (schwartzL2_nonneg _ _) (by positivity)) (by positivity)
      refine (add_le_add hA hB).trans_eq ?_; rw [pow_succ']; ring
  intro k hk
  refine ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg (by positivity) (schwartzL2_nonneg _ _)) fun v => ?_
  have hexp : iteratedFDeriv ℝ k (freeWave h y p t₀ F t) x v =
      ∑ I : Fin k → Fin (n + 1), (∏ r : Fin k, v r (I r)) *
        iteratedFDeriv ℝ k (freeWave h y p t₀ F t) x (fun r => axis (I r)) := by
    have hv_eq : ∀ r : Fin k, v r = ∑ j : Fin (n + 1), v r j • axis j := fun r => by
      ext l; simp [axis, EuclideanSpace.single, Pi.single_apply]
    have hml := (iteratedFDeriv ℝ k (freeWave h y p t₀ F t) x).map_sum_finset
      (fun r j => v r j • axis j) (fun _ => Finset.univ)
    have hfun : (fun r => ∑ j : Fin (n + 1), v r j • axis j) = v := funext fun r => (hv_eq r).symm
    conv_lhs => rw [← hfun, hml]
    rw [Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [(iteratedFDeriv ℝ k (freeWave h y p t₀ F t) x).map_smul_univ, Complex.real_smul]
  rw [hexp]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ I : Fin k → Fin (n + 1),
      ‖(∏ r : Fin k, v r (I r)) * iteratedFDeriv ℝ k (freeWave h y p t₀ F t) x (fun r => axis (I r))‖ ≤
        (3 ^ k * Real.pi ^ ((d' : ℝ) / 2) * δ ^ (-(d' : ℝ) / 2 - 6) *
          (1 + 2 * |t - t₀|) ^ (d' + 3) * schwartzL2 (d' + 3) F) * ∏ r : Fin k, ‖v r‖ := fun I => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod]
    have hv_le : (∏ r : Fin k, |v r (I r)|) ≤ ∏ r : Fin k, ‖v r‖ := by
      gcongr with r _; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v r) (I r)
    have hδ_le : δ ^ (-(d' : ℝ) / 2 - 2 * (k : ℝ)) ≤ δ ^ (-(d' : ℝ) / 2 - 6) := by
      apply Real.rpow_le_rpow_of_exponent_ge hδ hδ1
      have : (k : ℝ) ≤ 3 := by exact_mod_cast hk
      linarith
    have ht_le : (1 + 2 * |t - t₀|) ^ (d' + k) ≤ (1 + 2 * |t - t₀|) ^ (d' + 3) := pow_le_pow_right₀ h1t (by omega)
    have hs_le : schwartzL2 (d' + k) F ≤ schwartzL2 (d' + 3) F := schwartzL2_mono (by omega) F
    have hcomb : ‖iteratedFDeriv ℝ k (freeWave h y p t₀ F t) x (fun r => axis (I r))‖ ≤
        3 ^ k * Real.pi ^ ((d' : ℝ) / 2) * δ ^ (-(d' : ℝ) / 2 - 6) *
          (1 + 2 * |t - t₀|) ^ (d' + 3) * schwartzL2 (d' + 3) F := by
      refine (hpart_ind k F I).trans ?_
      have h2 := mul_le_mul hδ_le (mul_le_mul ht_le hs_le (schwartzL2_nonneg _ _) (by positivity))
        (mul_nonneg (by positivity) (schwartzL2_nonneg _ _)) (by positivity)
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 3 ^ k * Real.pi ^ ((d' : ℝ) / 2))
      calc 3 ^ k * Real.pi ^ ((d' : ℝ) / 2) * δ ^ (-(d' : ℝ) / 2 - 2 * (k : ℝ)) *
              (1 + 2 * |t - t₀|) ^ (d' + k) * schwartzL2 (d' + k) F
          = 3 ^ k * Real.pi ^ ((d' : ℝ) / 2) * (δ ^ (-(d' : ℝ) / 2 - 2 * (k : ℝ)) *
              ((1 + 2 * |t - t₀|) ^ (d' + k) * schwartzL2 (d' + k) F)) := by ring
        _ ≤ 3 ^ k * Real.pi ^ ((d' : ℝ) / 2) * (δ ^ (-(d' : ℝ) / 2 - 6) *
              ((1 + 2 * |t - t₀|) ^ (d' + 3) * schwartzL2 (d' + 3) F)) := h3
        _ = _ := by ring
    rw [mul_comm]
    exact mul_le_mul hcomb hv_le (Finset.prod_nonneg fun _ _ => abs_nonneg _) (mul_nonneg (by positivity) (schwartzL2_nonneg _ _))
  refine (Finset.sum_le_sum fun I _ => hterm I).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow]
  have h3d : (d' : ℝ) ^ k * 3 ^ k ≤ (4 * (1 + (d' : ℝ))) ^ 3 := by
    calc (d' : ℝ) ^ k * 3 ^ k = (3 * (d' : ℝ)) ^ k := by rw [mul_pow, mul_comm]
      _ ≤ (4 * (1 + (d' : ℝ))) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
      _ ≤ (4 * (1 + (d' : ℝ))) ^ 3 := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) d']) hk
  have hrest : 0 ≤ Real.pi ^ ((d' : ℝ) / 2) * δ ^ (-(d' : ℝ) / 2 - 6) *
      (1 + 2 * |t - t₀|) ^ (d' + 3) * schwartzL2 (d' + 3) F * ∏ r : Fin k, ‖v r‖ :=
    mul_nonneg (mul_nonneg (by positivity) (schwartzL2_nonneg _ _)) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  calc (d' : ℝ) ^ k * (3 ^ k * Real.pi ^ ((d' : ℝ) / 2) * δ ^ (-(d' : ℝ) / 2 - 6) *
        (1 + 2 * |t - t₀|) ^ (d' + 3) * schwartzL2 (d' + 3) F * ∏ r : Fin k, ‖v r‖)
      = ((d' : ℝ) ^ k * 3 ^ k) * (Real.pi ^ ((d' : ℝ) / 2) * δ ^ (-(d' : ℝ) / 2 - 6) *
        (1 + 2 * |t - t₀|) ^ (d' + 3) * schwartzL2 (d' + 3) F * ∏ r : Fin k, ‖v r‖) := by ring
    _ ≤ (4 * (1 + (d' : ℝ))) ^ 3 * (Real.pi ^ ((d' : ℝ) / 2) * δ ^ (-(d' : ℝ) / 2 - 6) *
        (1 + 2 * |t - t₀|) ^ (d' + 3) * schwartzL2 (d' + 3) F * ∏ r : Fin k, ‖v r‖) :=
        mul_le_mul_of_nonneg_right h3d hrest
    _ = _ := by ring

/-- Factored `C^2` bound for `u ↦ (nv (z_map u) i : ℂ)` at `0` (keeps heartbeats low). -/
private theorem norm_iteratedFDeriv_nv_coord_comp_C2_le {Ω : Set (V (n + 1))} (hΩ : Domain Ω)
    {nv : V (n + 1) → V (n + 1)} (hnv_cd : ContDiff ℝ ∞ nv)
    {z : V (n + 1)} (hz : z ∈ frontier Ω) (hnv_eq : ∀ᶠ q in 𝓝 z, nv q = normal Ω q)
    {N_b B2 D_ch : ℝ} (hNb1 : 1 ≤ N_b) (hB2 : 0 ≤ B2)
    (hDch_ge : max 1 (max 1 (B2 + 1 ^ 2)) ≤ D_ch)
    (hN1 : ‖fderiv ℝ (normal Ω) z‖ ≤ N_b) (hN2 : ‖iteratedFDeriv ℝ 2 (normal Ω) z‖ ≤ N_b)
    {z_map : V n → V (n + 1)} (hz_cd : ContDiff ℝ ∞ z_map) (hz0 : z_map 0 = z)
    (hz1 : ‖fderiv ℝ z_map 0‖ ≤ 1) (hz2 : ‖iteratedFDeriv ℝ 2 z_map 0‖ ≤ B2)
    (i : Fin (n + 1)) :
    ∀ k ≤ 2, ‖iteratedFDeriv ℝ k (fun u : V n => ((nv (z_map u) i : ℝ) : ℂ)) 0‖ ≤ D_ch * N_b := by
  intro k hk
  let proj_i : V (n + 1) →L[ℝ] ℝ := EuclideanSpace.proj i
  let fa : V (n + 1) → ℂ := fun q => ((nv q i : ℝ) : ℂ)
  have hfa_cd : ContDiff ℝ ∞ fa := Complex.ofRealCLM.contDiff.comp (proj_i.contDiff.comp hnv_cd)
  have hfa_b : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j fa (z_map 0)‖ ≤ N_b := fun j hj => by
    rw [hz0]
    have hcomp : fa = (Complex.ofRealCLM.comp proj_i) ∘ nv := rfl
    rw [hcomp, (Complex.ofRealCLM.comp proj_i).iteratedFDeriv_comp_left
      ((hnv_cd.of_le (by simp : (j : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffAt) le_rfl]
    have hL_le : ‖(Complex.ofRealCLM.comp proj_i).compContinuousMultilinearMap (iteratedFDeriv ℝ j nv z)‖ ≤
        ‖iteratedFDeriv ℝ j nv z‖ := by
      refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => ?_
      change ‖((iteratedFDeriv ℝ j nv z v i : ℝ) : ℂ)‖ ≤ _; rw [Complex.norm_real]
      exact (PiLp.norm_apply_le _ i).trans ((iteratedFDeriv ℝ j nv z).le_opNorm v)
    refine hL_le.trans ?_
    have hnv_it : ∀ (f₁ f₂ : V (n + 1) → V (n + 1)) (u₀ : V (n + 1)) (m : ℕ), f₁ =ᶠ[𝓝 u₀] f₂ →
        iteratedFDeriv ℝ m f₁ u₀ = iteratedFDeriv ℝ m f₂ u₀ := by
      intro f₁ f₂ u₀ m; induction m generalizing u₀ with
      | zero => intro h; ext w; simp [iteratedFDeriv_zero_apply, h.eq_of_nhds]
      | succ m ih =>
        intro h; ext w; rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left]
        rw [Filter.EventuallyEq.fderiv_eq (h.eventuallyEq_nhds.mono fun q hq => ih q hq)]
    rw [hnv_it _ _ z j hnv_eq]
    interval_cases j
    · rw [norm_iteratedFDeriv_zero, normal_norm hΩ hz]; exact hNb1
    · rw [norm_iteratedFDeriv_one]; exact hN1
    · exact hN2
  exact (norm_iteratedFDeriv_comp_C2_le (hfa_cd.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω)))
    (hz_cd.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))) (by linarith only [hNb1]) zero_le_one hB2
    hfa_b hz1 hz2 k hk).trans (mul_le_mul_of_nonneg_right hDch_ge (by linarith only [hNb1]))

/-- Factored `C^2` bound for `u ↦ partialAt i f (z_map u)` at `0` (keeps heartbeats low). -/
private theorem norm_iteratedFDeriv_partialAt_comp_unif_C2_le
    {f : Func (n + 1)} (hf_cd : ContDiff ℝ ∞ f) {z : V (n + 1)}
    {M_fw B2 D_ch : ℝ} (hMfw_nn : 0 ≤ M_fw) (hB2 : 0 ≤ B2)
    (hDch_ge : max 1 (max 1 (B2 + 1 ^ 2)) ≤ D_ch)
    (hfw_b : ∀ k ≤ 3, ‖iteratedFDeriv ℝ k f z‖ ≤ M_fw)
    {z_map : V n → V (n + 1)} (hz_cd : ContDiff ℝ ∞ z_map) (hz0 : z_map 0 = z)
    (hz1 : ‖fderiv ℝ z_map 0‖ ≤ 1) (hz2 : ‖iteratedFDeriv ℝ 2 z_map 0‖ ≤ B2)
    (i : Fin (n + 1)) :
    ∀ k ≤ 2, ‖iteratedFDeriv ℝ k (fun u : V n => partialAt i f (z_map u)) 0‖ ≤ D_ch * M_fw := by
  intro k hk
  let fb : Func (n + 1) := partialAt i f
  have hfb_cd : ContDiff ℝ ∞ fb := smooth_partial hf_cd i
  have hfb_b : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j fb (z_map 0)‖ ≤ M_fw := fun j hj => by
    rw [hz0]
    have hcomp : fb = (ContinuousLinearMap.apply ℝ ℂ (axis i)) ∘ fderiv ℝ f := rfl
    rw [hcomp, (ContinuousLinearMap.apply ℝ ℂ (axis i)).iteratedFDeriv_comp_left
      (((hf_cd.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).of_le
        (by simp : (j : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffAt) le_rfl]
    have hL_le : ‖(ContinuousLinearMap.apply ℝ ℂ (axis i)).compContinuousMultilinearMap
          (iteratedFDeriv ℝ j (fderiv ℝ f) z)‖ ≤
        ‖iteratedFDeriv ℝ (j + 1) f z‖ := by
      rw [← norm_iteratedFDeriv_fderiv]
      refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => ?_
      change ‖iteratedFDeriv ℝ j (fderiv ℝ f) z v (axis i)‖ ≤ _
      have hax : ‖axis i‖ = 1 := by simp [axis, EuclideanSpace.single, PiLp.norm_single]
      exact ((iteratedFDeriv ℝ j (fderiv ℝ f) z v).le_opNorm (axis i)).trans
        (by rw [hax, mul_one]; exact (iteratedFDeriv ℝ j (fderiv ℝ f) z).le_opNorm v)
    exact hL_le.trans (hfw_b (j + 1) (by omega))
  exact (norm_iteratedFDeriv_comp_C2_le (hfb_cd.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω)))
    (hz_cd.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))) hMfw_nn zero_le_one hB2
    hfb_b hz1 hz2 k hk).trans (mul_le_mul_of_nonneg_right hDch_ge hMfw_nn)

/-- Uniform pointwise bound on `‖liftWall Ω r_c hr_c w (freeWave ... t) x‖` and
`‖lap (liftWall Ω r_c hr_c w (freeWave ... t)) x‖` over `t ∈ Icc a b` (no separation needed). -/
theorem exists_liftWall_freeWave_unif_bound {Ω : Set (V (n + 1))} (hΩ : Domain Ω)
    {r_c : ℝ} (hr_c : 0 < r_c)
    (hcol : ∀ x : V (n + 1), |sd Ω x| ≤ r_c → ContDiffAt ℝ ∞ (sd Ω) x ∧ retract Ω x ∈ frontier Ω)
    (w : Wall) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (y : V (n + 1)) {p : V (n + 1)} (hp : ‖p‖ ≤ 2) (t₀ : ℝ) (F : 𝓢(V (n + 1), ℂ))
    (a b : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a b, ∀ x : V (n + 1),
      ‖liftWall Ω r_c hr_c w (freeWave h y p t₀ F t) x‖ ≤ M ∧
      ‖lap (liftWall Ω r_c hr_c w (freeWave h y p t₀ F t)) x‖ ≤ M := by
  obtain ⟨C_lift, hClift, hlift⟩ := exists_liftWall_C2_bound hΩ hr_c hcol
  obtain ⟨r₀, B, hr₀, hB_nn, hatlas⟩ := exists_uniform_boundary_atlas hΩ
  have hfr_comp : IsCompact (frontier Ω) :=
    hΩ.2.2.2.1.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hnorm_cd_at : ∀ z ∈ frontier Ω, ContDiffAt ℝ ∞ (normal Ω) z := fun z hz => by
    have heq : normal Ω = fun q => -gradient (sd Ω) q := by ext q; simp [normal]
    rw [heq]
    exact ((InnerProductSpace.toDual ℝ (V (n + 1))).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp z
      ((hΩ.2.2.2.2 z hz).fderiv_right (by simp))).neg
  obtain ⟨N1_raw, hN1_raw⟩ := hfr_comp.exists_bound_of_continuousOn
    (fun z hz => (((hnorm_cd_at z hz).fderiv_right (m := (0 : ℕ∞ω)) (by simp)).continuousAt.norm).continuousWithinAt)
  obtain ⟨N2_raw, hN2_raw⟩ := hfr_comp.exists_bound_of_continuousOn
    (fun z hz => (((hnorm_cd_at z hz).iteratedFDeriv_right (m := 0) (i := 2) (by simp)).continuousAt.norm).continuousWithinAt)
  let N_b : ℝ := max 1 (max N1_raw N2_raw)
  have hNb1 : 1 ≤ N_b := le_max_left _ _
  have hN1 : ∀ z ∈ frontier Ω, ‖fderiv ℝ (normal Ω) z‖ ≤ N_b := fun z hz => by
    have h1 := hN1_raw z hz; rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hN2 : ∀ z ∈ frontier Ω, ‖iteratedFDeriv ℝ 2 (normal Ω) z‖ ≤ N_b := fun z hz => by
    have h1 := hN2_raw z hz; rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans ((le_max_right _ _).trans (le_max_right _ _))
  let Tmax : ℝ := max |a - t₀| |b - t₀|
  let M_fw : ℝ := (4 * (1 + ((n + 1 : ℕ) : ℝ))) ^ 3 * Real.pi ^ (((n + 1 : ℕ) : ℝ) / 2) *
    (Real.sqrt h) ^ (-((n + 1 : ℕ) : ℝ) / 2 - 6) * (1 + 2 * Tmax) ^ (n + 4) * schwartzL2 (n + 4) F
  have hMfw_nn : 0 ≤ M_fw := mul_nonneg (by positivity) (schwartzL2_nonneg _ _)
  let D_ch : ℝ := max 1 (B 2 + 1)
  have hDch1 : 1 ≤ D_ch := le_max_left _ _
  let M_bd : ℝ := 16 * ((n + 1 : ℕ) : ℝ) * D_ch ^ 2 * N_b * M_fw
  have hMbd_nn : 0 ≤ M_bd := mul_nonneg (by positivity) hMfw_nn
  refine ⟨C_lift * M_bd, mul_nonneg (by linarith) hMbd_nn, fun t ht x => ?_⟩
  have hdt_le : |t - t₀| ≤ Tmax := by
    dsimp only [Tmax]; rw [abs_le]
    have ha' := abs_le.mp (le_max_left |a - t₀| |b - t₀|)
    have hb' := abs_le.mp (le_max_right |a - t₀| |b - t₀|)
    constructor <;> linarith [ht.1, ht.2]
  have hfw_b : ∀ z : V (n + 1), ∀ k ≤ 3, ‖iteratedFDeriv ℝ k (freeWave h y p t₀ F t) z‖ ≤ M_fw := fun z k hk => by
    have h1 := freeWave_iteratedFDeriv_le_unif hh hh1 y hp t₀ F t z k hk
    refine h1.trans ?_
    have hpow : (1 + 2 * |t - t₀|) ^ (n + 1 + 3) ≤ (1 + 2 * Tmax) ^ (n + 4) := by
      rw [show n + 1 + 3 = n + 4 by omega]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    have hstep := mul_le_mul_of_nonneg_right hpow (schwartzL2_nonneg (n + 4) F)
    have hmul := mul_le_mul_of_nonneg_left hstep
      (by positivity : 0 ≤ (4 * (1 + ((n + 1 : ℕ) : ℝ))) ^ 3 * Real.pi ^ (((n + 1 : ℕ) : ℝ) / 2) *
        (Real.sqrt h) ^ (-((n + 1 : ℕ) : ℝ) / 2 - 6))
    simpa only [M_fw, show n + 1 + 3 = n + 4 by omega, mul_assoc] using hmul
  -- Build smooth collar normal field nv matching normal Ω near frontier Ω
  let η : V (n + 1) → ℝ := fun z => collarBump r_c hr_c (sd Ω z)
  let nv : V (n + 1) → V (n + 1) := fun z => if |sd Ω z| < r_c then η z • normal Ω z else 0
  have hnv_cd : ContDiff ℝ ∞ nv := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : |sd Ω z| < r_c
    · have hev : nv =ᶠ[𝓝 z] fun q => η q • normal Ω q :=
        Filter.Eventually.mono ((isOpen_lt (Collar.sd_cont Ω).abs continuous_const).mem_nhds hz) fun q hq => by
          simp [nv, hq]
      have hsd_cd : ContDiffAt ℝ ∞ (sd Ω) z := (hcol z hz.le).1
      have hη_cd : ContDiffAt ℝ ∞ η z := (collarBump r_c hr_c).contDiff.contDiffAt.comp z hsd_cd
      have hn_cd : ContDiffAt ℝ ∞ (normal Ω) z := by
        have heq : normal Ω = fun q => -gradient (sd Ω) q := by ext q; simp [normal]
        rw [heq]
        exact ((InnerProductSpace.toDual ℝ (V (n + 1))).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp z
          (hsd_cd.fderiv_right (by simp))).neg
      exact (hη_cd.smul hn_cd).congr_of_eventuallyEq hev
    · have hgt : r_c / 2 < |sd Ω z| := by linarith [not_lt.mp hz]
      have hev : nv =ᶠ[𝓝 z] fun _ => (0 : V (n + 1)) :=
        Filter.Eventually.mono ((isOpen_lt continuous_const (Collar.sd_cont Ω).abs).mem_nhds hgt) fun q hq => by
          unfold nv; split_ifs with hlt
          · have hη0 : η q = 0 := (collarBump r_c hr_c).zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hq.le)
            simp [hη0]
          · rfl
      exact contDiffAt_const.congr_of_eventuallyEq hev
  apply hlift w (freeWave h y p t₀ F t) (freeWave_contDiff_space h y p t₀ F t) M_bd hMbd_nn
  intro z hz
  obtain ⟨ch, _, hchB⟩ := hatlas z hz
  refine ⟨ch, fun r hr => ?_⟩
  let z_map : V n → V (n + 1) := fun u => z + ch.Q.symm (insertV (Fin.last n) u (ch.φ u))
  have hz0 : z_map 0 = z := by
    have h0 : insertV (Fin.last n) (0 : V n) (ch.φ 0) = 0 := by
      ext l; rcases Fin.eq_self_or_eq_succAbove (Fin.last n) l with rfl | ⟨j, rfl⟩
      · simp [insertV_apply_self, ch.hφ_zero]
      · simp only [insertV_apply_succAbove]; rfl
    simp [z_map, h0]
  have hz_cd : ContDiff ℝ ∞ z_map :=
    contDiff_const.add (ch.Q.symm.toContinuousLinearMap.contDiff.comp
      ((insertLastCLM n).contDiff.comp (contDiff_id.prodMk ch.hφ_smooth)))
  have hz1 : ‖fderiv ℝ z_map 0‖ ≤ 1 := by
    let L0 : V n →L[ℝ] V (n + 1) :=
      ch.Q.symm.toContinuousLinearMap.comp ((insertLastCLM n).comp ((ContinuousLinearMap.id ℝ (V n)).prod 0))
    have hd : HasFDerivAt z_map L0 0 := by
      have hφ0 : HasFDerivAt ch.φ (0 : V n →L[ℝ] ℝ) 0 := by
        rw [← ch.hφ_deriv]; exact (ch.hφ_smooth.differentiable (by simp) 0).hasFDerivAt
      have h1 := ((hasFDerivAt_id (𝕜 := ℝ) (0 : V n)).prodMk hφ0)
      exact ((ch.Q.symm.toContinuousLinearMap.hasFDerivAt.comp _ ((insertLastCLM n).hasFDerivAt.comp _ h1)).const_add z)
    rw [hd.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    change ‖ch.Q.symm (insertV (Fin.last n) v 0)‖ ≤ 1 * ‖v‖
    rw [one_mul, ch.Q.symm.norm_map, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine le_of_eq ?_
    congr 1; rw [Fin.sum_univ_castSucc, insertV_apply_self]; simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    refine Finset.sum_congr rfl fun j _ => by rw [← Fin.succAbove_last, insertV_apply_succAbove]
  have hz2 : ‖iteratedFDeriv ℝ 2 z_map 0‖ ≤ B 2 := by
    let L0 : V n →L[ℝ] V (n + 1) :=
      ch.Q.symm.toContinuousLinearMap.comp ((insertLastCLM n).comp ((ContinuousLinearMap.id ℝ (V n)).prod 0))
    let L1 : ℝ →L[ℝ] V (n + 1) := (ContinuousLinearMap.id ℝ ℝ).smulRight (ch.Q.symm (axis (Fin.last n)))
    have hsp : z_map = fun u => z + L0 u + L1 (ch.φ u) := by
      ext u k
      have hins : insertV (Fin.last n) u (ch.φ u) = insertV (Fin.last n) u 0 + ch.φ u • axis (Fin.last n) := by
        ext l; rcases Fin.eq_self_or_eq_succAbove (Fin.last n) l with rfl | ⟨j, rfl⟩
        · simp [insertV_apply_self, axis, EuclideanSpace.single]
        · rw [PiLp.add_apply, insertV_apply_succAbove, insertV_apply_succAbove]
          simp [axis, EuclideanSpace.single]
      change (z + ch.Q.symm (insertV (Fin.last n) u (ch.φ u))) k = _
      rw [hins, map_add, map_smul]; simp [L0, L1, add_assoc]
    have hfd : fderiv ℝ z_map = fun u => L0 + L1.comp (fderiv ℝ ch.φ u) := funext fun u => by
      rw [hsp]
      exact ((L0.hasFDerivAt.const_add z).add
        (L1.hasFDerivAt.comp u (ch.hφ_smooth.differentiable (by simp) u).hasFDerivAt)).fderiv
    rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, hfd]
    have hd2 : HasFDerivAt (fun u => L0 + L1.comp (fderiv ℝ ch.φ u))
        ((ContinuousLinearMap.compL ℝ (V n) ℝ (V (n + 1)) L1).comp (fderiv ℝ (fderiv ℝ ch.φ) 0)) 0 :=
      ((ContinuousLinearMap.compL ℝ (V n) ℝ (V (n + 1)) L1).hasFDerivAt.comp 0
        ((ch.hφ_smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp) 0).hasFDerivAt).const_add L0
    rw [hd2.fderiv]
    have hL1 : ‖L1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun s => by
      change ‖s • ch.Q.symm (axis (Fin.last n))‖ ≤ 1 * ‖s‖
      rw [norm_smul, ch.Q.symm.norm_map, axis, EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one, one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (hB_nn 2) fun v => ?_
    change ‖L1.comp (fderiv ℝ (fderiv ℝ ch.φ) 0 v)‖ ≤ _
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul_of_nonneg_right hL1 (norm_nonneg _)).trans ?_)
    rw [one_mul]
    have hfb := hchB 2 0; rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at hfb
    exact ((fderiv ℝ (fderiv ℝ ch.φ) 0).le_opNorm v).trans (mul_le_mul_of_nonneg_right hfb (norm_nonneg v))
  have hDch_ge : max 1 (max 1 (B 2 + 1 ^ 2)) ≤ D_ch := by
    dsimp only [D_ch]; simp only [one_pow]; exact max_le (le_max_left _ _) (max_le (le_max_left _ _) (le_max_right _ _))
  cases w with
  | dirichlet =>
    have hbd := norm_iteratedFDeriv_comp_C2_le
      ((freeWave_contDiff_space h y p t₀ F t).of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω)))
      (hz_cd.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))) hMfw_nn zero_le_one (hB_nn 2)
      (fun k hk => by rw [hz0]; exact hfw_b z k (by omega)) hz1 hz2 r hr
    refine hbd.trans (mul_le_mul_of_nonneg_right ?_ hMfw_nn)
    have h1n : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hd2 : D_ch ≤ D_ch ^ 2 := by rw [sq]; exact le_mul_of_one_le_right (by linarith only [hDch1]) hDch1
    have hnd : D_ch ^ 2 ≤ ((n + 1 : ℕ) : ℝ) * D_ch ^ 2 := le_mul_of_one_le_left (sq_nonneg _) h1n
    have hndN : ((n + 1 : ℕ) : ℝ) * D_ch ^ 2 ≤ ((n + 1 : ℕ) : ℝ) * D_ch ^ 2 * N_b :=
      le_mul_of_one_le_right (mul_nonneg (by linarith only [h1n]) (sq_nonneg _)) hNb1
    linarith only [hDch_ge, hd2, hnd, hndN, sq_nonneg D_ch]
  | neumann =>
    have hnv_eq : ∀ᶠ q in 𝓝 z, nv q = normal Ω q := by
      have hopen4 : IsOpen {q : V (n + 1) | |sd Ω q| < r_c / 4} := isOpen_lt (Collar.sd_cont Ω).abs continuous_const
      filter_upwards [hopen4.mem_nhds (by change |sd Ω z| < r_c / 4; rw [sd_boundary hz, abs_zero]; linarith)] with q hq
      have hlt : |sd Ω q| < r_c := lt_trans hq (by linarith)
      have hη1 : η q = 1 := (collarBump r_c hr_c).one_of_mem_closedBall (by rw [mem_closedBall, Real.dist_eq, sub_zero]; exact hq.le)
      simp [nv, hlt, hη1]
    let proj_i : Fin (n + 1) → (V (n + 1) →L[ℝ] ℝ) := fun i => EuclideanSpace.proj i
    let g_i : Fin (n + 1) → V n → ℂ := fun i u =>
      ((nv (z_map u) i : ℝ) : ℂ) * partialAt i (freeWave h y p t₀ F t) (z_map u)
    have htr_ev : (fun u : V n => wallTraceVal Ω .neumann (freeWave h y p t₀ F t) (z_map u)) =ᶠ[𝓝 0]
        fun u => ∑ i : Fin (n + 1), g_i i u := by
      filter_upwards [hz_cd.continuous.continuousAt.eventually (by rwa [hz0])] with u hu
      change fderiv ℝ (freeWave h y p t₀ F t) (z_map u) (normal Ω (z_map u)) = _
      have hexp : normal Ω (z_map u) = ∑ i : Fin (n + 1), (normal Ω (z_map u) i) • axis i := by
        ext k; simp [axis, EuclideanSpace.single, Pi.single_apply]
      conv_lhs => rw [hexp, map_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [map_smul, Complex.real_smul, ← hu]; rfl
    have hev_it : ∀ (f₁ f₂ : V n → ℂ) (u₀ : V n) (k : ℕ), f₁ =ᶠ[𝓝 u₀] f₂ →
        iteratedFDeriv ℝ k f₁ u₀ = iteratedFDeriv ℝ k f₂ u₀ := by
      intro f₁ f₂ u₀ k; induction k generalizing u₀ with
      | zero => intro h; ext m; simp [iteratedFDeriv_zero_apply, h.eq_of_nhds]
      | succ k ih =>
        intro h; ext m; rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left]
        rw [Filter.EventuallyEq.fderiv_eq (h.eventuallyEq_nhds.mono fun q hq => ih q hq)]
    rw [hev_it _ _ 0 r htr_ev]
    have hgi_cd : ∀ i : Fin (n + 1), ContDiff ℝ ∞ (g_i i) := fun i =>
      (Complex.ofRealCLM.contDiff.comp ((proj_i i).contDiff.comp (hnv_cd.comp hz_cd))).mul
        ((smooth_partial (freeWave_contDiff_space h y p t₀ F t) i).comp hz_cd)
    rw [congrFun (iteratedFDeriv_sum (u := Finset.univ) fun i _ =>
      (hgi_cd i).of_le (by simp : (r : ℕ∞ω) ≤ (∞ : ℕ∞ω))) 0, Finset.sum_apply]
    refine (norm_sum_le _ _).trans ?_
    have hterm_b : ∀ i : Fin (n + 1), ‖iteratedFDeriv ℝ r (g_i i) 0‖ ≤ 16 * D_ch ^ 2 * N_b * M_fw := fun i => by
      let a_i : V n → ℂ := fun u => ((nv (z_map u) i : ℝ) : ℂ)
      let b_i : V n → ℂ := fun u => partialAt i (freeWave h y p t₀ F t) (z_map u)
      have ha_cd : ContDiff ℝ ∞ a_i := Complex.ofRealCLM.contDiff.comp ((proj_i i).contDiff.comp (hnv_cd.comp hz_cd))
      have hb_cd : ContDiff ℝ ∞ b_i := (smooth_partial (freeWave_contDiff_space h y p t₀ F t) i).comp hz_cd
      have ha_b : ∀ k ≤ 2, ‖iteratedFDeriv ℝ k a_i 0‖ ≤ D_ch * N_b :=
        norm_iteratedFDeriv_nv_coord_comp_C2_le hΩ hnv_cd hz hnv_eq hNb1 (hB_nn 2) hDch_ge
          (hN1 z hz) (hN2 z hz) hz_cd hz0 hz1 hz2 i
      have hb_b : ∀ k ≤ 2, ‖iteratedFDeriv ℝ k b_i 0‖ ≤ D_ch * M_fw :=
        norm_iteratedFDeriv_partialAt_comp_unif_C2_le (freeWave_contDiff_space h y p t₀ F t)
          hMfw_nn (hB_nn 2) hDch_ge (hfw_b z) hz_cd hz0 hz1 hz2 i
      refine (norm_iteratedFDeriv_mul_le (ha_cd.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω)))
        (hb_cd.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))) 0 (by exact_mod_cast hr : (r : ℕ∞ω) ≤ (2 : ℕ∞ω))).trans ?_
      have ht : ∀ j ∈ Finset.range (r + 1),
          (r.choose j : ℝ) * ‖iteratedFDeriv ℝ j a_i 0‖ * ‖iteratedFDeriv ℝ (r - j) b_i 0‖ ≤
            (r.choose j : ℝ) * (D_ch * N_b) * (D_ch * M_fw) := fun j hj =>
        mul_le_mul (mul_le_mul_of_nonneg_left (ha_b j ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hr))
          (Nat.cast_nonneg _)) (hb_b (r - j) (by omega)) (norm_nonneg _) (by positivity)
      refine (Finset.sum_le_sum ht).trans ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
      have h2r : (2 : ℝ) ^ r ≤ 4 := (pow_le_pow_right₀ (by norm_num) hr).trans_eq (by norm_num)
      have hnn : 0 ≤ D_ch ^ 2 * N_b * M_fw := mul_nonneg (by positivity) hMfw_nn
      calc (2 : ℝ) ^ r * (D_ch * N_b) * (D_ch * M_fw) = (2 : ℝ) ^ r * (D_ch ^ 2 * N_b * M_fw) := by ring
        _ ≤ 4 * (D_ch ^ 2 * N_b * M_fw) := mul_le_mul_of_nonneg_right h2r hnn
        _ ≤ 16 * D_ch ^ 2 * N_b * M_fw := by linarith only [hnn]
    refine (Finset.sum_le_sum fun i _ => hterm_b i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [M_bd]; ring_nf; exact le_rfl

/-- Dominated differentiation of `r ↦ pair Ω (u r) (S.φ j).f` on `Icc 0 T`. -/
theorem pair_hasDerivAt_of_uniform_bound {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d}
    (hΩ : Domain Ω) (hS : BasisFor Ω D σ S) {T M_ut : ℝ} (_hT : 0 ≤ T) (_hM : 0 ≤ M_ut)
    (u ut : ℝ → Func d)
    (hu_cont : ∀ r ∈ Icc (-1) (T + 1), Continuous (u r))
    (hut_cont : ∀ r ∈ Icc (-1) (T + 1), Continuous (ut r))
    (hut_bd : ∀ r ∈ Icc (-1) (T + 1), ∀ x ∈ Ω, ‖ut r x‖ ≤ M_ut)
    (hderiv : ∀ r ∈ Icc (-1) (T + 1), ∀ x ∈ Ω, HasDerivAt (fun s => u s x) (ut r x) r) :
    ∀ j : ℕ, ∀ s ∈ Icc 0 T,
      HasDerivAt (fun r => pair Ω (u r) (S.φ j).f) (pair Ω (ut s) (S.φ j).f) s := by
  intro j s hs
  have := Dirichlet.finite_dx hΩ.2.2.2.1
  have hφ_mem : MemLp (S.φ j).f 2 (dx Ω) := (hS.1 j).1.1.1
  have hφ_int : Integrable (fun x => ‖(S.φ j).f x‖) (dx Ω) := hφ_mem.integrable one_le_two |>.norm
  have hball_sub : Metric.ball s 1 ⊆ Icc (-1) (T + 1) := fun r hr => by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr
    exact ⟨by linarith [hs.1, hr.1], by linarith [hs.2, hr.2]⟩
  have hleib := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := dx Ω)
    (F := fun r x => u r x * conj ((S.φ j).f x))
    (F' := fun r x => ut r x * conj ((S.φ j).f x))
    (bound := fun x => M_ut * ‖(S.φ j).f x‖)
    (s := Metric.ball s 1) (Metric.ball_mem_nhds s zero_lt_one)
    (Filter.Eventually.mono (Metric.ball_mem_nhds s zero_lt_one) fun r hr =>
      ((hu_cont r (hball_sub hr)).aestronglyMeasurable.mul hφ_mem.star.aestronglyMeasurable))
    ((bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 (hu_cont s (hball_sub (Metric.mem_ball_self zero_lt_one)))).integrable_mul hφ_mem.star)
    ((hut_cont s (hball_sub (Metric.mem_ball_self zero_lt_one))).aestronglyMeasurable.mul hφ_mem.star.aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with x hx r hr
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_right (hut_bd r (hball_sub hr) x hx) (norm_nonneg _))
    (hφ_int.const_mul M_ut)
    (by
      filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with x hx r hr
      exact (hderiv r (hball_sub hr) x hx).mul_const (conj ((S.φ j).f x)))
  exact hleib.2

/-- Dominated continuity of `s ↦ pair Ω (F s) (S.φ j).f` on `Icc 0 T`. -/
theorem pair_continuousOn_of_uniform_bound {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d}
    (hΩ : Domain Ω) (hS : BasisFor Ω D σ S) {T M : ℝ} (_hM : 0 ≤ M)
    (F : ℝ → Func d)
    (hF_cont : ∀ s ∈ Icc (-1) (T + 1), Continuous (F s))
    (hF_bd : ∀ s ∈ Icc (-1) (T + 1), ∀ x ∈ Ω, ‖F s x‖ ≤ M)
    (hF_time : ∀ x ∈ Ω, Continuous fun s => F s x) :
    ∀ j : ℕ, ContinuousOn (fun s => pair Ω (F s) (S.φ j).f) (Icc 0 T) := by
  intro j s hs
  have := Dirichlet.finite_dx hΩ.2.2.2.1
  have hφ_mem : MemLp (S.φ j).f 2 (dx Ω) := (hS.1 j).1.1.1
  have hφ_int : Integrable (fun x => ‖(S.φ j).f x‖) (dx Ω) := hφ_mem.integrable one_le_two |>.norm
  have hball_sub : Metric.ball s 1 ⊆ Icc (-1) (T + 1) := fun r hr => by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr
    exact ⟨by linarith [hs.1, hr.1], by linarith [hs.2, hr.2]⟩
  refine (continuousAt_of_dominated (μ := dx Ω)
    (F := fun r x => F r x * conj ((S.φ j).f x))
    (bound := fun x => M * ‖(S.φ j).f x‖)
    (Filter.Eventually.mono (Metric.ball_mem_nhds s zero_lt_one) fun r hr =>
      ((hF_cont r (hball_sub hr)).aestronglyMeasurable.mul hφ_mem.star.aestronglyMeasurable))
    (Filter.Eventually.mono (Metric.ball_mem_nhds s zero_lt_one) fun r hr => by
      filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with x hx
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_right (hF_bd r (hball_sub hr) x hx) (norm_nonneg _))
    (hφ_int.const_mul M)
    (by
      filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with x hx
      exact ((hF_time x hx).mul continuous_const).continuousAt)).continuousWithinAt

/-- Complement `L²` Cauchy-Schwarz truncation: replacing `∫_Ω conj(packet) * f` by `∫_{ℝ^d} conj(packet) * f`
costs at most `((1 + d)^m * schwartzL2 m gaussSchwartz) * (√h / R)^m * √(∫_{ℝ^d} ‖f‖²)`. -/
theorem norm_pair_sub_integral_le_complement {Ω : Set (V d)} (hΩ : Domain Ω)
    {x₀ p : V d} {R h : ℝ} (hR : 0 < R) (hsd : R ≤ sd Ω x₀) (hh : 0 < h) (m : ℕ)
    {f : Func d} (hf_sq : Integrable (fun x : V d => ‖f x‖ ^ 2) volume)
    (hf_prod : Integrable (fun x : V d => conj (packet h x₀ p x) * f x) volume) :
    ‖(∫ x in Ω, conj (packet h x₀ p x) * f x) - (∫ x : V d, conj (packet h x₀ p x) * f x)‖ ≤
      ((1 + (d : ℝ)) ^ m * schwartzL2 m (gaussSchwartz (d := d))) * (Real.sqrt h / R) ^ m *
        Real.sqrt (∫ x : V d, ‖f x‖ ^ 2) := by
  have hsplit := integral_add_compl hΩ.2.2.1.measurableSet hf_prod
  have hsub : (∫ x in Ω, conj (packet h x₀ p x) * f x) - (∫ x : V d, conj (packet h x₀ p x) * f x) =
      -(∫ x in Ωᶜ, conj (packet h x₀ p x) * f x) := by rw [← hsplit]; ring
  rw [hsub, norm_neg]
  obtain ⟨hg_int, hg_bd⟩ := packet_complement_L2_decay hΩ hR hsd hh m
  have hf_compl : IntegrableOn (fun x : V d => ‖f x‖ ^ 2) Ωᶜ volume := hf_sq.integrableOn
  -- Elementary Cauchy-Schwarz on Ωᶜ: ∫ ‖g‖ * ‖f‖ ≤ √(∫ ‖g‖²) * √(∫ ‖f‖²)
  let A : ℝ := ∫ x in Ωᶜ, ‖packet h x₀ p x‖ ^ 2
  let B : ℝ := ∫ x in Ωᶜ, ‖f x‖ ^ 2
  have hA_nn : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hB_nn : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  have hcs : (∫ x in Ωᶜ, ‖conj (packet h x₀ p x) * f x‖) ≤ Real.sqrt A * Real.sqrt B := by
    have hprod_int : IntegrableOn (fun x : V d => ‖conj (packet h x₀ p x) * f x‖) Ωᶜ volume :=
      hf_prod.integrableOn.norm
    have hfor_eps : ∀ ε : ℝ, 0 < ε →
        (∫ x in Ωᶜ, ‖conj (packet h x₀ p x) * f x‖) ≤ (1 / 2 : ℝ) * (ε * A + ε⁻¹ * B) := fun ε hε => by
      have hdom : IntegrableOn (fun x : V d => (1 / 2 : ℝ) * (ε * ‖packet h x₀ p x‖ ^ 2 + ε⁻¹ * ‖f x‖ ^ 2)) Ωᶜ volume :=
        ((hg_int.const_mul ε).add (hf_compl.const_mul ε⁻¹)).const_mul (1 / 2 : ℝ)
      have hpt : ∀ x ∈ Ωᶜ, ‖conj (packet h x₀ p x) * f x‖ ≤
          (1 / 2 : ℝ) * (ε * ‖packet h x₀ p x‖ ^ 2 + ε⁻¹ * ‖f x‖ ^ 2) := fun x _ => by
        rw [norm_mul, RCLike.norm_conj]
        have hsq : 0 ≤ (Real.sqrt ε * ‖packet h x₀ p x‖ - (Real.sqrt ε)⁻¹ * ‖f x‖) ^ 2 := sq_nonneg _
        have hε_sq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
        have hεi_sq : ((Real.sqrt ε)⁻¹) ^ 2 = ε⁻¹ := by rw [inv_pow, hε_sq]
        have hcross : Real.sqrt ε * (Real.sqrt ε)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr hε).ne'
        have hexp : (Real.sqrt ε * ‖packet h x₀ p x‖ - (Real.sqrt ε)⁻¹ * ‖f x‖) ^ 2 =
            ε * ‖packet h x₀ p x‖ ^ 2 - 2 * (‖packet h x₀ p x‖ * ‖f x‖) + ε⁻¹ * ‖f x‖ ^ 2 := by
          have h1 : (Real.sqrt ε * ‖packet h x₀ p x‖) ^ 2 = ε * ‖packet h x₀ p x‖ ^ 2 := by rw [mul_pow, hε_sq]
          have h2 : ((Real.sqrt ε)⁻¹ * ‖f x‖) ^ 2 = ε⁻¹ * ‖f x‖ ^ 2 := by rw [mul_pow, hεi_sq]
          have h3 : Real.sqrt ε * ‖packet h x₀ p x‖ * ((Real.sqrt ε)⁻¹ * ‖f x‖) = ‖packet h x₀ p x‖ * ‖f x‖ := by
            calc Real.sqrt ε * ‖packet h x₀ p x‖ * ((Real.sqrt ε)⁻¹ * ‖f x‖)
                = (Real.sqrt ε * (Real.sqrt ε)⁻¹) * (‖packet h x₀ p x‖ * ‖f x‖) := by ring
              _ = ‖packet h x₀ p x‖ * ‖f x‖ := by rw [hcross, one_mul]
          linarith only [show (Real.sqrt ε * ‖packet h x₀ p x‖ - (Real.sqrt ε)⁻¹ * ‖f x‖) ^ 2 =
            (Real.sqrt ε * ‖packet h x₀ p x‖) ^ 2 -
            2 * (Real.sqrt ε * ‖packet h x₀ p x‖ * ((Real.sqrt ε)⁻¹ * ‖f x‖)) +
            ((Real.sqrt ε)⁻¹ * ‖f x‖) ^ 2 by ring, h1, h2, h3]
        linarith only [hsq, hexp]
      calc (∫ x in Ωᶜ, ‖conj (packet h x₀ p x) * f x‖)
          ≤ ∫ x in Ωᶜ, (1 / 2 : ℝ) * (ε * ‖packet h x₀ p x‖ ^ 2 + ε⁻¹ * ‖f x‖ ^ 2) :=
              setIntegral_mono_on hprod_int hdom hΩ.2.2.1.measurableSet.compl hpt
        _ = (1 / 2 : ℝ) * (ε * A + ε⁻¹ * B) := by
              rw [integral_const_mul, integral_add (hg_int.const_mul ε) (hf_compl.const_mul ε⁻¹),
                integral_const_mul, integral_const_mul]
    by_cases hA0 : A = 0
    · have hle : ∀ δ : ℝ, 0 < δ → (∫ x in Ωᶜ, ‖conj (packet h x₀ p x) * f x‖) ≤ δ := fun δ hδ => by
        by_cases hB0 : B = 0
        · have := hfor_eps 1 one_pos; rw [hA0, hB0] at this; linarith only [this, hδ]
        · have hBpos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
          have := hfor_eps (B / δ) (div_pos hBpos hδ)
          rw [hA0, mul_zero, zero_add, inv_div] at this
          have heq : (1 / 2 : ℝ) * (δ / B * B) = δ / 2 := by field_simp [hBpos.ne']
          linarith only [this, heq, hδ]
      rw [hA0, Real.sqrt_zero, zero_mul]
      by_contra hgt; push Not at hgt
      linarith only [hgt, hle ((∫ x in Ωᶜ, ‖conj (packet h x₀ p x) * f x‖) / 2) (half_pos hgt)]
    · by_cases hB0 : B = 0
      · have hle : ∀ δ : ℝ, 0 < δ → (∫ x in Ωᶜ, ‖conj (packet h x₀ p x) * f x‖) ≤ δ := fun δ hδ => by
          have hApos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
          have := hfor_eps (δ / A) (div_pos hδ hApos)
          rw [hB0, mul_zero, add_zero] at this
          have heq : (1 / 2 : ℝ) * (δ / A * A) = δ / 2 := by field_simp [hApos.ne']
          linarith only [this, heq, hδ]
        rw [hB0, Real.sqrt_zero, mul_zero]
        by_contra hgt; push Not at hgt
        linarith only [hgt, hle ((∫ x in Ωᶜ, ‖conj (packet h x₀ p x) * f x‖) / 2) (half_pos hgt)]
      · have hApos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
        have hBpos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
        have hε := hfor_eps (Real.sqrt B / Real.sqrt A) (div_pos (Real.sqrt_pos.mpr hBpos) (Real.sqrt_pos.mpr hApos))
        have heq : (1 / 2 : ℝ) * (Real.sqrt B / Real.sqrt A * A + (Real.sqrt B / Real.sqrt A)⁻¹ * B) =
            Real.sqrt A * Real.sqrt B := by
          have hAs : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hApos).ne'
          have hBs : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hBpos).ne'
          rw [inv_div]
          field_simp [hAs, hBs]
          rw [Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn]; ring
        linarith only [hε, heq]
  have hsqrtA : Real.sqrt A ≤ ((1 + (d : ℝ)) ^ m * schwartzL2 m (gaussSchwartz (d := d))) * (Real.sqrt h / R) ^ m := by
    refine (Real.sqrt_le_sqrt hg_bd).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg (by positivity) (schwartzL2_nonneg _ _)),
      pow_mul', Real.sqrt_sq (pow_nonneg (div_pos (Real.sqrt_pos.mpr hh) hR).le m)]
  have hB_le : B ≤ ∫ x : V d, ‖f x‖ ^ 2 :=
    setIntegral_le_integral hf_sq (Eventually.of_forall fun _ => sq_nonneg _)
  exact (norm_integral_le_integral_norm _).trans (hcs.trans (mul_le_mul hsqrtA (Real.sqrt_le_sqrt hB_le)
    (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg (by positivity) (schwartzL2_nonneg _ _)) (by positivity))))

/-- Separated `C^2_u` boundary-chart bound for `i h Δ (freeWave ...)` (corollary of `mul_lap_freeWave`
and `exists_wallTraceVal_freeWave_chart_C2u_of_dist`). -/
theorem exists_wallTraceVal_mul_lap_freeWave_chart_C2u_of_dist {Ω : Set (V (n + 1))} (hΩ : Domain Ω)
    (B : ℕ → ℝ) (hB_nn : ∀ m, 0 ≤ B m) (m : ℕ) :
    ∃ C_sepL : ℝ, 1 ≤ C_sepL ∧
      ∀ {y : V (n + 1)} (_hy : y ∈ frontier Ω) (ch : BoundaryChart Ω y),
        (∀ k u, ‖iteratedFDeriv ℝ k ch.φ u‖ ≤ B k) →
      ∀ {h : ℝ}, 0 < h → h ≤ 1 →
      ∀ (y₀ : V (n + 1)) {p : V (n + 1)}, ‖p‖ ≤ 2 →
      ∀ (t₀ : ℝ) (F : 𝓢(V (n + 1), ℂ)) (w : Wall) (t : ℝ) {D : ℝ}, 0 < D →
        D ≤ ‖y - (y₀ + (2 * (t - t₀)) • p)‖ →
        ∀ r ≤ 2,
          ‖iteratedFDeriv ℝ r (fun u : V n =>
            wallTraceVal Ω w (fun x => Complex.I * (h : ℂ) * lap (freeWave h y₀ p t₀ F t) x)
              (y + ch.Q.symm (insertV (Fin.last n) u (ch.φ u)))) 0‖ ≤
            C_sepL * (Real.sqrt h) ^ (-((n + 1 : ℕ) : ℝ) / 2 - 8) * (Real.sqrt h / D) ^ m *
              (1 + 2 * |t - t₀|) ^ (m + n + 4) * schwartzL2 (m + n + 6) F := by
  obtain ⟨C_sep, hCsep, hsep⟩ := exists_wallTraceVal_freeWave_chart_C2u_of_dist hΩ B hB_nn m
  let C_sepL : ℝ := (4 + 5 * ((n + 1 : ℕ) : ℝ)) * C_sep
  refine ⟨C_sepL, by
      have h1 : (1 : ℝ) ≤ 4 + 5 * ((n + 1 : ℕ) : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (n + 1)]
      exact (le_mul_of_one_le_left (by linarith) h1).trans' hCsep,
    fun {y} hy ch hchB {h} hh hh1 y₀ {p} hp t₀ F w t {D} hD hdist r hr => ?_⟩
  let δ : ℝ := Real.sqrt h
  have hδ : 0 < δ := Real.sqrt_pos.mpr hh
  have hδ1 : δ ≤ 1 := Real.sqrt_le_one.mpr hh1
  have hδ2 : δ ^ 2 = h := Real.sq_sqrt hh.le
  let z_map : V n → V (n + 1) := fun u => y + ch.Q.symm (insertV (Fin.last n) u (ch.φ u))
  have htr_eq : (fun u : V n =>
      wallTraceVal Ω w (fun x => Complex.I * (h : ℂ) * lap (freeWave h y₀ p t₀ F t) x) (z_map u)) =
      ((-Complex.I * ((‖p‖ ^ 2 / h : ℝ) : ℂ)) • fun u => wallTraceVal Ω w (freeWave h y₀ p t₀ F t) (z_map u)) +
      ((-2 * ((δ⁻¹ : ℝ) : ℂ)) • ∑ i : Fin (n + 1), (p i : ℂ) •
        fun u => wallTraceVal Ω w (freeWave h y₀ p t₀ (coordDeriv i F) t) (z_map u)) +
      (Complex.I • ∑ i : Fin (n + 1),
        fun u => wallTraceVal Ω w (freeWave h y₀ p t₀ (coordDeriv i (coordDeriv i F)) t) (z_map u)) := by
    ext u
    have hfun : (fun x => Complex.I * (h : ℂ) * lap (freeWave h y₀ p t₀ F t) x) =
        fun x => ((-Complex.I * ((‖p‖ ^ 2 / h : ℝ) : ℂ)) * freeWave h y₀ p t₀ F t x +
          (-2 * ((δ⁻¹ : ℝ) : ℂ)) * ∑ i : Fin (n + 1), (p i : ℂ) * freeWave h y₀ p t₀ (coordDeriv i F) t x) +
          Complex.I * ∑ i : Fin (n + 1), freeWave h y₀ p t₀ (coordDeriv i (coordDeriv i F)) t x :=
      funext fun x => mul_lap_freeWave hh y₀ p t₀ F t x
    rw [hfun]
    have hcd0 := freeWave_contDiff_space h y₀ p t₀ F t
    have hcd1 : ∀ i : Fin (n + 1), ContDiff ℝ ∞ (fun x => (p i : ℂ) * freeWave h y₀ p t₀ (coordDeriv i F) t x) :=
      fun i => contDiff_const.mul (freeWave_contDiff_space h y₀ p t₀ (coordDeriv i F) t)
    have hcd2 : ∀ i : Fin (n + 1), ContDiff ℝ ∞ (freeWave h y₀ p t₀ (coordDeriv i (coordDeriv i F)) t) :=
      fun i => freeWave_contDiff_space h y₀ p t₀ (coordDeriv i (coordDeriv i F)) t
    rw [wallTraceVal_add Ω w ((contDiff_const.mul hcd0).add (contDiff_const.mul (ContDiff.sum fun i _ => hcd1 i)))
        (contDiff_const.mul (ContDiff.sum fun i _ => hcd2 i)),
      wallTraceVal_add Ω w (contDiff_const.mul hcd0) (contDiff_const.mul (ContDiff.sum fun i _ => hcd1 i)),
      wallTraceVal_const_mul Ω w _ hcd0,
      wallTraceVal_const_mul Ω w _ (ContDiff.sum fun i _ => hcd1 i),
      wallTraceVal_const_mul Ω w _ (ContDiff.sum fun i _ => hcd2 i),
      wallTraceVal_finset_sum Finset.univ Ω w _ (fun i _ => hcd1 i),
      wallTraceVal_finset_sum Finset.univ Ω w _ (fun i _ => hcd2 i)]
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    congr 2; congr 1
    refine Finset.sum_congr rfl fun i _ => wallTraceVal_const_mul Ω w _ (freeWave_contDiff_space h y₀ p t₀ _ t) _
  -- Note: smooth near 0 for each term
  have htr_cd : ∀ H : 𝓢(V (n + 1), ℂ), ContDiffAt ℝ ∞
      (fun u : V n => wallTraceVal Ω w (freeWave h y₀ p t₀ H t) (z_map u)) 0 := fun H => by
    have hz_cd : ContDiff ℝ ∞ z_map :=
      contDiff_const.add (ch.Q.symm.toContinuousLinearMap.contDiff.comp
        ((insertLastCLM n).contDiff.comp (contDiff_id.prodMk ch.hφ_smooth)))
    have hz0 : z_map 0 = y := by
      have h0 : insertV (Fin.last n) (0 : V n) (ch.φ 0) = 0 := by
        ext l; rcases Fin.eq_self_or_eq_succAbove (Fin.last n) l with rfl | ⟨j, rfl⟩
        · simp [insertV_apply_self, ch.hφ_zero]
        · simp only [insertV_apply_succAbove]; rfl
      simp [z_map, h0]
    cases w with
    | dirichlet => exact (freeWave_contDiff_space h y₀ p t₀ H t).contDiffAt.comp 0 hz_cd.contDiffAt
    | neumann =>
      have hsd_cd : ContDiffAt ℝ ∞ (sd Ω) (z_map 0) := by rw [hz0]; exact hΩ.2.2.2.2 y hy
      have hn_cd : ContDiffAt ℝ ∞ (normal Ω) (z_map 0) := by
        have heq : normal Ω = fun q => -gradient (sd Ω) q := by ext q; simp [normal]
        rw [heq]
        exact ((InnerProductSpace.toDual ℝ (V (n + 1))).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp _
          (hsd_cd.fderiv_right (by simp))).neg
      exact (((freeWave_contDiff_space h y₀ p t₀ H t).contDiffAt.fderiv_right (by simp)).comp 0 hz_cd.contDiffAt).clm_apply
        (hn_cd.comp 0 hz_cd.contDiffAt)
  have hadd_at : ∀ (f₁ f₂ : V n → ℂ), ContDiffAt ℝ r f₁ 0 → ContDiffAt ℝ r f₂ 0 →
      iteratedFDeriv ℝ r (f₁ + f₂) 0 = iteratedFDeriv ℝ r f₁ 0 + iteratedFDeriv ℝ r f₂ 0 := fun f₁ f₂ h1 h2 =>
    iteratedFDeriv_add_apply h1 h2
  have hsum_at : ∀ (s : Finset (Fin (n + 1))) (f : Fin (n + 1) → V n → ℂ),
      (∀ i ∈ s, ContDiffAt ℝ r (f i) 0) →
      iteratedFDeriv ℝ r (∑ i ∈ s, f i) 0 = ∑ i ∈ s, iteratedFDeriv ℝ r (f i) 0 := by
    intro s f hf; classical
    induction s using Finset.induction with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      cases r with
      | zero => ext m; simp
      | succ r =>
        rw [show (0 : V n → ℂ) = fun _ => (0 : ℂ) from rfl, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero r)]; rfl
    | insert a s ha ih =>
      have hcs : ContDiffAt ℝ r (∑ i ∈ s, f i) 0 := by
        have heq : (∑ i ∈ s, f i) = fun u => ∑ i ∈ s, f i u := funext fun u => Finset.sum_apply u s f
        rw [heq]; exact ContDiffAt.sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        hadd_at _ _ (hf a (Finset.mem_insert_self a s)) hcs,
        ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]
  have hcd_r : ∀ H : 𝓢(V (n + 1), ℂ), ContDiffAt ℝ r
      (fun u : V n => wallTraceVal Ω w (freeWave h y₀ p t₀ H t) (z_map u)) 0 := fun H =>
    (htr_cd H).of_le (by simp : (r : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  rw [show (fun u : V n => wallTraceVal Ω w (fun x => Complex.I * (h : ℂ) * lap (freeWave h y₀ p t₀ F t) x)
      (y + ch.Q.symm (insertV (Fin.last n) u (ch.φ u)))) =
      ((-Complex.I * ((‖p‖ ^ 2 / h : ℝ) : ℂ)) • fun u => wallTraceVal Ω w (freeWave h y₀ p t₀ F t) (z_map u)) +
      ((-2 * ((δ⁻¹ : ℝ) : ℂ)) • ∑ i : Fin (n + 1), (p i : ℂ) •
        fun u => wallTraceVal Ω w (freeWave h y₀ p t₀ (coordDeriv i F) t) (z_map u)) +
      (Complex.I • ∑ i : Fin (n + 1),
        fun u => wallTraceVal Ω w (freeWave h y₀ p t₀ (coordDeriv i (coordDeriv i F)) t) (z_map u)) from htr_eq]
  have hcdS1 : ContDiffAt ℝ r (∑ i : Fin (n + 1), (p i : ℂ) •
      fun u => wallTraceVal Ω w (freeWave h y₀ p t₀ (coordDeriv i F) t) (z_map u)) 0 := by
    have heq : (∑ i : Fin (n + 1), (p i : ℂ) •
        fun u => wallTraceVal Ω w (freeWave h y₀ p t₀ (coordDeriv i F) t) (z_map u)) =
        fun u => ∑ i : Fin (n + 1), (p i : ℂ) • wallTraceVal Ω w (freeWave h y₀ p t₀ (coordDeriv i F) t) (z_map u) :=
      funext fun u => by simp [Finset.sum_apply]
    rw [heq]; exact ContDiffAt.sum fun i _ => (hcd_r _).const_smul _
  have hcdS2 : ContDiffAt ℝ r (∑ i : Fin (n + 1),
      fun u => wallTraceVal Ω w (freeWave h y₀ p t₀ (coordDeriv i (coordDeriv i F)) t) (z_map u)) 0 := by
    have heq : (∑ i : Fin (n + 1),
        fun u => wallTraceVal Ω w (freeWave h y₀ p t₀ (coordDeriv i (coordDeriv i F)) t) (z_map u)) =
        fun u => ∑ i : Fin (n + 1), wallTraceVal Ω w (freeWave h y₀ p t₀ (coordDeriv i (coordDeriv i F)) t) (z_map u) :=
      funext fun u => by simp [Finset.sum_apply]
    rw [heq]; exact ContDiffAt.sum fun i _ => hcd_r _
  have hcd0c : ContDiffAt ℝ r ((-Complex.I * ((‖p‖ ^ 2 / h : ℝ) : ℂ)) •
      fun u => wallTraceVal Ω w (freeWave h y₀ p t₀ F t) (z_map u)) 0 :=
    (hcd_r F).const_smul (-Complex.I * ((‖p‖ ^ 2 / h : ℝ) : ℂ))
  have hcd1c : ContDiffAt ℝ r ((-2 * ((δ⁻¹ : ℝ) : ℂ)) • ∑ i : Fin (n + 1), (p i : ℂ) •
      fun u => wallTraceVal Ω w (freeWave h y₀ p t₀ (coordDeriv i F) t) (z_map u)) 0 :=
    hcdS1.const_smul (-2 * ((δ⁻¹ : ℝ) : ℂ))
  have hcd2c : ContDiffAt ℝ r (Complex.I • ∑ i : Fin (n + 1),
      fun u => wallTraceVal Ω w (freeWave h y₀ p t₀ (coordDeriv i (coordDeriv i F)) t) (z_map u)) 0 :=
    hcdS2.const_smul Complex.I
  have hcd01 : ContDiffAt ℝ r
      (((-Complex.I * ((‖p‖ ^ 2 / h : ℝ) : ℂ)) • fun u => wallTraceVal Ω w (freeWave h y₀ p t₀ F t) (z_map u)) +
      ((-2 * ((δ⁻¹ : ℝ) : ℂ)) • ∑ i : Fin (n + 1), (p i : ℂ) •
        fun u => wallTraceVal Ω w (freeWave h y₀ p t₀ (coordDeriv i F) t) (z_map u))) 0 := hcd0c.add hcd1c
  rw [hadd_at _ _ hcd01 hcd2c,
    hadd_at _ _ hcd0c hcd1c,
    iteratedFDeriv_const_smul_apply (hcd_r F),
    iteratedFDeriv_const_smul_apply hcdS1,
    iteratedFDeriv_const_smul_apply hcdS2,
    hsum_at Finset.univ
      (fun i : Fin (n + 1) => (p i : ℂ) • fun u => wallTraceVal Ω w (freeWave h y₀ p t₀ (coordDeriv i F) t) (z_map u))
      (fun i _ => (hcd_r (coordDeriv i F)).const_smul (p i : ℂ)),
    hsum_at Finset.univ _ (fun i _ => hcd_r _)]
  let base : ℝ := C_sep * δ ^ (-((n + 1 : ℕ) : ℝ) / 2 - 8) * (δ / D) ^ m *
    (1 + 2 * |t - t₀|) ^ (m + n + 4) * schwartzL2 (m + n + 6) F
  have hbase_nn : 0 ≤ base := mul_nonneg (by positivity) (schwartzL2_nonneg _ _)
  have hδ_pow : δ ^ (-(2 : ℝ)) * δ ^ (-((n + 1 : ℕ) : ℝ) / 2 - 6) = δ ^ (-((n + 1 : ℕ) : ℝ) / 2 - 8) := by
    rw [← Real.rpow_add hδ]; congr 1; ring
  have hδ_le8 : δ ^ (-((n + 1 : ℕ) : ℝ) / 2 - 6) ≤ δ ^ (-((n + 1 : ℕ) : ℝ) / 2 - 8) :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  have hδ1_le2 : δ⁻¹ ≤ δ ^ (-(2 : ℝ)) := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by norm_num)
  have ht0 : ‖(-Complex.I * ((‖p‖ ^ 2 / h : ℝ) : ℂ)) •
      iteratedFDeriv ℝ r (fun u => wallTraceVal Ω w (freeWave h y₀ p t₀ F t) (z_map u)) 0‖ ≤ 4 * base := by
    rw [norm_smul]
    have hc : ‖-Complex.I * ((‖p‖ ^ 2 / h : ℝ) : ℂ)‖ ≤ 4 * δ ^ (-(2 : ℝ)) := by
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hh.le), div_eq_mul_inv,
        ← hδ2, show (δ ^ 2)⁻¹ = δ ^ (-(2 : ℝ)) by rw [Real.rpow_neg hδ.le, Real.rpow_two]]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [hp, norm_nonneg p]) (Real.rpow_nonneg hδ.le _)
    have hb := hsep hy ch hchB hh hh1 y₀ hp t₀ F w t hD hdist r hr
    have hsm : schwartzL2 (m + n + 4) F ≤ schwartzL2 (m + n + 6) F := schwartzL2_mono (by omega) F
    refine (mul_le_mul hc hb (norm_nonneg _) (by positivity)).trans ?_
    have hstep : 4 * δ ^ (-(2 : ℝ)) * (C_sep * δ ^ (-((n + 1 : ℕ) : ℝ) / 2 - 6) * (δ / D) ^ m *
          (1 + 2 * |t - t₀|) ^ (m + n + 4) * schwartzL2 (m + n + 4) F) =
        4 * (C_sep * δ ^ (-((n + 1 : ℕ) : ℝ) / 2 - 8) * (δ / D) ^ m *
          (1 + 2 * |t - t₀|) ^ (m + n + 4)) * schwartzL2 (m + n + 4) F := by rw [← hδ_pow]; ring
    rw [hstep]
    exact (mul_le_mul_of_nonneg_left hsm (by positivity)).trans_eq (by dsimp only [base]; ring)
  have ht1 : ‖(-2 * ((δ⁻¹ : ℝ) : ℂ)) • ∑ i : Fin (n + 1),
      iteratedFDeriv ℝ r ((p i : ℂ) • fun u => wallTraceVal Ω w (freeWave h y₀ p t₀ (coordDeriv i F) t) (z_map u)) 0‖ ≤
      4 * ((n + 1 : ℕ) : ℝ) * base := by
    rw [norm_smul]
    have hc : ‖-2 * ((δ⁻¹ : ℝ) : ℂ)‖ ≤ 2 * δ ^ (-(2 : ℝ)) := by
      rw [norm_mul, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
      exact mul_le_mul_of_nonneg_left hδ1_le2 (by norm_num)
    have hsum_b : ‖∑ i : Fin (n + 1),
        iteratedFDeriv ℝ r ((p i : ℂ) • fun u => wallTraceVal Ω w (freeWave h y₀ p t₀ (coordDeriv i F) t) (z_map u)) 0‖ ≤
        2 * ((n + 1 : ℕ) : ℝ) * (C_sep * δ ^ (-((n + 1 : ℕ) : ℝ) / 2 - 6) * (δ / D) ^ m *
          (1 + 2 * |t - t₀|) ^ (m + n + 4) * schwartzL2 (m + n + 6) F) := by
      refine (norm_sum_le _ _).trans ?_
      have hti : ∀ i : Fin (n + 1),
          ‖iteratedFDeriv ℝ r ((p i : ℂ) • fun u => wallTraceVal Ω w (freeWave h y₀ p t₀ (coordDeriv i F) t) (z_map u)) 0‖ ≤
          2 * (C_sep * δ ^ (-((n + 1 : ℕ) : ℝ) / 2 - 6) * (δ / D) ^ m *
            (1 + 2 * |t - t₀|) ^ (m + n + 4) * schwartzL2 (m + n + 6) F) := fun i => by
        rw [iteratedFDeriv_const_smul_apply (hcd_r _), norm_smul, Complex.norm_real]
        have hpi : ‖p i‖ ≤ 2 := (PiLp.norm_apply_le p i).trans hp
        have hb := hsep hy ch hchB hh hh1 y₀ hp t₀ (coordDeriv i F) w t hD hdist r hr
        have hsm : schwartzL2 (m + n + 4) (coordDeriv i F) ≤ schwartzL2 (m + n + 6) F :=
          (schwartzL2_coordDeriv_le (m + n + 4) i F).trans (schwartzL2_mono (by omega) F)
        exact mul_le_mul hpi (hb.trans (mul_le_mul_of_nonneg_left hsm (by positivity))) (norm_nonneg _) (by norm_num)
      refine (Finset.sum_le_sum fun i _ => hti i).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring_nf; exact le_rfl
    refine (mul_le_mul hc hsum_b (norm_nonneg _) (by positivity)).trans_eq ?_
    dsimp only [base]; rw [← hδ_pow]; ring
  have ht2 : ‖Complex.I • ∑ i : Fin (n + 1),
      iteratedFDeriv ℝ r (fun u => wallTraceVal Ω w (freeWave h y₀ p t₀ (coordDeriv i (coordDeriv i F)) t) (z_map u)) 0‖ ≤
      ((n + 1 : ℕ) : ℝ) * base := by
    rw [norm_smul, Complex.norm_I, one_mul]
    refine (norm_sum_le _ _).trans ?_
    have hti : ∀ i : Fin (n + 1),
        ‖iteratedFDeriv ℝ r (fun u => wallTraceVal Ω w (freeWave h y₀ p t₀ (coordDeriv i (coordDeriv i F)) t) (z_map u)) 0‖ ≤
        base := fun i => by
      have hb := hsep hy ch hchB hh hh1 y₀ hp t₀ (coordDeriv i (coordDeriv i F)) w t hD hdist r hr
      have hsm : schwartzL2 (m + n + 4) (coordDeriv i (coordDeriv i F)) ≤ schwartzL2 (m + n + 6) F :=
        (schwartzL2_coordDeriv_le _ i _).trans (schwartzL2_coordDeriv_le _ i F)
      refine hb.trans ?_
      have h1 := mul_le_mul hδ_le8 (mul_le_mul_of_nonneg_left hsm (by positivity :
        0 ≤ (δ / D) ^ m * (1 + 2 * |t - t₀|) ^ (m + n + 4))) (mul_nonneg (by positivity) (schwartzL2_nonneg _ _))
        (Real.rpow_nonneg hδ.le _)
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ C_sep)
      calc C_sep * δ ^ (-((n + 1 : ℕ) : ℝ) / 2 - 6) * (δ / D) ^ m * (1 + 2 * |t - t₀|) ^ (m + n + 4) *
              schwartzL2 (m + n + 4) (coordDeriv i (coordDeriv i F))
          = C_sep * (δ ^ (-((n + 1 : ℕ) : ℝ) / 2 - 6) *
              ((δ / D) ^ m * (1 + 2 * |t - t₀|) ^ (m + n + 4) *
                schwartzL2 (m + n + 4) (coordDeriv i (coordDeriv i F)))) := by ring
        _ ≤ C_sep * (δ ^ (-((n + 1 : ℕ) : ℝ) / 2 - 8) *
              ((δ / D) ^ m * (1 + 2 * |t - t₀|) ^ (m + n + 4) * schwartzL2 (m + n + 6) F)) := h2
        _ = base := by dsimp only [base]; ring
    refine (Finset.sum_le_sum fun i _ => hti i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  have hsum := add_le_add (add_le_add ht0 ht1) ht2
  have heq : 4 * base + 4 * ((n + 1 : ℕ) : ℝ) * base + ((n + 1 : ℕ) : ℝ) * base =
      C_sepL * δ ^ (-((n + 1 : ℕ) : ℝ) / 2 - 8) * (δ / D) ^ m *
        (1 + 2 * |t - t₀|) ^ (m + n + 4) * schwartzL2 (m + n + 6) F := by
    dsimp only [base, C_sepL]; ring
  linarith only [hsum, heq]

/-! ## Section 2: Recursive Multi-Hit Flight Construction & Graded Seminorm Bound -/

/-- Data for the `k`-th billiard flight packet expansion (`0 ≤ k ≤ N`). -/
structure FlightData (n K : ℕ) where
  θ : ℂ
  y : V (n + 1)
  tRef : ℝ
  p : V (n + 1)
  F : Fin (K + 1) → 𝓢(V (n + 1), ℂ)

/-- Recursive multi-hit reflection construction along a regular billiard orbit `o`. -/
def flightRec {Ω : Set (V (n + 1))} {z : State (n + 1)} {o : Orbit (n + 1)}
    (hreg : Regular Ω z o) (ch_at : ∀ y ∈ frontier Ω, BoundaryChart Ω y)
    (w : Wall) (K : ℕ) (h ρ : ℝ) : ℕ → FlightData n K
  | 0 =>
    { θ := 1
      y := z.1
      tRef := 0
      p := ρ • o.u 0
      F := fun j => if j.1 = 0 then gaussSchwartz else 0 }
  | k + 1 =>
    let prev := flightRec hreg ch_at w K h ρ k
    let t_next : ℝ := o.t (k + 1) / (2 * ρ)
    let Δt : ℝ := t_next - prev.tRef
    let θ_next : ℂ := prev.θ * Complex.exp (Complex.I * ((‖prev.p‖ ^ 2 * Δt / h : ℝ) : ℂ))
    let F_in : Fin (K + 1) → 𝓢(V (n + 1), ℂ) := fun j => freeEvol Δt (prev.F j)
    let ch := ch_at (o.y (k + 1)) (hreg.hit (k + 1))
    let F_loc : Fin (K + 1) → 𝓢(V (n + 1), ℂ) := fun j => compLIE ch.Q (F_in j)
    let F_out : Fin (K + 1) → 𝓢(V (n + 1), ℂ) :=
      fun j => compLIE ch.Q.symm (reflectProfiles ch.φ (ch.Q prev.p) w K F_loc j)
    { θ := θ_next
      y := o.y (k + 1)
      tRef := t_next
      p := ρ • o.u (k + 1)
      F := F_out }

theorem flightRec_norm_theta {Ω : Set (V (n + 1))} {z : State (n + 1)} {o : Orbit (n + 1)}
    (hreg : Regular Ω z o) (ch_at : ∀ y ∈ frontier Ω, BoundaryChart Ω y)
    (w : Wall) (K : ℕ) (h ρ : ℝ) (k : ℕ) :
    ‖(flightRec hreg ch_at w K h ρ k).θ‖ = 1 := by
  induction k with
  | zero => simp [flightRec]
  | succ k ih =>
    simp only [flightRec, norm_mul, ih, one_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

theorem flightRec_p {Ω : Set (V (n + 1))} {z : State (n + 1)} {o : Orbit (n + 1)}
    (hreg : Regular Ω z o) (ch_at : ∀ y ∈ frontier Ω, BoundaryChart Ω y)
    (w : Wall) (K : ℕ) (h ρ : ℝ) (k : ℕ) :
    (flightRec hreg ch_at w K h ρ k).p = ρ • o.u k := by
  cases k <;> rfl

theorem flightRec_norm_p {Ω : Set (V (n + 1))} {z : State (n + 1)} {o : Orbit (n + 1)}
    (hreg : Regular Ω z o) (ch_at : ∀ y ∈ frontier Ω, BoundaryChart Ω y)
    (w : Wall) (K : ℕ) (h : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℕ) :
    ‖(flightRec hreg ch_at w K h ρ k).p‖ = ρ := by
  rw [flightRec_p, norm_smul, Real.norm_of_nonneg hρ, hreg.speed k, mul_one]

theorem flightRec_center {Ω : Set (V (n + 1))} {z : State (n + 1)} {o : Orbit (n + 1)}
    (hreg : Regular Ω z o) (ch_at : ∀ y ∈ frontier Ω, BoundaryChart Ω y)
    (w : Wall) (K : ℕ) (h : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (k : ℕ) (t : ℝ) :
    (flightRec hreg ch_at w K h ρ k).y +
      (2 * (t - (flightRec hreg ch_at w K h ρ k).tRef)) • (flightRec hreg ch_at w K h ρ k).p =
    o.atFlight k (2 * ρ * t) := by
  cases k with
  | zero =>
    simp only [flightRec, sub_zero, smul_smul]
    have h0 : z.1 = o.y 0 + (0 - o.t 0) • o.u 0 := hreg.2.2.2.1.symm
    rw [h0, Orbit.atFlight, add_assoc, ← add_smul]
    congr 2; ring
  | succ k =>
    simp only [flightRec, smul_smul, Orbit.atFlight]
    congr 2
    field_simp [hρ]
    push_cast
    ring

/-- Chart-coordinate reflection of incoming momentum `p_k` equals outgoing momentum `p_{k+1}`! -/
theorem flightRec_reflect_p {Ω : Set (V (n + 1))} (_hΩ : Domain Ω) {z : State (n + 1)} {o : Orbit (n + 1)}
    (hreg : Regular Ω z o) (ch_at : ∀ y ∈ frontier Ω, BoundaryChart Ω y)
    (w : Wall) (K : ℕ) (h ρ : ℝ) (k : ℕ) :
    let ch := ch_at (o.y (k + 1)) (hreg.hit (k + 1))
    ch.Q.symm (reflectLast n (ch.Q (flightRec hreg ch_at w K h ρ k).p)) =
      (flightRec hreg ch_at w K h ρ (k + 1)).p := by
  intro ch
  rw [flightRec_p, flightRec_p]
  have hQ_n : ch.Q (normal Ω (o.y (k + 1))) = -axis (Fin.last n) := by
    have h1 := ch.hQ_normal
    rw [map_neg] at h1
    exact neg_eq_iff_eq_neg.mp h1
  have hturn : o.u (k + 1) = reflect (normal Ω (o.y (k + 1))) (o.u k) := by
    simpa using hreg.turn ((k : ℤ) + 1)
  apply ch.Q.injective
  push_cast
  rw [ch.Q.apply_symm_apply, hturn, map_smul, map_smul, map_smul]
  congr 1
  unfold reflect
  rw [map_sub, map_smul, hQ_n]
  have hin : inner ℝ (o.u k) (normal Ω (o.y (k + 1))) = -(ch.Q (o.u k)) (Fin.last n) := by
    rw [← ch.Q.inner_map_map, hQ_n, inner_neg_right, axis, EuclideanSpace.inner_single_right]
    simp
  rw [hin]
  ext l
  rcases Fin.eq_self_or_eq_succAbove (Fin.last n) l with rfl | ⟨j, rfl⟩
  · simp [reflectLast, axis, EuclideanSpace.single]; ring
  · simp [reflectLast, axis, EuclideanSpace.single]

/-- Exact flight-shift identity at hit `k + 1`: shifts flight `k`'s `freeWave` to `(o.y (k+1), t_{k+1})`. -/
theorem flightRec_shift_freeWave {Ω : Set (V (n + 1))} {z : State (n + 1)} {o : Orbit (n + 1)}
    (hreg : Regular Ω z o) (ch_at : ∀ y ∈ frontier Ω, BoundaryChart Ω y)
    (w : Wall) (K : ℕ) (h : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (k : ℕ) (j : Fin (K + 1)) (t : ℝ) (x : V (n + 1)) :
    let prev := flightRec hreg ch_at w K h ρ k
    let next := flightRec hreg ch_at w K h ρ (k + 1)
    let Δt := next.tRef - prev.tRef
    prev.θ * freeWave h prev.y prev.p prev.tRef (prev.F j) t x =
      next.θ * freeWave h (o.y (k + 1)) prev.p next.tRef (freeEvol Δt (prev.F j)) t x := by
  intro prev next Δt
  have hy_eq : prev.y + (2 * Δt) • prev.p = o.y (k + 1) := by
    have hc := flightRec_center hreg ch_at w K h hρ k next.tRef
    have ht_eq : 2 * ρ * next.tRef = o.t (k + 1) := by
      dsimp only [next, flightRec]; field_simp [hρ]
    rw [ht_eq, hreg.endpt k] at hc
    exact hc
  have ht_sum : prev.tRef + Δt = next.tRef := by dsimp only [Δt]; ring
  rw [freeWave_shift h prev.y prev.p prev.tRef Δt (prev.F j) t x, hy_eq, ht_sum, ← mul_assoc]
  rfl

/-- Exact flight-shift identity for `i h Δ (freeWave)` at hit `k + 1`. -/
theorem flightRec_shift_lap_freeWave {Ω : Set (V (n + 1))} {z : State (n + 1)} {o : Orbit (n + 1)}
    (hreg : Regular Ω z o) (ch_at : ∀ y ∈ frontier Ω, BoundaryChart Ω y)
    (w : Wall) (K : ℕ) (h : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (k : ℕ) (j : Fin (K + 1)) (t : ℝ) (x : V (n + 1)) :
    let prev := flightRec hreg ch_at w K h ρ k
    let next := flightRec hreg ch_at w K h ρ (k + 1)
    let Δt := next.tRef - prev.tRef
    prev.θ * (Complex.I * (h : ℂ) * lap (freeWave h prev.y prev.p prev.tRef (prev.F j) t) x) =
      next.θ * (Complex.I * (h : ℂ) * lap (freeWave h (o.y (k + 1)) prev.p next.tRef (freeEvol Δt (prev.F j)) t) x) := by
  intro prev next Δt
  have hfn : (fun q => prev.θ * freeWave h prev.y prev.p prev.tRef (prev.F j) t q) =
      fun q => next.θ * freeWave h (o.y (k + 1)) prev.p next.tRef (freeEvol Δt (prev.F j)) t q :=
    funext (flightRec_shift_freeWave hreg ch_at w K h hρ k j t)
  have hlap := congrArg (fun f : Func (n + 1) => Complex.I * (h : ℂ) * lap f x) hfn
  rw [lap_const_mul prev.θ (freeWave_contDiff_space h prev.y prev.p prev.tRef (prev.F j) t) x,
    lap_const_mul next.θ (freeWave_contDiff_space h (o.y (k + 1)) prev.p next.tRef (freeEvol Δt (prev.F j)) t) x] at hlap
  linear_combination hlap

/-- Step duration bound `|t_{k+1} - t_ref k| ≤ diam Ω` for every `k : ℕ` when `ρ ≥ 1/2`. -/
theorem flightRec_dt_le_diam {Ω : Set (V (n + 1))} (hΩ : Domain Ω) {z : State (n + 1)} {o : Orbit (n + 1)}
    (hreg : Regular Ω z o) (ch_at : ∀ y ∈ frontier Ω, BoundaryChart Ω y)
    (w : Wall) (K : ℕ) (h : ℝ) {ρ : ℝ} (hρ : 1 / 2 ≤ ρ) (k : ℕ) :
    |(flightRec hreg ch_at w K h ρ (k + 1)).tRef - (flightRec hreg ch_at w K h ρ k).tRef| ≤ diam Ω := by
  have hρ_pos : 0 < ρ := by linarith
  have hchord_le : ∀ i : ℤ, o.t (i + 1) - o.t i ≤ diam Ω := fun i => by
    have hpos : 0 < o.t (i + 1) - o.t i := sub_pos.mpr (hreg.mono (by omega))
    have hnorm : o.t (i + 1) - o.t i = dist (o.y (i + 1)) (o.y i) := by
      rw [← hreg.endpt i, Orbit.atFlight, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hpos.le, hreg.speed i, mul_one]
    rw [hnorm, ← Metric.diam_closure]
    exact Metric.dist_le_diam_of_mem hΩ.2.2.2.1.isCompact_closure.isBounded
      (frontier_subset_closure (hreg.hit (i + 1))) (frontier_subset_closure (hreg.hit i))
  cases k with
  | zero =>
    simp only [flightRec, sub_zero, Nat.cast_zero, zero_add]
    have ht1_pos : 0 < o.t 1 := hreg.2.2.1
    have ht0_neg : o.t 0 < 0 := hreg.2.1
    rw [abs_of_pos (div_pos ht1_pos (by positivity))]
    have h1 : o.t 1 ≤ diam Ω := by
      have hc0 := hchord_le 0; rw [zero_add] at hc0; linarith
    exact (div_le_self ht1_pos.le (by linarith)).trans h1
  | succ k =>
    simp only [flightRec]
    have hpos : 0 < o.t ((k + 1 : ℕ) + 1) - o.t (k + 1 : ℕ) := sub_pos.mpr (hreg.mono (by omega))
    rw [← sub_div, show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; rfl,
      abs_of_pos (div_pos hpos (by positivity))]
    have h1 : o.t ((k + 1 : ℕ) + 1) - o.t (k + 1 : ℕ) ≤ diam Ω := by
      simpa [Int.natCast_succ] using hchord_le (k + 1 : ℕ)
    exact (div_le_self hpos.le (by linarith)).trans h1

/-- **Global Multi-Hit Exponential Seminorm Bound (`eq:seminorm`)**:
for any `m_tot` and `N` with `Charge.amount Ω o N ≤ L`, EVERY flight `0 ≤ k ≤ N` (and its shifted
incoming profile `F_in` at hit `k + 1` for `k < N`) satisfies
`gradedNorm K m_tot (stepLoss w K) F ≤ exp (γ_sem * L) * gradedNorm K m_tot (stepLoss w K) F_0`! -/
theorem exists_flightRec_gradedNorm_exp_bound {Ω : Set (V (n + 1))} (hΩ : Domain Ω)
    (B : ℕ → ℝ) (hB_nn : ∀ m, 0 ≤ B m) (w : Wall) (K m_tot : ℕ) :
    ∃ (C_step : ℝ) (γ_sem : ℝ), 1 ≤ C_step ∧ 0 ≤ γ_sem ∧
      ∀ (ch_at : ∀ y ∈ frontier Ω, BoundaryChart Ω y),
        (∀ y hy m u, ‖iteratedFDeriv ℝ m (ch_at y hy).φ u‖ ≤ B m) →
      ∀ {z : State (n + 1)} {o : Orbit (n + 1)} (hreg : Regular Ω z o)
        {h ρ : ℝ}, 0 < h → 1 / 2 ≤ ρ → ρ ≤ 3 / 2 →
        ∀ {N : ℕ} {L : ℝ}, Charge.amount Ω o N ≤ L →
        let G0 : ℝ := schwartzL2 (m_tot + K * stepLoss (n := n) w K) (gaussSchwartz (d := n + 1))
        (∀ k ≤ N,
          gradedNorm K m_tot (stepLoss (n := n) w K) (flightRec hreg ch_at w K h ρ k).F ≤
            Real.exp (γ_sem * L) * G0) ∧
        (∀ k < N,
          let prev := flightRec hreg ch_at w K h ρ k
          let next := flightRec hreg ch_at w K h ρ (k + 1)
          let ch := ch_at (o.y (k + 1)) (hreg.hit (k + 1))
          gradedNorm K m_tot (stepLoss (n := n) w K)
            (fun j => compLIE ch.Q (freeEvol (next.tRef - prev.tRef) (prev.F j))) ≤
            C_step * Real.exp (γ_sem * L) * G0) := by
  obtain ⟨C_hit, P_hit, hChit, hhit⟩ := exists_gradedNorm_reflectProfiles_bound (n := n) B hB_nn w K m_tot
  let M_ord : ℕ := m_tot + K * stepLoss (n := n) w K
  let C_Q : ℝ := (1 + ((n + 1 : ℕ) : ℝ)) ^ M_ord
  let C_ev : ℝ := (1 + 2 * diam Ω) ^ M_ord
  let C_step : ℝ := C_hit * C_Q ^ 2 * C_ev
  let γ_sem : ℝ := max (Real.log C_step) (P_hit : ℝ)
  have hCQ : 1 ≤ C_Q := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (n + 1)])
  have hCev : 1 ≤ C_ev := one_le_pow₀ (by linarith [Metric.diam_nonneg (s := Ω)])
  have hCstep : 1 ≤ C_step := by
    have h1 : 1 ≤ C_Q ^ 2 := one_le_pow₀ hCQ
    have h2 : 1 ≤ C_hit * C_Q ^ 2 := by nlinarith only [hChit, h1]
    nlinarith only [h2, hCev]
  have hγ_nn : 0 ≤ γ_sem := (Nat.cast_nonneg P_hit).trans (le_max_right _ _)
  refine ⟨C_step, γ_sem, hCstep, hγ_nn, fun ch_at hchB {z o} hreg {h ρ} _hh hρ1 hρ2 {N L} hamt => ?_⟩
  intro G0
  have hρ_pos : 0 < ρ := by linarith
  -- Base gradedNorm at k = 0 equals G0
  have hbase : gradedNorm K m_tot (stepLoss (n := n) w K) (flightRec hreg ch_at w K h ρ 0).F = G0 := by
    unfold gradedNorm
    rw [Finset.sum_eq_single (0 : Fin (K + 1))]
    · simp [flightRec, G0]
    · intro j _ hj
      have hjne : j.1 ≠ 0 := fun h0 => hj (Fin.ext h0)
      have hF0 : (flightRec hreg ch_at w K h ρ 0).F j = 0 := by simp [flightRec, hj]
      rw [hF0]
      simpa using schwartzL2_smul (m_tot + (K - j.1) * stepLoss (n := n) w K) (0 : ℂ) (0 : 𝓢(V (n + 1), ℂ))
    · intro h; exact (h (Finset.mem_univ _)).elim
  -- Single-step growth for F_loc and F_{k+1}
  have hfe_step : ∀ k : ℕ,
      let prev := flightRec hreg ch_at w K h ρ k
      let next := flightRec hreg ch_at w K h ρ (k + 1)
      let ch := ch_at (o.y (k + 1)) (hreg.hit (k + 1))
      gradedNorm K m_tot (stepLoss (n := n) w K)
        (fun j => compLIE ch.Q (freeEvol (next.tRef - prev.tRef) (prev.F j))) ≤
        (C_Q * C_ev) * gradedNorm K m_tot (stepLoss (n := n) w K) prev.F := fun k => by
    intro prev next ch
    have h1 := gradedNorm_compLIE_le ch.Q K m_tot (stepLoss (n := n) w K)
      (fun j => freeEvol (next.tRef - prev.tRef) (prev.F j))
    refine h1.trans ?_
    have h2 : gradedNorm K m_tot (stepLoss (n := n) w K) (fun j => freeEvol (next.tRef - prev.tRef) (prev.F j)) ≤
        C_ev * gradedNorm K m_tot (stepLoss (n := n) w K) prev.F := by
      unfold gradedNorm; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      refine (schwartzL2_freeEvol _ _ _).trans ?_
      have hdt := flightRec_dt_le_diam hΩ hreg ch_at w K h hρ1 k
      have hpow : (1 + 2 * |next.tRef - prev.tRef|) ^ (m_tot + (K - j.1) * stepLoss (n := n) w K) ≤ C_ev := by
        calc (1 + 2 * |next.tRef - prev.tRef|) ^ (m_tot + (K - j.1) * stepLoss (n := n) w K)
            ≤ (1 + 2 * diam Ω) ^ (m_tot + (K - j.1) * stepLoss (n := n) w K) :=
                pow_le_pow_left₀ (by positivity) (by linarith) _
          _ ≤ (1 + 2 * diam Ω) ^ M_ord :=
                pow_le_pow_right₀ (by linarith [Metric.diam_nonneg (s := Ω)])
                  (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le K j.1)) m_tot)
      exact mul_le_mul_of_nonneg_right hpow (schwartzL2_nonneg _ _)
    have hCQ_eq : (1 + (n + 1 : ℝ)) ^ (m_tot + K * stepLoss (n := n) w K) = C_Q := by
      dsimp only [C_Q, M_ord]; push_cast; rfl
    rw [hCQ_eq, mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hstep : ∀ k : ℕ,
      gradedNorm K m_tot (stepLoss (n := n) w K) (flightRec hreg ch_at w K h ρ (k + 1)).F ≤
        (C_step * (1 / Charge.alpha Ω o (k + 1)) ^ P_hit) *
          gradedNorm K m_tot (stepLoss (n := n) w K) (flightRec hreg ch_at w K h ρ k).F := fun k => by
    let prev := flightRec hreg ch_at w K h ρ k
    let next := flightRec hreg ch_at w K h ρ (k + 1)
    let ch := ch_at (o.y (k + 1)) (hreg.hit (k + 1))
    let F_loc : Fin (K + 1) → 𝓢(V (n + 1), ℂ) :=
      fun j => compLIE ch.Q (freeEvol (next.tRef - prev.tRef) (prev.F j))
    have h1 := gradedNorm_compLIE_le ch.Q.symm K m_tot (stepLoss (n := n) w K)
      (reflectProfiles ch.φ (ch.Q prev.p) w K F_loc)
    have hCQ_eq : (1 + (n + 1 : ℝ)) ^ (m_tot + K * stepLoss (n := n) w K) = C_Q := by
      dsimp only [C_Q, M_ord]; push_cast; rfl
    rw [hCQ_eq] at h1
    have hα_range := Charge.alpha_range hΩ hreg (k + 1)
    have hp_le : ‖ch.Q prev.p‖ ≤ 2 := by
      rw [ch.Q.norm_map, flightRec_norm_p hreg ch_at w K h hρ_pos.le k]; linarith
    have hp_last : Charge.alpha Ω o (k + 1) / 2 ≤ |(ch.Q prev.p) (Fin.last n)| := by
      have hQ_n : ch.Q (normal Ω (o.y (k + 1))) = -axis (Fin.last n) := by
        have h1 := ch.hQ_normal; rw [map_neg] at h1; exact neg_eq_iff_eq_neg.mp h1
      have hval : (ch.Q prev.p) (Fin.last n) = -(ρ * Charge.alpha Ω o (k + 1)) := by
        have h1 : inner ℝ (ch.Q prev.p) (axis (Fin.last n)) = (ch.Q prev.p) (Fin.last n) := by
          rw [axis, EuclideanSpace.inner_single_right]; simp
        rw [← h1, ← neg_neg (axis (Fin.last n)), ← hQ_n, inner_neg_right, ch.Q.inner_map_map,
          flightRec_p, real_inner_smul_left]
        unfold Charge.alpha
        have hsub : ((k : ℤ) + 1) - 1 = (k : ℤ) := by ring
        rw [hsub]
      rw [hval, abs_neg, abs_of_pos (mul_pos hρ_pos hα_range.1)]
      nlinarith only [hρ1, hα_range.1]
    have h2 := hhit ch.hφ_smooth (hchB _ _) hp_le hα_range.1 hα_range.2 hp_last F_loc
    have h3 := hfe_step k
    have hstep1 : gradedNorm K m_tot (stepLoss (n := n) w K) (flightRec hreg ch_at w K h ρ (k + 1)).F ≤
        (C_Q * (C_hit * (1 / Charge.alpha Ω o (k + 1)) ^ P_hit)) *
          gradedNorm K m_tot (stepLoss (n := n) w K) F_loc := by
      refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring))
    refine hstep1.trans ((mul_le_mul_of_nonneg_left h3
      (by have hαp : 0 < Charge.alpha Ω o (k + 1) := hα_range.1; positivity)).trans_eq ?_)
    dsimp only [C_step]; ring
  -- Induction: gradedNorm F_k ≤ (∏_{i < k} (C_step * (1/α_{i+1})^P_hit)) * G0
  have hind : ∀ k : ℕ,
      gradedNorm K m_tot (stepLoss (n := n) w K) (flightRec hreg ch_at w K h ρ k).F ≤
        (∏ i ∈ Finset.range k, (C_step * (1 / Charge.alpha Ω o (i + 1)) ^ P_hit)) * G0 := by
    intro k
    induction k with
    | zero => simp [hbase]
    | succ k ih =>
      have hα_pos : 0 < Charge.alpha Ω o (k + 1) := (Charge.alpha_range hΩ hreg (k + 1)).1
      have hfac_nn : 0 ≤ C_step * (1 / Charge.alpha Ω o (k + 1)) ^ P_hit := by positivity
      refine (hstep k).trans ((mul_le_mul_of_nonneg_left ih hfac_nn).trans_eq ?_)
      rw [Finset.prod_range_succ]; ring
  have hprod_le : ∀ k ≤ N,
      ∏ i ∈ Finset.range k, (C_step * (1 / Charge.alpha Ω o (i + 1)) ^ P_hit) ≤ Real.exp (γ_sem * L) := fun k hk => by
    have hamt_k : ∑ i ∈ Finset.range k, Charge.weight (Charge.alpha Ω o (i + 1)) ≤ L := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) fun i _ _ => ?_).trans hamt
      unfold Charge.weight
      have hr := Charge.alpha_range hΩ hreg (i + 1)
      linarith [Real.log_nonneg ((one_le_div hr.1).mpr hr.2)]
    exact prod_hit_factor_le_exp hCstep (fun i => Charge.alpha Ω o (i + 1))
      (fun i _ => Charge.alpha_range hΩ hreg (i + 1)) hamt_k
  have hG0_nn : 0 ≤ G0 := schwartzL2_nonneg _ _
  refine ⟨fun k hk => (hind k).trans (mul_le_mul_of_nonneg_right (hprod_le k hk) hG0_nn), fun k hk => ?_⟩
  have h1 := hfe_step k
  have h2 := (hind k).trans (mul_le_mul_of_nonneg_right (hprod_le k hk.le) hG0_nn)
  have hCevQ_le : C_Q * C_ev ≤ C_step := by
    dsimp only [C_step]
    have h1 : C_Q ≤ C_Q ^ 2 := by rw [sq]; exact le_mul_of_one_le_right (by linarith only [hCQ]) hCQ
    have h2 : C_Q ^ 2 ≤ C_hit * C_Q ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hChit
    exact mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCevQ_le (Real.exp_pos _).le) hG0_nn

/-! ## Section 3: Hit Horizon, Smooth Flight Partition `chiFlight`, and Ray Separation -/

/-- Decreasing smooth step: `1` for `s ≤ a`, `0` for `b ≤ s`. -/
def stepDown (a b s : ℝ) : ℝ := 1 - stepUp a b s

theorem stepDown_contDiff (a b : ℝ) : ContDiff ℝ ∞ (stepDown a b) :=
  contDiff_const.sub (stepUp_contDiff a b)

theorem stepDown_nonneg (a b s : ℝ) : 0 ≤ stepDown a b s := by
  unfold stepDown; linarith [stepUp_le_one a b s]

theorem stepDown_le_one (a b s : ℝ) : stepDown a b s ≤ 1 := by
  unfold stepDown; linarith [stepUp_nonneg a b s]

theorem stepDown_eq_one {a b s : ℝ} (hab : a < b) (hs : s ≤ a) : stepDown a b s = 1 := by
  unfold stepDown; rw [stepUp_eq_zero hab hs, sub_zero]

theorem stepDown_eq_zero {a b s : ℝ} (hab : a < b) (hs : b ≤ s) : stepDown a b s = 0 := by
  unfold stepDown; rw [stepUp_eq_one hab hs, sub_self]

theorem stepDown_deriv_eq (a b s : ℝ) : deriv (stepDown a b) s = -deriv (stepUp a b) s := by
  have hu : HasDerivAt (stepUp a b) (deriv (stepUp a b) s) s :=
    ((stepUp_contDiff a b).differentiable (by simp) s).hasDerivAt
  have h1 : HasDerivAt (fun x => 1 - stepUp a b x) (0 - deriv (stepUp a b) s) s :=
    (hasDerivAt_const s (1 : ℝ)).sub hu
  rw [zero_sub] at h1
  exact h1.deriv

/-- Smooth time-cutoff `chiFlight o N b_* ρ k t` for flight `0 ≤ k ≤ N`:
- `k = 0, N = 0`: constantly `1`;
- `k = 0 < N`: `stepDown (o.t 1 + b_*) (o.t 1 + 2 b_*) (2 ρ t)`;
- `0 < k < N`: `stepUp (o.t k - 2 b_*) (o.t k - b_*) (2 ρ t) * stepDown (o.t (k+1) + b_*) (o.t (k+1) + 2 b_*) (2 ρ t)`;
- `0 < k = N`: `stepUp (o.t N - 2 b_*) (o.t N - b_*) (2 ρ t)`. -/
def chiFlight (o : Orbit d) (N : ℕ) (b_star ρ : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  let s := 2 * ρ * t
  (if k = 0 then 1 else stepUp (o.t k - 2 * b_star) (o.t k - b_star) s) *
  (if k = N then 1 else stepDown (o.t (k + 1) + b_star) (o.t (k + 1) + 2 * b_star) s)

theorem chiFlight_contDiff (o : Orbit d) (N : ℕ) (b_star ρ : ℝ) (k : ℕ) :
    ContDiff ℝ ∞ (chiFlight o N b_star ρ k) := by
  unfold chiFlight
  have hlin : ContDiff ℝ ∞ (fun t : ℝ => 2 * ρ * t) := contDiff_const.mul contDiff_id
  have h1 : ContDiff ℝ ∞ (fun t : ℝ => if k = 0 then 1 else stepUp (o.t k - 2 * b_star) (o.t k - b_star) (2 * ρ * t)) := by
    split_ifs; exact contDiff_const; exact (stepUp_contDiff _ _).comp hlin
  have h2 : ContDiff ℝ ∞ (fun t : ℝ => if k = N then 1 else stepDown (o.t (k + 1) + b_star) (o.t (k + 1) + 2 * b_star) (2 * ρ * t)) := by
    split_ifs; exact contDiff_const; exact (stepDown_contDiff _ _).comp hlin
  exact h1.mul h2

theorem chiFlight_nonneg (o : Orbit d) (N : ℕ) (b_star ρ : ℝ) (k : ℕ) (t : ℝ) :
    0 ≤ chiFlight o N b_star ρ k t := by
  unfold chiFlight
  refine mul_nonneg ?_ ?_ <;> split_ifs
  · exact zero_le_one
  · exact stepUp_nonneg _ _ _
  · exact zero_le_one
  · exact stepDown_nonneg _ _ _

theorem chiFlight_le_one (o : Orbit d) (N : ℕ) (b_star ρ : ℝ) (k : ℕ) (t : ℝ) :
    chiFlight o N b_star ρ k t ≤ 1 := by
  unfold chiFlight
  have h1 : (if k = 0 then (1 : ℝ) else stepUp (o.t k - 2 * b_star) (o.t k - b_star) (2 * ρ * t)) ≤ 1 := by
    split_ifs; exact le_rfl; exact stepUp_le_one _ _ _
  have h2 : (if k = N then (1 : ℝ) else stepDown (o.t (k + 1) + b_star) (o.t (k + 1) + 2 * b_star) (2 * ρ * t)) ≤ 1 := by
    split_ifs; exact le_rfl; exact stepDown_le_one _ _ _
  have h1_nn : 0 ≤ (if k = 0 then (1 : ℝ) else stepUp (o.t k - 2 * b_star) (o.t k - b_star) (2 * ρ * t)) := by
    split_ifs; exact zero_le_one; exact stepUp_nonneg _ _ _
  have h2_nn : 0 ≤ (if k = N then (1 : ℝ) else stepDown (o.t (k + 1) + b_star) (o.t (k + 1) + 2 * b_star) (2 * ρ * t)) := by
    split_ifs; exact zero_le_one; exact stepDown_nonneg _ _ _
  exact (mul_le_mul h1 h2 h2_nn zero_le_one).trans_eq (mul_one 1)

/-- Uniform bound on `|deriv (chiFlight ...) t|` and `|deriv (deriv (chiFlight ...)) t|`. -/
theorem chiFlight_deriv_bounds (o : Orbit d) (N : ℕ) {b_star ρ C_st : ℝ}
    (hb : 0 < b_star) (hρ1 : 0 ≤ ρ) (hρ2 : ρ ≤ 3 / 2)
    (hCst : ∀ s, |deriv unitStep s| ≤ C_st ∧ |deriv (deriv unitStep) s| ≤ C_st)
    (k : ℕ) (t : ℝ) :
    |deriv (chiFlight o N b_star ρ k) t| ≤ 6 * C_st / b_star := by
  have hCst_nn : 0 ≤ C_st := (abs_nonneg _).trans (hCst 0).1
  let f1 : ℝ → ℝ := fun r => if k = 0 then 1 else stepUp (o.t k - 2 * b_star) (o.t k - b_star) (2 * ρ * r)
  let f2 : ℝ → ℝ := fun r => if k = N then 1 else stepDown (o.t (k + 1) + b_star) (o.t (k + 1) + 2 * b_star) (2 * ρ * r)
  have hf1_cd : ContDiff ℝ ∞ f1 := by
    dsimp only [f1]; split_ifs; exact contDiff_const; exact (stepUp_contDiff _ _).comp (contDiff_const.mul contDiff_id)
  have hf2_cd : ContDiff ℝ ∞ f2 := by
    dsimp only [f2]; split_ifs; exact contDiff_const; exact (stepDown_contDiff _ _).comp (contDiff_const.mul contDiff_id)
  have hd_mul : deriv (chiFlight o N b_star ρ k) t = deriv f1 t * f2 t + f1 t * deriv f2 t := by
    have hd := (hf1_cd.differentiable (by simp) t).hasDerivAt.mul (hf2_cd.differentiable (by simp) t).hasDerivAt
    exact hd.deriv
  have hf1_b : |f1 t| ≤ 1 := by
    dsimp only [f1]; split_ifs; simp
    rw [abs_of_nonneg (stepUp_nonneg _ _ _)]; exact stepUp_le_one _ _ _
  have hf2_b : |f2 t| ≤ 1 := by
    dsimp only [f2]; split_ifs; simp
    rw [abs_of_nonneg (stepDown_nonneg _ _ _)]; exact stepDown_le_one _ _ _
  have hlin_d : HasDerivAt (fun r : ℝ => 2 * ρ * r) (2 * ρ) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * ρ)
  have hdf1_b : |deriv f1 t| ≤ 3 * C_st / b_star := by
    dsimp only [f1]; split_ifs
    · rw [deriv_const, abs_zero]; positivity
    · have h1 : deriv (fun r => stepUp (o.t k - 2 * b_star) (o.t k - b_star) (2 * ρ * r)) t =
          deriv (stepUp (o.t k - 2 * b_star) (o.t k - b_star)) (2 * ρ * t) * (2 * ρ) :=
        (((stepUp_contDiff (o.t k - 2 * b_star) (o.t k - b_star)).differentiable
          (by simp) (2 * ρ * t)).hasDerivAt.comp t hlin_d).deriv
      rw [h1, stepUp_deriv_eq, show (o.t k - b_star) - (o.t k - 2 * b_star) = b_star by ring,
        abs_mul, abs_div, abs_of_pos hb, abs_of_nonneg (by linarith : 0 ≤ 2 * ρ)]
      have hst := (hCst ((2 * ρ * t - (o.t k - 2 * b_star)) / b_star)).1
      calc |deriv unitStep _| / b_star * (2 * ρ) ≤ (C_st / b_star) * 3 :=
            mul_le_mul (div_le_div_of_nonneg_right hst hb.le) (by linarith) (by linarith) (by positivity)
        _ = 3 * C_st / b_star := by ring
  have hdf2_b : |deriv f2 t| ≤ 3 * C_st / b_star := by
    dsimp only [f2]; split_ifs
    · rw [deriv_const, abs_zero]; positivity
    · have h1 : deriv (fun r => stepDown (o.t (k + 1) + b_star) (o.t (k + 1) + 2 * b_star) (2 * ρ * r)) t =
          deriv (stepDown (o.t (k + 1) + b_star) (o.t (k + 1) + 2 * b_star)) (2 * ρ * t) * (2 * ρ) :=
        (((stepDown_contDiff (o.t (k + 1) + b_star) (o.t (k + 1) + 2 * b_star)).differentiable
          (by simp) (2 * ρ * t)).hasDerivAt.comp t hlin_d).deriv
      rw [h1, stepDown_deriv_eq, stepUp_deriv_eq, show (o.t (k + 1) + 2 * b_star) - (o.t (k + 1) + b_star) = b_star by ring,
        abs_mul, abs_neg, abs_div, abs_of_pos hb, abs_of_nonneg (by linarith : 0 ≤ 2 * ρ)]
      have hst := (hCst ((2 * ρ * t - (o.t (k + 1) + b_star)) / b_star)).1
      calc |deriv unitStep _| / b_star * (2 * ρ) ≤ (C_st / b_star) * 3 :=
            mul_le_mul (div_le_div_of_nonneg_right hst hb.le) (by linarith) (by linarith) (by positivity)
        _ = 3 * C_st / b_star := by ring
  rw [hd_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have hA := mul_le_mul hdf1_b hf2_b (abs_nonneg _) (by positivity)
  have hB := mul_le_mul hf1_b hdf2_b (abs_nonneg _) zero_le_one
  have hsum : 3 * C_st / b_star * 1 + 1 * (3 * C_st / b_star) = 6 * C_st / b_star := by ring
  linarith only [hA, hB, hsum]

/-- Hit count horizon `N ≤ L` with `o.t N ≤ 4 * Tz < o.t (N + 1)` and `Charge.amount Ω o N ≤ L`. -/
theorem exists_hit_count_horizon {Ω : Set (V d)} (hΩ : Domain Ω) {D u ε : ℝ} {L : ℕ} {z : State d}
    (hu : 0 < u) (hz : z ∈ Budget.good Ω D u L ε) :
    ∃ (o : Orbit d) (N : ℕ),
      Regular Ω z o ∧ u ≤ Budget.duration Ω L ε z ∧ 8 * Budget.duration Ω L ε z < L ∧
      N ≤ L ∧ o.t N ≤ 4 * Budget.duration Ω L ε z ∧ 4 * Budget.duration Ω L ε z < o.t (N + 1) ∧
      Charge.amount Ω o N ≤ L ∧ (L : ℝ)⁻¹ < sd Ω z.1 ∧
      (∀ t ≤ 8 * Budget.duration Ω L ε z, ¬ Near Ω L ε z t) ∧
      (∀ t ∈ Icc (-D) (2 * (L : ℝ) + D), Impact.flow Ω t z ∉ Collar.thin Ω ((L : ℝ)⁻¹ ^ 2) (L : ℝ)⁻¹) := by
  obtain ⟨o, hreg, hTz_ge, hTz_ltL, hnoNear, hbound, hsd_z, hnoThin⟩ := Budget.safe hΩ hu hz
  let Tz := Budget.duration Ω L ε z
  have hTz_pos : 0 < Tz := hu.trans_le hTz_ge
  let S_hits : Finset ℕ := (Finset.range (L + 1)).filter fun k => o.t k ≤ 4 * Tz
  have h0_mem : 0 ∈ S_hits := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.succ_pos L, by rw [Nat.cast_zero]; linarith [hreg.2.1, hTz_pos]⟩
  let N : ℕ := S_hits.max' ⟨0, h0_mem⟩
  have hN_mem : N ∈ S_hits := Finset.max'_mem S_hits ⟨0, h0_mem⟩
  have hN_le : N ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hN_mem).1)
  have hN_t : o.t N ≤ 4 * Tz := (Finset.mem_filter.mp hN_mem).2
  have hN1_gt : 4 * Tz < o.t (N + 1) := by
    by_contra hle; push Not at hle
    have h8 : o.t (N + 1) ≤ 8 * Tz := by linarith
    have hN1_leL : N + 1 ≤ L := (hbound (N + 1) h8).1
    have hmem : N + 1 ∈ S_hits := by
      rw [Finset.mem_filter, Finset.mem_range]; exact ⟨Nat.lt_succ_of_le hN1_leL, hle⟩
    have := Finset.le_max' S_hits (N + 1) hmem
    omega
  have hamt : Charge.amount Ω o N ≤ L := (hbound N (by linarith)).2
  exact ⟨o, N, hreg, hTz_ge, hTz_ltL, hN_le, hN_t, hN1_gt, hamt, hsd_z, hnoNear, hnoThin⟩

/-- For every hit `1 ≤ k ≤ N` before `4 * Tz < L`, `L⁻¹ < Charge.alpha Ω o k`. -/
theorem hit_alpha_gt_inv_L {Ω : Set (V d)} (hΩ : Domain Ω) {D : ℝ} (hD : 0 ≤ D)
    {L : ℕ} {z : State d} {o : Orbit d} (hreg : Regular Ω z o)
    (hnoThin : ∀ t ∈ Icc (-D) (2 * (L : ℝ) + D), Impact.flow Ω t z ∉ Collar.thin Ω ((L : ℝ)⁻¹ ^ 2) (L : ℝ)⁻¹)
    {k : ℕ} (hk1 : 1 ≤ k) (hkt : o.t k ≤ L) :
    (L : ℝ)⁻¹ < Charge.alpha Ω o k := by
  have hk_pos : 0 < o.t k := by
    have := hreg.mono.monotone (show (1 : ℤ) ≤ (k : ℤ) by omega)
    linarith [hreg.2.2.1]
  have hmem : o.t k ∈ Icc (-D) (2 * (L : ℝ) + D) := ⟨by linarith, by linarith [Nat.cast_nonneg (α := ℝ) L]⟩
  have hnt := hnoThin (o.t k) hmem
  have hv := Charge.hit_values hΩ.2.2.1 hreg k
  by_contra hle; push Not at hle
  apply hnt
  exact ⟨by rw [hv.1]; positivity, by rw [hv.2]; exact hle⟩

/-- Distance from initial point `z.1` to `o.y 0` and `o.y 1` gives `-o.t 0 > L⁻¹` and `o.t 1 > L⁻¹`. -/
theorem orbit_t0_t1_bounds {Ω : Set (V d)} (hΩ : Domain Ω) {L : ℕ} {z : State d} {o : Orbit d}
    (hreg : Regular Ω z o) (hsd : (L : ℝ)⁻¹ < sd Ω z.1) :
    (L : ℝ)⁻¹ < -o.t 0 ∧ (L : ℝ)⁻¹ < o.t 1 := by
  have hdist_fr : ∀ y ∈ frontier Ω, (L : ℝ)⁻¹ < ‖y - z.1‖ := fun y hy => by
    have hsd_eq : sd Ω z.1 = infDist z.1 Ωᶜ := by
      unfold sd; rw [infDist_zero_of_mem_closure (subset_closure hreg.1), sub_zero]
    have hy_c : y ∈ Ωᶜ := fun hmem => hy.2 (hΩ.2.2.1.interior_eq.symm ▸ hmem)
    have hle : sd Ω z.1 ≤ ‖y - z.1‖ := by
      rw [hsd_eq, ← dist_eq_norm, dist_comm]; exact Metric.infDist_le_dist_of_mem hy_c
    linarith
  have h0 : ‖o.y 0 - z.1‖ = -o.t 0 := by
    have hstart : z.1 = o.y 0 + (0 - o.t 0) • o.u 0 := hreg.2.2.2.1.symm
    rw [hstart, show o.y 0 - (o.y 0 + (0 - o.t 0) • o.u 0) = o.t 0 • o.u 0 by module,
      norm_smul, hreg.speed 0, mul_one, Real.norm_eq_abs, abs_of_neg hreg.2.1]
  have h1 : ‖o.y 1 - z.1‖ = o.t 1 := by
    have hend : o.y 1 = o.y 0 + (o.t 1 - o.t 0) • o.u 0 := (hreg.endpt 0).symm
    have hstart : z.1 = o.y 0 + (0 - o.t 0) • o.u 0 := hreg.2.2.2.1.symm
    rw [hend, hstart, show (o.y 0 + (o.t 1 - o.t 0) • o.u 0) - (o.y 0 + (0 - o.t 0) • o.u 0) = o.t 1 • o.u 0 by module,
      norm_smul, hreg.speed 0, mul_one, Real.norm_of_nonneg hreg.2.2.1.le]
  exact ⟨h0 ▸ hdist_fr (o.y 0) (hreg.hit 0), h1 ▸ hdist_fr (o.y 1) (hreg.hit 1)⟩

/-- `stepUp` derivative vanishes on `(-∞, a] ∪ [b, ∞)` (including endpoints!). -/
theorem deriv_stepUp_eq_zero_of_le_or_ge {a b s : ℝ} (hab : a < b) (hnot : s ≤ a ∨ b ≤ s) :
    deriv (stepUp a b) s = 0 := by
  have hd : HasDerivAt (stepUp a b) (deriv (stepUp a b) s) s :=
    ((stepUp_contDiff a b).differentiable (by simp) s).hasDerivAt
  rcases hnot with hle | hge
  · have h0 : HasDerivWithinAt (stepUp a b) 0 (Iic s) s :=
      (hasDerivWithinAt_const s (Iic s) (0 : ℝ)).congr
        (fun x hx => stepUp_eq_zero hab (hx.trans hle)) (stepUp_eq_zero hab hle)
    have heqL := (uniqueDiffWithinAt_Iic s).eq (hd.hasDerivWithinAt (s := Iic s)) h0
    simpa using congrArg (fun L => L (1 : ℝ)) heqL
  · have h1 : HasDerivWithinAt (stepUp a b) 0 (Ici s) s :=
      (hasDerivWithinAt_const s (Ici s) (1 : ℝ)).congr
        (fun x hx => stepUp_eq_one hab (hge.trans hx)) (stepUp_eq_one hab hge)
    have heqR := (uniqueDiffWithinAt_Ici s).eq (hd.hasDerivWithinAt (s := Ici s)) h1
    simpa using congrArg (fun L => L (1 : ℝ)) heqR

theorem deriv_stepDown_eq_zero_of_le_or_ge {a b s : ℝ} (hab : a < b) (hnot : s ≤ a ∨ b ≤ s) :
    deriv (stepDown a b) s = 0 := by
  rw [stepDown_deriv_eq, deriv_stepUp_eq_zero_of_le_or_ge hab hnot, neg_zero]

/-- On the core window `|2 ρ t - o.t k₀| ≤ b_*` (`1 ≤ k₀ ≤ N`), flights `k₀ - 1` and `k₀` have
`chiFlight = 1`, all other flights have `chiFlight = 0`, and ALL `deriv (chiFlight k) t = 0`! -/
theorem chiFlight_core_window {o : Orbit d} {N : ℕ} {b_star ρ : ℝ}
    (hb : 0 < b_star) (_hρ : 0 < ρ)
    (hgap : ∀ k : ℕ, 1 ≤ k → k ≤ N → o.t k + 5 * b_star < o.t (k + 1))
    {k₀ : ℕ} (hk0_1 : 1 ≤ k₀) (hk0_N : k₀ ≤ N) {t : ℝ}
    (hwin : |2 * ρ * t - o.t k₀| ≤ b_star) :
    chiFlight o N b_star ρ (k₀ - 1) t = 1 ∧
    chiFlight o N b_star ρ k₀ t = 1 ∧
    (∀ k ≤ N, k ≠ k₀ - 1 → k ≠ k₀ → chiFlight o N b_star ρ k t = 0) ∧
    (∀ k ≤ N, deriv (chiFlight o N b_star ρ k) t = 0) := by
  let s : ℝ := 2 * ρ * t
  have hs_lo : o.t k₀ - b_star ≤ s := by linarith [(abs_le.mp hwin).1]
  have hs_hi : s ≤ o.t k₀ + b_star := by linarith [(abs_le.mp hwin).2]
  have hmono_gap : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ N + 1 → o.t i + 5 * b_star < o.t j := by
    intro i j hi hij hjN
    induction j with
    | zero => omega
    | succ j ih =>
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hij) with rfl | hlt
      · exact hgap i hi (by omega)
      · have h1 := ih hlt (by omega)
        have h2 := hgap j (by omega) (by omega)
        rw [Nat.cast_add, Nat.cast_one]
        linarith
  have hprev_1 : chiFlight o N b_star ρ (k₀ - 1) t = 1 := by
    unfold chiFlight
    have hneN : k₀ - 1 ≠ N := by omega
    have hk_eq : ((k₀ - 1 : ℕ) + 1 : ℤ) = (k₀ : ℤ) := by omega
    have hA : (if k₀ - 1 = 0 then (1 : ℝ) else stepUp (o.t (k₀ - 1 : ℕ) - 2 * b_star) (o.t (k₀ - 1 : ℕ) - b_star) s) = 1 := by
      split_ifs with h0
      · rfl
      · apply stepUp_eq_one (by linarith)
        have hgt := hgap (k₀ - 1) (by omega) (by omega)
        have hk_eq' : ((k₀ - 1 : ℕ) : ℤ) + 1 = (k₀ : ℤ) := by omega
        rw [hk_eq'] at hgt; linarith
    have hB : (if k₀ - 1 = N then (1 : ℝ) else stepDown (o.t ((k₀ - 1 : ℕ) + 1) + b_star) (o.t ((k₀ - 1 : ℕ) + 1) + 2 * b_star) s) = 1 := by
      simp only [hneN, ↓reduceIte, hk_eq]
      exact stepDown_eq_one (by linarith) hs_hi
    change (if k₀ - 1 = 0 then (1 : ℝ) else _) * (if k₀ - 1 = N then (1 : ℝ) else _) = 1
    rw [hA, hB, mul_one]
  have hcurr_1 : chiFlight o N b_star ρ k₀ t = 1 := by
    unfold chiFlight
    have hne0 : k₀ ≠ 0 := by omega
    have hA : (if k₀ = 0 then (1 : ℝ) else stepUp (o.t k₀ - 2 * b_star) (o.t k₀ - b_star) s) = 1 := by
      simp only [hne0, ↓reduceIte]
      exact stepUp_eq_one (by linarith) hs_lo
    have hB : (if k₀ = N then (1 : ℝ) else stepDown (o.t (k₀ + 1) + b_star) (o.t (k₀ + 1) + 2 * b_star) s) = 1 := by
      split_ifs with hN
      · rfl
      · apply stepDown_eq_one (by linarith)
        have hgt := hgap k₀ hk0_1 hk0_N; linarith
    change (if k₀ = 0 then (1 : ℝ) else _) * (if k₀ = N then (1 : ℝ) else _) = 1
    rw [hA, hB, mul_one]
  have hother_0 : ∀ k ≤ N, k ≠ k₀ - 1 → k ≠ k₀ → chiFlight o N b_star ρ k t = 0 := fun k hkN h1 h2 => by
    unfold chiFlight
    by_cases hlt : k < k₀ - 1
    · have hk1_lt : k + 1 < k₀ := by omega
      have hneN : k ≠ N := by omega
      have hB : (if k = N then (1 : ℝ) else stepDown (o.t (k + 1) + b_star) (o.t (k + 1) + 2 * b_star) s) = 0 := by
        simp only [hneN, ↓reduceIte]
        apply stepDown_eq_zero (by linarith)
        have hgt := hmono_gap (k + 1) k₀ (by omega) hk1_lt (by omega)
        have : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
        rw [← this]; linarith
      change _ * (if k = N then (1 : ℝ) else _) = 0
      rw [hB, mul_zero]
    · have hgt_k : k₀ < k := by omega
      have hne0 : k ≠ 0 := by omega
      have hA : (if k = 0 then (1 : ℝ) else stepUp (o.t k - 2 * b_star) (o.t k - b_star) s) = 0 := by
        simp only [hne0, ↓reduceIte]
        apply stepUp_eq_zero (by linarith)
        have hgt := hmono_gap k₀ k hk0_1 hgt_k (by omega)
        linarith
      change (if k = 0 then (1 : ℝ) else _) * _ = 0
      rw [hA, zero_mul]
  have hderiv_0 : ∀ k ≤ N, deriv (chiFlight o N b_star ρ k) t = 0 := fun k hkN => by
    have hlin_d : HasDerivAt (fun r : ℝ => 2 * ρ * r) (2 * ρ) t := by simpa using (hasDerivAt_id t).const_mul (2 * ρ)
    let f1 : ℝ → ℝ := fun r => if k = 0 then 1 else stepUp (o.t k - 2 * b_star) (o.t k - b_star) (2 * ρ * r)
    let f2 : ℝ → ℝ := fun r => if k = N then 1 else stepDown (o.t (k + 1) + b_star) (o.t (k + 1) + 2 * b_star) (2 * ρ * r)
    have hf1_cd : ContDiff ℝ ∞ f1 := by
      dsimp only [f1]; split_ifs; exact contDiff_const; exact (stepUp_contDiff _ _).comp (contDiff_const.mul contDiff_id)
    have hf2_cd : ContDiff ℝ ∞ f2 := by
      dsimp only [f2]; split_ifs; exact contDiff_const; exact (stepDown_contDiff _ _).comp (contDiff_const.mul contDiff_id)
    have hd_mul : deriv (chiFlight o N b_star ρ k) t = deriv f1 t * f2 t + f1 t * deriv f2 t :=
      ((hf1_cd.differentiable (by simp) t).hasDerivAt.mul (hf2_cd.differentiable (by simp) t).hasDerivAt).deriv
    have hdf1 : deriv f1 t = 0 := by
      dsimp only [f1]; split_ifs with hk0
      · exact deriv_const t 1
      · have h1 : deriv (fun r => stepUp (o.t k - 2 * b_star) (o.t k - b_star) (2 * ρ * r)) t =
            deriv (stepUp (o.t k - 2 * b_star) (o.t k - b_star)) s * (2 * ρ) :=
          (((stepUp_contDiff (o.t k - 2 * b_star) (o.t k - b_star)).differentiable
            (by simp) s).hasDerivAt.comp t hlin_d).deriv
        rw [h1]
        have hnot : s ≤ o.t k - 2 * b_star ∨ o.t k - b_star ≤ s := by
          rcases lt_trichotomy k k₀ with hlt | rfl | hgt
          · right; have := hmono_gap k k₀ (by omega) hlt (by omega); linarith
          · right; exact hs_lo
          · left; have := hmono_gap k₀ k hk0_1 hgt (by omega); linarith
        rw [deriv_stepUp_eq_zero_of_le_or_ge (by linarith) hnot, zero_mul]
    have hdf2 : deriv f2 t = 0 := by
      dsimp only [f2]; split_ifs with hkN'
      · exact deriv_const t 1
      · have h1 : deriv (fun r => stepDown (o.t (k + 1) + b_star) (o.t (k + 1) + 2 * b_star) (2 * ρ * r)) t =
            deriv (stepDown (o.t (k + 1) + b_star) (o.t (k + 1) + 2 * b_star)) s * (2 * ρ) :=
          (((stepDown_contDiff (o.t (k + 1) + b_star) (o.t (k + 1) + 2 * b_star)).differentiable
            (by simp) s).hasDerivAt.comp t hlin_d).deriv
        rw [h1]
        have hnot : s ≤ o.t (k + 1) + b_star ∨ o.t (k + 1) + 2 * b_star ≤ s := by
          have hk1_cast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
          rcases lt_trichotomy (k + 1) k₀ with hlt | heq | hgt
          · right; have := hmono_gap (k + 1) k₀ (by omega) hlt (by omega); rw [← hk1_cast]; linarith
          · left; rw [← hk1_cast, heq]; exact hs_hi
          · left; have := hmono_gap k₀ (k + 1) hk0_1 hgt (by omega); rw [← hk1_cast]; linarith
        rw [deriv_stepDown_eq_zero_of_le_or_ge (by linarith) hnot, zero_mul]
    rw [hd_mul, hdf1, hdf2, zero_mul, mul_zero, add_zero]
  exact ⟨hprev_1, hcurr_1, hother_0, hderiv_0⟩

/-- Support bounds for `chiFlight`. -/
theorem chiFlight_support {o : Orbit d} {N : ℕ} {b_star ρ : ℝ}
    (hb : 0 < b_star) (k : ℕ) (t : ℝ) (hne : chiFlight o N b_star ρ k t ≠ 0) :
    let s := 2 * ρ * t
    (1 ≤ k → o.t k - 2 * b_star < s) ∧ (k < N → s < o.t (k + 1) + 2 * b_star) := by
  intro s
  unfold chiFlight at hne
  constructor
  · intro hk1
    by_contra hle; push Not at hle
    have hk0 : k ≠ 0 := by omega
    have h0 : stepUp (o.t k - 2 * b_star) (o.t k - b_star) s = 0 := stepUp_eq_zero (by linarith) hle
    apply hne; simp [hk0, s, h0]
  · intro hkN
    by_contra hle; push Not at hle
    have hneN : k ≠ N := by omega
    have h0 : stepDown (o.t (k + 1) + b_star) (o.t (k + 1) + 2 * b_star) s = 0 := stepDown_eq_zero (by linarith) hle
    apply hne; simp [hneN, s, h0]

/-- Variant with explicit `hk : k ≤ N` (ensuring `k ≠ N → k < N` cleanly). -/
theorem chiFlight_deriv_support {o : Orbit d} {N : ℕ} {b_star ρ : ℝ}
    (hb : 0 < b_star) {k : ℕ} (hk : k ≤ N) (t : ℝ)
    (hne : deriv (chiFlight o N b_star ρ k) t ≠ 0) :
    let s := 2 * ρ * t
    (1 ≤ k ∧ o.t k - 2 * b_star < s ∧ s < o.t k - b_star) ∨
    (k < N ∧ o.t (k + 1) + b_star < s ∧ s < o.t (k + 1) + 2 * b_star) := by
  intro s
  have hlin_d : HasDerivAt (fun r : ℝ => 2 * ρ * r) (2 * ρ) t := by simpa using (hasDerivAt_id t).const_mul (2 * ρ)
  let f1 : ℝ → ℝ := fun r => if k = 0 then 1 else stepUp (o.t k - 2 * b_star) (o.t k - b_star) (2 * ρ * r)
  let f2 : ℝ → ℝ := fun r => if k = N then 1 else stepDown (o.t (k + 1) + b_star) (o.t (k + 1) + 2 * b_star) (2 * ρ * r)
  have hf1_cd : ContDiff ℝ ∞ f1 := by
    dsimp only [f1]; split_ifs; exact contDiff_const; exact (stepUp_contDiff _ _).comp (contDiff_const.mul contDiff_id)
  have hf2_cd : ContDiff ℝ ∞ f2 := by
    dsimp only [f2]; split_ifs; exact contDiff_const; exact (stepDown_contDiff _ _).comp (contDiff_const.mul contDiff_id)
  have hd_mul : deriv (chiFlight o N b_star ρ k) t = deriv f1 t * f2 t + f1 t * deriv f2 t :=
    ((hf1_cd.differentiable (by simp) t).hasDerivAt.mul (hf2_cd.differentiable (by simp) t).hasDerivAt).deriv
  by_contra hneither
  push Not at hneither
  have hdf1 : deriv f1 t = 0 := by
    dsimp only [f1]; split_ifs with hk0
    · exact deriv_const t 1
    · have h1 : deriv (fun r => stepUp (o.t k - 2 * b_star) (o.t k - b_star) (2 * ρ * r)) t =
          deriv (stepUp (o.t k - 2 * b_star) (o.t k - b_star)) s * (2 * ρ) :=
        (((stepUp_contDiff (o.t k - 2 * b_star) (o.t k - b_star)).differentiable
          (by simp) s).hasDerivAt.comp t hlin_d).deriv
      rw [h1]
      have hnot : s ≤ o.t k - 2 * b_star ∨ o.t k - b_star ≤ s := by
        by_contra hc; push Not at hc
        linarith [hneither.1 (by omega) hc.1]
      rw [deriv_stepUp_eq_zero_of_le_or_ge (by linarith) hnot, zero_mul]
  have hdf2 : deriv f2 t = 0 := by
    dsimp only [f2]; split_ifs with hkN
    · exact deriv_const t 1
    · have h1 : deriv (fun r => stepDown (o.t (k + 1) + b_star) (o.t (k + 1) + 2 * b_star) (2 * ρ * r)) t =
          deriv (stepDown (o.t (k + 1) + b_star) (o.t (k + 1) + 2 * b_star)) s * (2 * ρ) :=
        (((stepDown_contDiff (o.t (k + 1) + b_star) (o.t (k + 1) + 2 * b_star)).differentiable
          (by simp) s).hasDerivAt.comp t hlin_d).deriv
      rw [h1]
      have hnot : s ≤ o.t (k + 1) + b_star ∨ o.t (k + 1) + 2 * b_star ≤ s := by
        by_contra hc; push Not at hc
        linarith [hneither.2 (by omega) hc.1]
      rw [deriv_stepDown_eq_zero_of_le_or_ge (by linarith) hnot, zero_mul]
  rw [hd_mul, hdf1, hdf2, zero_mul, mul_zero, add_zero] at hne
  exact hne rfl

/-- Active-flight relative time bound: whenever `chiFlight o N b_* ρ k t ≠ 0` (or its derivative is nonzero)
for `k ≤ N` and `0 ≤ t ≤ Tz` with `4 * Tz < o.t (N + 1)`, `|t - (flightRec ... k).tRef| ≤ diam Ω + 2`! -/
theorem chiFlight_active_dt_bound {Ω : Set (V (n + 1))} (hΩ : Domain Ω)
    {z : State (n + 1)} {o : Orbit (n + 1)} (hreg : Regular Ω z o)
    (ch_at : ∀ y ∈ frontier Ω, BoundaryChart Ω y) (w : Wall) (K : ℕ)
    {h b_star ρ Tz : ℝ} (hb : 0 < b_star) (hb1 : b_star ≤ 1) (hρ1 : 1 / 2 ≤ ρ) (hρ2 : ρ ≤ 3 / 2)
    {N : ℕ} (hN1 : 4 * Tz < o.t (N + 1))
    {k : ℕ} (hk : k ≤ N) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ Tz)
    (hact : chiFlight o N b_star ρ k t ≠ 0 ∨ deriv (chiFlight o N b_star ρ k) t ≠ 0) :
    |t - (flightRec hreg ch_at w K h ρ k).tRef| ≤ diam Ω + 2 := by
  have hρ_pos : 0 < ρ := by linarith
  have hchord_le : ∀ i : ℤ, o.t (i + 1) - o.t i ≤ diam Ω := fun i => by
    have hpos : 0 < o.t (i + 1) - o.t i := sub_pos.mpr (hreg.mono (by omega))
    have hnorm : o.t (i + 1) - o.t i = dist (o.y (i + 1)) (o.y i) := by
      rw [← hreg.endpt i, Orbit.atFlight, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hpos.le, hreg.speed i, mul_one]
    rw [hnorm, ← Metric.diam_closure]
    exact Metric.dist_le_diam_of_mem hΩ.2.2.2.1.isCompact_closure.isBounded
      (frontier_subset_closure (hreg.hit (i + 1))) (frontier_subset_closure (hreg.hit i))
  let s : ℝ := 2 * ρ * t
  have hlo : 1 ≤ k → o.t k - 2 * b_star ≤ s := fun hk1 => by
    rcases hact with h1 | h2
    · exact (chiFlight_support hb k t h1).1 hk1 |>.le
    · rcases chiFlight_deriv_support hb hk t h2 with ⟨_, hlt, _⟩ | ⟨hkN, hgt, _⟩
      · exact hlt.le
      · have := hreg.mono (show (k : ℤ) < (k : ℤ) + 1 by omega); linarith
  have hhi : s ≤ o.t (k + 1) + 2 * b_star := by
    by_cases hkN : k < N
    · rcases hact with h1 | h2
      · exact (chiFlight_support hb k t h1).2 hkN |>.le
      · rcases chiFlight_deriv_support hb hk t h2 with ⟨_, _, hlt⟩ | ⟨_, _, hlt⟩
        · have := hreg.mono (show (k : ℤ) < (k : ℤ) + 1 by omega); linarith
        · exact hlt.le
    · have hkEq : k = N := by omega
      rw [hkEq]
      have hs_le : s ≤ 3 * Tz := by dsimp only [s]; nlinarith only [ht0, htT, hρ2]
      linarith [hN1, hb]
  cases k with
  | zero =>
    simp only [flightRec, sub_zero, abs_of_nonneg ht0]
    have ht1 : o.t 1 ≤ diam Ω := by
      have hc0 := hchord_le 0; rw [zero_add] at hc0; linarith [hreg.2.1]
    have hs_le : 2 * ρ * t ≤ diam Ω + 2 := by
      have : ((0 : ℕ) : ℤ) + 1 = 1 := rfl
      rw [this] at hhi; linarith
    nlinarith only [ht0, hρ1, hs_le]
  | succ k =>
    simp only [flightRec]
    have hlo' : o.t (k + 1 : ℕ) - 2 * b_star ≤ s := hlo (Nat.succ_pos k)
    have hch : o.t ((k + 1 : ℕ) + 1) - o.t (k + 1 : ℕ) ≤ diam Ω := by
      simpa [Int.natCast_succ] using hchord_le (k + 1 : ℕ)
    have hdiff : |s - o.t (k + 1 : ℕ)| ≤ diam Ω + 2 := by
      rw [abs_le]; constructor <;> linarith [hlo', hhi, hch, Metric.diam_nonneg (s := Ω)]
    have heq : t - o.t ((k : ℤ) + 1) / (2 * ρ) = (s - o.t ((k : ℤ) + 1)) / (2 * ρ) := by
      dsimp only [s]; field_simp [hρ_pos.ne']
    rw [heq, abs_div, abs_of_pos (by positivity : 0 < 2 * ρ)]
    push_cast at hdiff
    exact (div_le_self (abs_nonneg _) (by linarith)).trans hdiff

/-- Exterior ray separation on every turn-on / turn-off zone (`deriv (chiFlight ...) t ≠ 0`):
EVERY `x ∈ closure Ω` is at distance `≥ c_0 * L⁻²` from the packet center `o.atFlight k (2 ρ t)`! -/
theorem chiFlight_deriv_exterior_dist {Ω : Set (V d)} (hΩ : Domain Ω)
    {r_c C_col : ℝ} (hcol : ∀ x : V d, |sd Ω x| ≤ r_c →
      ContDiffAt ℝ ∞ (sd Ω) x ∧ retract Ω x ∈ frontier Ω ∧
      ContDiffAt ℝ ∞ (normal Ω) x ∧ ‖fderiv ℝ (normal Ω) x‖ ≤ C_col)
    {z : State d} {o : Orbit d} (hreg : Regular Ω z o)
    {L N : ℕ} (hL : 1 ≤ L) {c_0 ρ : ℝ}
    (hc0_pos : 0 < c_0) (hc0_r : 8 * c_0 ≤ r_c) (hc0_C : 16 * C_col * c_0 ≤ 1)
    (halpha : ∀ j : ℕ, 1 ≤ j → j ≤ N → (L : ℝ)⁻¹ < Charge.alpha Ω o j)
    {k : ℕ} (hk : k ≤ N) {t : ℝ}
    (hne : deriv (chiFlight o N (4 * c_0 * (L : ℝ)⁻¹) ρ k) t ≠ 0) :
    ∀ x ∈ closure Ω, c_0 * (L : ℝ)⁻¹ ^ 2 ≤ ‖x - o.atFlight k (2 * ρ * t)‖ := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hLinv_pos : 0 < (L : ℝ)⁻¹ := inv_pos.mpr hL_pos
  have hLinv_le1 : (L : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL_ge1
  let b_star : ℝ := 4 * c_0 * (L : ℝ)⁻¹
  have hb_pos : 0 < b_star := by positivity
  let s : ℝ := 2 * ρ * t
  rcases chiFlight_deriv_support hb_pos hk t hne with ⟨hk1, hs1, hs2⟩ | ⟨hkN, hs1, hs2⟩
  · -- Turn-on zone: o.t k - 2 b_* < s < o.t k - b_*, leaving o.y k along -o.u k
    let τ : ℝ := o.t k - s
    have hτ_lo : b_star ≤ τ := by dsimp only [τ]; linarith
    have hτ_hi : τ ≤ 2 * b_star := by dsimp only [τ]; linarith
    have hτ0 : 0 ≤ τ := le_trans hb_pos.le hτ_lo
    have hτr : τ ≤ r_c := by
      have : 2 * b_star ≤ 8 * c_0 := by dsimp only [b_star]; nlinarith only [hc0_pos, hLinv_le1]
      linarith
    have hα_gt : (L : ℝ)⁻¹ < Charge.alpha Ω o k := halpha k hk1 hk
    have hα_pos : 0 < Charge.alpha Ω o k := lt_trans hLinv_pos hα_gt
    have hC0 : 0 ≤ C_col := by
      have := (hcol (o.y k) (by rw [sd_boundary (hreg.hit k), abs_zero]; linarith)).2.2.2
      exact (norm_nonneg _).trans this
    have hsmall : C_col * τ ≤ Charge.alpha Ω o k / 2 := by
      have h1 : C_col * τ ≤ C_col * (2 * b_star) := mul_le_mul_of_nonneg_left hτ_hi hC0
      have h2 : C_col * (2 * b_star) = (8 * C_col * c_0) * (L : ℝ)⁻¹ := by dsimp only [b_star]; ring
      have h3 : (8 * C_col * c_0) * (L : ℝ)⁻¹ ≤ (1 / 2 : ℝ) * (L : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right (by linarith) hLinv_pos.le
      linarith
    have hval : inner ℝ (normal Ω (o.y k)) (-o.u k) = Charge.alpha Ω o k := by
      rw [inner_neg_right, Charge.reflected_cosine hreg k, neg_neg]
    have hpt : o.atFlight k s = o.y k + τ • (-o.u k) := by
      dsimp only [Orbit.atFlight, τ]; rw [smul_neg, ← neg_smul, neg_sub]
    have hray := (ray_exterior_dist_ge hΩ hcol (hreg.hit k) (by rw [norm_neg]; exact hreg.speed k)
      hα_pos hval hτ0 hτr hsmall).2
    intro x hx
    rw [hpt]
    refine le_trans ?_ (hray x hx)
    have h1 : (1 / 2 : ℝ) * (L : ℝ)⁻¹ * b_star ≤ Charge.alpha Ω o k / 2 * τ := by
      have ha : (1 / 2 : ℝ) * (L : ℝ)⁻¹ ≤ Charge.alpha Ω o k / 2 := by linarith
      exact mul_le_mul ha hτ_lo hb_pos.le (by positivity)
    have h2 : (1 / 2 : ℝ) * (L : ℝ)⁻¹ * b_star = 2 * c_0 * (L : ℝ)⁻¹ ^ 2 := by dsimp only [b_star]; ring
    nlinarith only [h1, h2, hc0_pos, sq_nonneg (L : ℝ)⁻¹]
  · -- Turn-off zone: o.t (k+1) + b_* < s < o.t (k+1) + 2 b_*, leaving o.y (k+1) along o.u k
    let τ : ℝ := s - o.t (k + 1)
    have hτ_lo : b_star ≤ τ := by dsimp only [τ]; linarith
    have hτ_hi : τ ≤ 2 * b_star := by dsimp only [τ]; linarith
    have hτ0 : 0 ≤ τ := le_trans hb_pos.le hτ_lo
    have hτr : τ ≤ r_c := by
      have : 2 * b_star ≤ 8 * c_0 := by dsimp only [b_star]; nlinarith only [hc0_pos, hLinv_le1]
      linarith
    have hk1_cast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
    have hα_gt : (L : ℝ)⁻¹ < Charge.alpha Ω o (k + 1) := by
      rw [← hk1_cast]; exact halpha (k + 1) (Nat.succ_pos k) (by omega)
    have hα_pos : 0 < Charge.alpha Ω o (k + 1) := lt_trans hLinv_pos hα_gt
    have hC0 : 0 ≤ C_col := by
      have := (hcol (o.y (k + 1)) (by rw [sd_boundary (hreg.hit (k + 1)), abs_zero]; linarith)).2.2.2
      exact (norm_nonneg _).trans this
    have hsmall : C_col * τ ≤ Charge.alpha Ω o (k + 1) / 2 := by
      have h1 : C_col * τ ≤ C_col * (2 * b_star) := mul_le_mul_of_nonneg_left hτ_hi hC0
      have h2 : C_col * (2 * b_star) = (8 * C_col * c_0) * (L : ℝ)⁻¹ := by dsimp only [b_star]; ring
      have h3 : (8 * C_col * c_0) * (L : ℝ)⁻¹ ≤ (1 / 2 : ℝ) * (L : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right (by linarith) hLinv_pos.le
      linarith
    have hval : inner ℝ (normal Ω (o.y (k + 1))) (o.u k) = Charge.alpha Ω o (k + 1) := by
      unfold Charge.alpha; rw [real_inner_comm, add_sub_cancel_right]
    have hpt : o.atFlight k s = o.y (k + 1) + τ • o.u k := by
      rw [← hreg.endpt k]; dsimp only [Orbit.atFlight, τ]; rw [add_assoc, ← add_smul]; congr 2; ring
    have hray := (ray_exterior_dist_ge hΩ hcol (hreg.hit (k + 1)) (hreg.speed k) hα_pos hval hτ0 hτr hsmall).2
    intro x hx
    rw [hpt]
    refine le_trans ?_ (hray x hx)
    have h1 : (1 / 2 : ℝ) * (L : ℝ)⁻¹ * b_star ≤ Charge.alpha Ω o (k + 1) / 2 * τ :=
      mul_le_mul (by linarith) hτ_lo hb_pos.le (by positivity)
    have h2 : (1 / 2 : ℝ) * (L : ℝ)⁻¹ * b_star = 2 * c_0 * (L : ℝ)⁻¹ ^ 2 := by dsimp only [b_star]; ring
    nlinarith only [h1, h2, hc0_pos, sq_nonneg (L : ℝ)⁻¹]

/-- Off-core frontier distance bound: when `s = 2 ρ t` lies outside every core window `|s - o.t k₀| ≤ b_*`
(`1 ≤ k₀ ≤ N`) and `chiFlight ... k t ≠ 0`, EVERY boundary point `y ∈ frontier Ω` is at distance
`≥ c_0 * L⁻²` from `o.atFlight k (2 ρ t)`! -/
theorem chiFlight_off_core_frontier_dist {Ω : Set (V d)} (hΩ : Domain Ω)
    {r_c C_col : ℝ} (hr_c : 0 < r_c) (hCcol : 1 ≤ C_col)
    (hcol : ∀ x : V d, |sd Ω x| ≤ r_c →
      ContDiffAt ℝ ∞ (sd Ω) x ∧ retract Ω x ∈ frontier Ω ∧
      ContDiffAt ℝ ∞ (normal Ω) x ∧ ‖fderiv ℝ (normal Ω) x‖ ≤ C_col)
    {D : ℝ} (hD : 0 ≤ D)
    {z : State d} {o : Orbit d} (hreg : Regular Ω z o)
    {L N : ℕ} (hL : 1 ≤ L) {c_0 ρ Tz u : ℝ}
    (hc0_pos : 0 < c_0) (hc0_le : c_0 ≤ 1 / 20) (hc0_r : 8 * c_0 ≤ r_c) (hc0_C : 16 * C_col * c_0 ≤ 1)
    (hρ1 : 1 / 2 ≤ ρ) (hρ2 : ρ ≤ 3 / 2)
    (hu_le : u ≤ Tz) (hb_le_u : 4 * c_0 * (L : ℝ)⁻¹ ≤ u)
    (hTz_ltL : 8 * Tz < L) (hN1 : 4 * Tz < o.t (N + 1))
    (hsd_z : (L : ℝ)⁻¹ < sd Ω z.1)
    (hnoThin : ∀ s ∈ Icc (-D) (2 * (L : ℝ) + D), Impact.flow Ω s z ∉ Collar.thin Ω ((L : ℝ)⁻¹ ^ 2) (L : ℝ)⁻¹)
    (halpha : ∀ j : ℕ, 1 ≤ j → j ≤ N → (L : ℝ)⁻¹ < Charge.alpha Ω o j)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ Tz)
    (hoff : ∀ k₀ : ℕ, 1 ≤ k₀ → k₀ ≤ N → 4 * c_0 * (L : ℝ)⁻¹ < |2 * ρ * t - o.t k₀|)
    {k : ℕ} (hk : k ≤ N)
    (hact : chiFlight o N (4 * c_0 * (L : ℝ)⁻¹) ρ k t ≠ 0) :
    ∀ y ∈ frontier Ω, c_0 * (L : ℝ)⁻¹ ^ 2 ≤ ‖y - o.atFlight k (2 * ρ * t)‖ := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hLinv_pos : 0 < (L : ℝ)⁻¹ := inv_pos.mpr hL_pos
  have hLinv_le1 : (L : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL_ge1
  let b_star : ℝ := 4 * c_0 * (L : ℝ)⁻¹
  have hb_pos : 0 < b_star := by positivity
  let s : ℝ := 2 * ρ * t
  have hs0 : 0 ≤ s := by dsimp only [s]; nlinarith only [ht0, hρ1]
  have hs_le3T : s ≤ 3 * Tz := by dsimp only [s]; nlinarith only [ht0, htT, hρ2]
  have hsupp := chiFlight_support hb_pos k t hact
  -- Case 1: s < o.t k - b_* (only possible when k ≥ 1)
  by_cases hleft : s < o.t k - b_star
  · have hk1 : 1 ≤ k := by
      by_contra h0; have hk0 : k = 0 := by omega
      rw [hk0, Nat.cast_zero] at hleft
      have ht0_neg := (orbit_t0_t1_bounds hΩ hreg hsd_z).1
      have : b_star < (L : ℝ)⁻¹ := by dsimp only [b_star]; nlinarith only [hc0_le, hLinv_pos]
      linarith
    have hgt : o.t k - 2 * b_star < s := hsupp.1 hk1
    let τ : ℝ := o.t k - s
    have hτ_lo : b_star ≤ τ := by dsimp only [τ]; linarith
    have hτ_hi : τ ≤ 2 * b_star := by dsimp only [τ]; linarith
    have hα_gt : (L : ℝ)⁻¹ < Charge.alpha Ω o k := halpha k hk1 hk
    have hα_pos : 0 < Charge.alpha Ω o k := lt_trans hLinv_pos hα_gt
    have hτr : τ ≤ r_c := by
      have : 2 * b_star ≤ 8 * c_0 := by dsimp only [b_star]; nlinarith only [hc0_pos, hLinv_le1]
      linarith
    have hsmall : C_col * τ ≤ Charge.alpha Ω o k / 2 := by
      have h1 : C_col * τ ≤ C_col * (2 * b_star) := mul_le_mul_of_nonneg_left hτ_hi (by linarith)
      have h2 : C_col * (2 * b_star) = (8 * C_col * c_0) * (L : ℝ)⁻¹ := by dsimp only [b_star]; ring
      have h3 : (8 * C_col * c_0) * (L : ℝ)⁻¹ ≤ (1 / 2 : ℝ) * (L : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right (by linarith) hLinv_pos.le
      linarith
    have hval : inner ℝ (normal Ω (o.y k)) (-o.u k) = Charge.alpha Ω o k := by
      rw [inner_neg_right, Charge.reflected_cosine hreg k, neg_neg]
    have hpt : o.atFlight k s = o.y k + τ • (-o.u k) := by
      dsimp only [Orbit.atFlight, τ]; rw [smul_neg, ← neg_smul, neg_sub]
    have hray := (ray_exterior_dist_ge hΩ hcol (hreg.hit k) (by rw [norm_neg]; exact hreg.speed k)
      hα_pos hval (le_trans hb_pos.le hτ_lo) hτr hsmall).2
    intro y hy
    rw [hpt]
    refine le_trans ?_ (hray y (frontier_subset_closure hy))
    have h1 : (1 / 2 : ℝ) * (L : ℝ)⁻¹ * b_star ≤ Charge.alpha Ω o k / 2 * τ :=
      mul_le_mul (by linarith) hτ_lo hb_pos.le (by positivity)
    have h2 : (1 / 2 : ℝ) * (L : ℝ)⁻¹ * b_star = 2 * c_0 * (L : ℝ)⁻¹ ^ 2 := by dsimp only [b_star]; ring
    nlinarith only [h1, h2, hc0_pos, sq_nonneg (L : ℝ)⁻¹]
  · -- Case 2: o.t (k + 1) + b_* < s (only possible when k < N)
    by_cases hright : o.t (k + 1) + b_star < s
    · have hkN : k < N := by
        by_contra hge; have hkEq : k = N := by omega
        rw [hkEq] at hright; linarith
      have hlt : s < o.t (k + 1) + 2 * b_star := hsupp.2 hkN
      let τ : ℝ := s - o.t (k + 1)
      have hτ_lo : b_star ≤ τ := by dsimp only [τ]; linarith
      have hτ_hi : τ ≤ 2 * b_star := by dsimp only [τ]; linarith
      have hk1_cast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
      have hα_gt : (L : ℝ)⁻¹ < Charge.alpha Ω o (k + 1) := by
        rw [← hk1_cast]; exact halpha (k + 1) (Nat.succ_pos k) (by omega)
      have hα_pos : 0 < Charge.alpha Ω o (k + 1) := lt_trans hLinv_pos hα_gt
      have hτr : τ ≤ r_c := by
        have : 2 * b_star ≤ 8 * c_0 := by dsimp only [b_star]; nlinarith only [hc0_pos, hLinv_le1]
        linarith
      have hsmall : C_col * τ ≤ Charge.alpha Ω o (k + 1) / 2 := by
        have h1 : C_col * τ ≤ C_col * (2 * b_star) := mul_le_mul_of_nonneg_left hτ_hi (by linarith)
        have h2 : C_col * (2 * b_star) = (8 * C_col * c_0) * (L : ℝ)⁻¹ := by dsimp only [b_star]; ring
        have h3 : (8 * C_col * c_0) * (L : ℝ)⁻¹ ≤ (1 / 2 : ℝ) * (L : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith) hLinv_pos.le
        linarith
      have hval : inner ℝ (normal Ω (o.y (k + 1))) (o.u k) = Charge.alpha Ω o (k + 1) := by
        unfold Charge.alpha; rw [real_inner_comm, add_sub_cancel_right]
      have hpt : o.atFlight k s = o.y (k + 1) + τ • o.u k := by
        rw [← hreg.endpt k]; dsimp only [Orbit.atFlight, τ]; rw [add_assoc, ← add_smul]; congr 2; ring
      have hray := (ray_exterior_dist_ge hΩ hcol (hreg.hit (k + 1)) (hreg.speed k) hα_pos hval
        (le_trans hb_pos.le hτ_lo) hτr hsmall).2
      intro y hy
      rw [hpt]
      refine le_trans ?_ (hray y (frontier_subset_closure hy))
      have h1 : (1 / 2 : ℝ) * (L : ℝ)⁻¹ * b_star ≤ Charge.alpha Ω o (k + 1) / 2 * τ :=
        mul_le_mul (by linarith) hτ_lo hb_pos.le (by positivity)
      have h2 : (1 / 2 : ℝ) * (L : ℝ)⁻¹ * b_star = 2 * c_0 * (L : ℝ)⁻¹ ^ 2 := by dsimp only [b_star]; ring
      nlinarith only [h1, h2, hc0_pos, sq_nonneg (L : ℝ)⁻¹]
    · -- Case 3: interior of flight k, o.t k + b_* ≤ s ≤ o.t (k + 1) - b_*!
      push Not at hleft hright
      have hs_lo : o.t k + b_star ≤ s := by
        by_cases hk0 : k = 0
        · rw [hk0, Nat.cast_zero]
          have ht0_neg := (orbit_t0_t1_bounds hΩ hreg hsd_z).1
          have : b_star < (L : ℝ)⁻¹ := by dsimp only [b_star]; nlinarith only [hc0_le, hLinv_pos]
          linarith
        · have hne : b_star < |s - o.t k| := hoff k (by omega) hk
          rcases lt_or_gt_of_ne (show s ≠ o.t k from fun heq => by rw [heq, sub_self, abs_zero] at hne; linarith) with h1 | h2
          · exfalso; rw [abs_of_neg (by linarith)] at hne; linarith
          · rw [abs_of_pos (by linarith)] at hne; linarith
      have hs_hi : s ≤ o.t (k + 1) - b_star := by
        by_cases hkN : k = N
        · rw [hkN]; linarith
        · have hk1_cast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
          have hne : b_star < |s - o.t (k + 1)| := by
            have := hoff (k + 1) (Nat.succ_pos k) (by omega)
            rwa [hk1_cast] at this
          rcases lt_or_gt_of_ne (show s ≠ o.t (k + 1) from fun heq => by rw [heq, sub_self, abs_zero] at hne; linarith) with h1 | h2
          · rw [abs_of_neg (by linarith)] at hne; linarith
          · exfalso; rw [abs_of_pos (by linarith)] at hne; linarith
      have hs_in : s ∈ Icc (-D) (2 * (L : ℝ) + D) := ⟨by linarith, by linarith⟩
      exact (flight_interior_dist_ge hΩ hr_c hCcol hcol hreg hL hc0_pos (by linarith)
        (by linarith) hc0_C k hs_lo hs_hi (hnoThin s hs_in)).2

end Weyl.Dyn

