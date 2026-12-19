module

public import TwoTermWeylLawLean.R10DynGeom
public import TwoTermWeylLawLean.PathCost

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal BigOperators ComplexConjugate SchwartzMap FourierTransform

namespace Weyl.Dyn

open Dirichlet Boundary MeasureId GaussDiv

variable {n : ℕ}

private theorem clm_add_apply {𝕜 E F : Type*} [Semiring 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousAdd F]
    (f g : E →L[𝕜] F) (x : E) : (f + g) x = f x + g x := rfl

private theorem clm_smul_apply {R 𝕜 E F : Type*} [Semiring R] [Semiring 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommMonoid F] [Module 𝕜 F] [Module R F] [SMulCommClass 𝕜 R F]
    [TopologicalSpace F] [ContinuousConstSMul R F]
    (c : R) (f : E →L[𝕜] F) (x : E) : (c • f) x = c • f x := rfl

private theorem clm_sum_apply {ι 𝕜 E F : Type*} [Semiring 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousAdd F]
    (s : Finset ι) (f : ι → E →L[𝕜] F) (x : E) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg (f a x + ·) ih

private theorem axis_expansion {m : ℕ} (v : V m) : ∑ j : Fin m, v j • axis j = v := by
  ext k; simp [axis, EuclideanSpace.single, Pi.single_apply]

private theorem contDiff_two_iff_fderiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} :
    ContDiff ℝ 2 f ↔
      Differentiable ℝ f ∧ Differentiable ℝ (fderiv ℝ f) ∧ Continuous (fderiv ℝ (fderiv ℝ f)) := by
  rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 by rfl, contDiff_succ_iff_fderiv,
    contDiff_one_iff_fderiv]
  simp

private theorem integrable_finset_sum' {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {s : Finset ι} {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem norm_iteratedFDeriv_iteratedFDeriv_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} (hg : ContDiff ℝ ∞ g) {k : ℕ} (hk : k ≤ 2) (m : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ k (iteratedFDeriv ℝ m g) x‖ ≤ ‖iteratedFDeriv ℝ (m + k) g x‖ := by
  interval_cases k
  · rw [norm_iteratedFDeriv_zero, add_zero]
  · rw [norm_iteratedFDeriv_one, norm_fderiv_iteratedFDeriv]
  · rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F
    have hfeq : fderiv ℝ (iteratedFDeriv ℝ m g) = fun y => e (iteratedFDeriv ℝ (m + 1) g y) := by
      ext y v w
      rw [iteratedFDeriv_succ_eq_comp_left]
      change fderiv ℝ (iteratedFDeriv ℝ m g) y v w = e (e.symm (fderiv ℝ (iteratedFDeriv ℝ m g) y)) v w
      rw [e.apply_symm_apply]
    rw [hfeq]
    have hd : HasFDerivAt (fun y => e (iteratedFDeriv ℝ (m + 1) g y))
        (e.toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ (iteratedFDeriv ℝ (m + 1) g) x)) x :=
      e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x
        ((hg.iteratedFDeriv_right (m := ∞) (i := m + 1) (by simp)).differentiable (by simp) x).hasFDerivAt
    rw [hd.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    change ‖e (fderiv ℝ (iteratedFDeriv ℝ (m + 1) g) x v)‖ ≤ _
    rw [e.norm_map]
    refine ((fderiv ℝ (iteratedFDeriv ℝ (m + 1) g) x).le_opNorm v).trans ?_
    rw [norm_fderiv_iteratedFDeriv, show m + 1 + 1 = m + 2 by omega]

private theorem norm_iteratedFDeriv_two {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x : E) :
    ‖iteratedFDeriv ℝ 2 f x‖ = ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]

private theorem hasFDerivAt_fderiv_comp {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : F → G} {g : E → F} {v : E}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ 2 g) :
    HasFDerivAt (fun x => fderiv ℝ f (g x))
      ((fderiv ℝ (fderiv ℝ f) (g v)).comp (fderiv ℝ g v)) v :=
  ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (g v)).hasFDerivAt.comp v
    (hg.differentiable (by norm_num) v).hasFDerivAt

/-! ## Section 1: Scaled boundary graph `phiScaledDeriv` and `gradPhiScaledDeriv` -/

/-- Exact integral representation of the `k`-th `u`-derivative of `φ_u(v) = φ(u v) / u²`:
`phiScaledDeriv φ k u v = ∫ θ in 0..1, (1 - θ) θ^k D^{k+2}φ(θ u v)[v, ..., v]`. -/
def phiScaledDeriv (φ : V n → ℝ) (k : ℕ) (u : ℝ) (v : V n) : ℝ :=
  ∫ θ in (0 : ℝ)..1, (1 - θ) * θ ^ k * iteratedFDeriv ℝ (k + 2) φ ((θ * u) • v) (fun _ => v)

/-- Scaled boundary graph `φ_u(v) = phiScaledDeriv φ 0 u v`, smooth at `u = 0` with `u² φ_u(v) = φ(u v)`. -/
def phiScaled (φ : V n → ℝ) (u : ℝ) (v : V n) : ℝ :=
  phiScaledDeriv φ 0 u v

/-- Exact integral representation of the `k`-th `u`-derivative of `u⁻¹ ∂_j φ(u v)`:
`gradPhiScaledDeriv φ k u v j = ∫ θ in 0..1, θ^k D^{k+1}(∂_j φ)(θ u v)[v, ..., v]`. -/
def gradPhiScaledDeriv (φ : V n → ℝ) (k : ℕ) (u : ℝ) (v : V n) (j : Fin n) : ℝ :=
  ∫ θ in (0 : ℝ)..1, θ ^ k * iteratedFDeriv ℝ (k + 1) (fun x => gradient φ x j) ((θ * u) • v) (fun _ => v)

/-- Helper: directional derivative of `iteratedFDeriv ℝ m g` along a ray `s ↦ (s • v)`. -/
private theorem hasDerivAt_iteratedFDeriv_ray {g : V n → ℝ} (hg : ContDiff ℝ ∞ g) (m : ℕ)
    (v : V n) (s : ℝ) :
    HasDerivAt (fun r : ℝ => iteratedFDeriv ℝ m g (r • v) (fun _ => v))
      (iteratedFDeriv ℝ (m + 1) g (s • v) (fun _ => v)) s := by
  let ev : ContinuousMultilinearMap ℝ (fun _ : Fin m => V n) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => V n) ℝ (fun _ => v)
  have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ m g) (s • v) :=
    hg.differentiable_iteratedFDeriv (m := m) (by simp) (s • v)
  have hline : HasDerivAt (fun r : ℝ => r • v) v s := by
    simpa using (hasDerivAt_id' s).smul_const v
  have hcomp := (ev.hasFDerivAt.comp (s • v) hdiff.hasFDerivAt).comp_hasDerivAt s hline
  refine hcomp.congr_deriv ?_
  change fderiv ℝ (iteratedFDeriv ℝ m g) (s • v) v (fun _ => v) = _
  rw [iteratedFDeriv_succ_apply_left]
  rfl

/-- Exact Taylor identity `u² * phiScaled φ u v = φ (u • v)` whenever `φ 0 = 0` and `fderiv ℝ φ 0 = 0`. -/
theorem u_sq_mul_phiScaled {φ : V n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ0 : φ 0 = 0)
    (hφ1 : fderiv ℝ φ 0 = 0) (u : ℝ) (v : V n) :
    u ^ 2 * phiScaled φ u v = φ (u • v) := by
  let f : ℝ → ℝ := fun θ => φ ((θ * u) • v)
  let f' : ℝ → ℝ := fun θ => u * iteratedFDeriv ℝ 1 φ ((θ * u) • v) (fun _ => v)
  let f'' : ℝ → ℝ := fun θ => u ^ 2 * iteratedFDeriv ℝ 2 φ ((θ * u) • v) (fun _ => v)
  have hf_d : ∀ θ : ℝ, HasDerivAt f (f' θ) θ := fun θ => by
    have h1 := (hasDerivAt_iteratedFDeriv_ray hφ 0 v (θ * u)).comp θ ((hasDerivAt_id' θ).mul_const u)
    have hfun : ((fun r : ℝ => iteratedFDeriv ℝ 0 φ (r • v) (fun _ => v)) ∘ fun y => y * u) = f := by
      ext r; simp [f, iteratedFDeriv_zero_apply]
    rw [hfun] at h1
    refine h1.congr_deriv ?_
    dsimp only [f']; ring
  have hf'_d : ∀ θ : ℝ, HasDerivAt f' (f'' θ) θ := fun θ => by
    have h1 := (hasDerivAt_iteratedFDeriv_ray hφ 1 v (θ * u)).comp θ ((hasDerivAt_id' θ).mul_const u)
    have h2 := h1.const_mul u
    refine h2.congr_deriv ?_
    dsimp only [f'']; ring
  have h1_cont : Continuous (fun θ : ℝ => (1 - θ) * f'' θ) := by
    have h2 : Continuous (fun θ : ℝ => iteratedFDeriv ℝ 2 φ ((θ * u) • v) (fun _ => v)) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => V n) ℝ (fun _ => v)).continuous.comp
        ((hφ.continuous_iteratedFDeriv (m := 2) (by simp)).comp
          ((continuous_id.mul continuous_const).smul continuous_const))
    exact ((continuous_const.sub continuous_id).mul (continuous_const.mul h2))
  have hf'_cont : Continuous f' := by
    have h1 : Continuous (fun θ : ℝ => iteratedFDeriv ℝ 1 φ ((θ * u) • v) (fun _ => v)) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => V n) ℝ (fun _ => v)).continuous.comp
        ((hφ.continuous_iteratedFDeriv (m := 1) (by simp)).comp
          ((continuous_id.mul continuous_const).smul continuous_const))
    exact continuous_const.mul h1
  -- Integration by parts: ∫_0^1 (1 - θ) f''(θ) dθ = [(1-θ) f'(θ)]_0^1 + ∫_0^1 f'(θ) dθ
  have hibp : (∫ θ in (0 : ℝ)..1, (1 - θ) * f'' θ) =
      ((1 - 1) * f' 1 - (1 - 0) * f' 0) + ∫ θ in (0 : ℝ)..1, f' θ := by
    have hderiv_prod : ∀ θ ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun r => (1 - r) * f' r) ((1 - θ) * f'' θ - f' θ) θ := fun θ _ => by
      have hd1 : HasDerivAt (fun r : ℝ => 1 - r) (-1) θ := (hasDerivAt_id' θ).const_sub 1
      refine (hd1.mul (hf'_d θ)).congr_deriv ?_; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_prod
      ((h1_cont.sub hf'_cont).intervalIntegrable 0 1)
    rw [intervalIntegral.integral_sub (h1_cont.intervalIntegrable 0 1) (hf'_cont.intervalIntegrable 0 1)] at hftc
    linarith
  have hftc1 : (∫ θ in (0 : ℝ)..1, f' θ) = f 1 - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hf_d θ) (hf'_cont.intervalIntegrable 0 1)
  have hf0 : f 0 = 0 := by simp [f, hφ0]
  have hf1 : f 1 = φ (u • v) := by simp [f]
  have hf'0 : f' 0 = 0 := by
    simp [f', iteratedFDeriv_one_apply, hφ1]
  have hpull : u ^ 2 * phiScaled φ u v = ∫ θ in (0 : ℝ)..1, (1 - θ) * f'' θ := by
    unfold phiScaled phiScaledDeriv
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    dsimp only [f'']; ring
  rw [hpull, hibp, hftc1, hf0, hf1, hf'0]
  ring

/-- Exact integral identity `u * gradPhiScaledDeriv φ 0 u v j = gradient φ (u • v) j`. -/
theorem u_mul_gradPhiScaled {φ : V n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ1 : fderiv ℝ φ 0 = 0)
    (u : ℝ) (v : V n) (j : Fin n) :
    u * gradPhiScaledDeriv φ 0 u v j = gradient φ (u • v) j := by
  let g : V n → ℝ := fun x => gradient φ x j
  have hg_cd : ContDiff ℝ ∞ g := by
    have hgrad_cd : ContDiff ℝ ∞ (gradient φ) :=
      (InnerProductSpace.toDual ℝ (V n)).symm.toContinuousLinearEquiv.contDiff.comp (hφ.fderiv_right (by simp))
    exact (EuclideanSpace.proj j).contDiff.comp hgrad_cd
  have hg0 : g 0 = 0 := by
    have hgrad0 : gradient φ 0 = 0 := by
      refine ext_inner_right ℝ fun w => ?_
      rw [inner_gradient_left, hφ1]; simp
    simp [g, hgrad0]
  let f : ℝ → ℝ := fun θ => g ((θ * u) • v)
  let f' : ℝ → ℝ := fun θ => u * iteratedFDeriv ℝ 1 g ((θ * u) • v) (fun _ => v)
  have hf_d : ∀ θ : ℝ, HasDerivAt f (f' θ) θ := fun θ => by
    have h1 := (hasDerivAt_iteratedFDeriv_ray hg_cd 0 v (θ * u)).comp θ ((hasDerivAt_id' θ).mul_const u)
    have hfun : ((fun r : ℝ => iteratedFDeriv ℝ 0 g (r • v) (fun _ => v)) ∘ fun y => y * u) = f := by
      ext r; simp [f, iteratedFDeriv_zero_apply]
    rw [hfun] at h1
    refine h1.congr_deriv ?_
    dsimp only [f']; ring
  have hf'_cont : Continuous f' := by
    have h1 : Continuous (fun θ : ℝ => iteratedFDeriv ℝ 1 g ((θ * u) • v) (fun _ => v)) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => V n) ℝ (fun _ => v)).continuous.comp
        ((hg_cd.continuous_iteratedFDeriv (m := 1) (by simp)).comp
          ((continuous_id.mul continuous_const).smul continuous_const))
    exact continuous_const.mul h1
  have hftc : (∫ θ in (0 : ℝ)..1, f' θ) = f 1 - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hf_d θ) (hf'_cont.intervalIntegrable 0 1)
  have hpull : u * gradPhiScaledDeriv φ 0 u v j = ∫ θ in (0 : ℝ)..1, f' θ := by
    unfold gradPhiScaledDeriv
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    dsimp only [f', g]; ring
  rw [hpull, hftc]
  simp [f, hg0, g]

/-- Smoothness of `fun x => gradient φ x j` and uniform derivative norm bound from `φ`. -/
theorem contDiff_gradient_coord {φ : V n → ℝ} (hφ : ContDiff ℝ ∞ φ) (j : Fin n) :
    ContDiff ℝ ∞ (fun x => gradient φ x j) :=
  (EuclideanSpace.proj j).contDiff.comp
    ((InnerProductSpace.toDual ℝ (V n)).symm.toContinuousLinearEquiv.contDiff.comp
      (hφ.fderiv_right (by simp)))

theorem norm_iteratedFDeriv_gradient_coord_le {φ : V n → ℝ} (hφ : ContDiff ℝ ∞ φ) (j : Fin n)
    (m : ℕ) (x : V n) :
    ‖iteratedFDeriv ℝ m (fun z => gradient φ z j) x‖ ≤ ‖iteratedFDeriv ℝ (m + 1) φ x‖ := by
  -- Express `fun z => gradient φ z j` as `fun z => fderiv ℝ φ z (axis j)`
  have heq : (fun z => gradient φ z j) = fun z => fderiv ℝ φ z (axis j) := by
    ext z
    rw [← inner_gradient_left, axis, EuclideanSpace.inner_single_right]; simp
  rw [heq]
  -- Prove by induction on m that iteratedFDeriv m (fun z => fderiv φ z (axis j)) x v =
  --   iteratedFDeriv (m + 1) φ x (Fin.snoc v (axis j))
  have hrel : ∀ (k : ℕ) (z : V n) (v : Fin k → V n),
      iteratedFDeriv ℝ k (fun w => fderiv ℝ φ w (axis j)) z v =
        iteratedFDeriv ℝ (k + 1) φ z (Fin.snoc v (axis j)) := by
    intro k
    induction k with
    | zero =>
      intro z v
      rw [iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply]
      congr 1
    | succ k ih =>
      intro z v
      -- Let L map M : Multilinear (Fin (k+1)) to (v' ↦ M (Fin.snoc v' (axis j)))
      let L : ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => V n) ℝ →L[ℝ]
          ContinuousMultilinearMap ℝ (fun _ : Fin k => V n) ℝ :=
        LinearMap.mkContinuous
          { toFun := fun M =>
              { toFun := fun w => M (Fin.snoc w (axis j))
                map_update_add' := fun w i a b => by
                  have hsn : Fin.snoc (α := fun _ => V n) (Function.update w i (a + b)) (axis j) =
                      Function.update (Fin.snoc (α := fun _ => V n) w (axis j)) i.castSucc (a + b) := by
                    ext t; refine Fin.lastCases ?_ (fun r => ?_) t
                    · simp [Fin.snoc_last, Function.update_of_ne (Fin.castSucc_ne_last i).symm]
                    · by_cases hr : r = i <;> simp [Fin.snoc_castSucc, hr]
                  have hsn_a : Fin.snoc (α := fun _ => V n) (Function.update w i a) (axis j) =
                      Function.update (Fin.snoc (α := fun _ => V n) w (axis j)) i.castSucc a := by
                    ext t; refine Fin.lastCases ?_ (fun r => ?_) t
                    · simp [Fin.snoc_last, Function.update_of_ne (Fin.castSucc_ne_last i).symm]
                    · by_cases hr : r = i <;> simp [Fin.snoc_castSucc, hr]
                  have hsn_b : Fin.snoc (α := fun _ => V n) (Function.update w i b) (axis j) =
                      Function.update (Fin.snoc (α := fun _ => V n) w (axis j)) i.castSucc b := by
                    ext t; refine Fin.lastCases ?_ (fun r => ?_) t
                    · simp [Fin.snoc_last, Function.update_of_ne (Fin.castSucc_ne_last i).symm]
                    · by_cases hr : r = i <;> simp [Fin.snoc_castSucc, hr]
                  rw [hsn, hsn_a, hsn_b, M.map_update_add]
                map_update_smul' := fun w i c a => by
                  have hsn : Fin.snoc (α := fun _ => V n) (Function.update w i (c • a)) (axis j) =
                      Function.update (Fin.snoc (α := fun _ => V n) w (axis j)) i.castSucc (c • a) := by
                    ext t; refine Fin.lastCases ?_ (fun r => ?_) t
                    · simp [Fin.snoc_last, Function.update_of_ne (Fin.castSucc_ne_last i).symm]
                    · by_cases hr : r = i <;> simp [Fin.snoc_castSucc, hr]
                  have hsn_a : Fin.snoc (α := fun _ => V n) (Function.update w i a) (axis j) =
                      Function.update (Fin.snoc (α := fun _ => V n) w (axis j)) i.castSucc a := by
                    ext t; refine Fin.lastCases ?_ (fun r => ?_) t
                    · simp [Fin.snoc_last, Function.update_of_ne (Fin.castSucc_ne_last i).symm]
                    · by_cases hr : r = i <;> simp [Fin.snoc_castSucc, hr]
                  rw [hsn, hsn_a, M.map_update_smul]; rfl
                cont := M.cont.comp (continuous_pi fun t => by
                  refine Fin.lastCases ?_ (fun r => ?_) t
                  · simp only [Fin.snoc_last]; exact continuous_const
                  · simp only [Fin.snoc_castSucc]; exact continuous_apply r) }
            map_add' := fun M₁ M₂ => by ext w; rfl
            map_smul' := fun c M => by ext w; rfl }
          1 (fun M => by
            rw [one_mul]
            refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg M) fun w => ?_
            change ‖M (Fin.snoc w (axis j))‖ ≤ ‖M‖ * ∏ i, ‖w i‖
            refine (M.le_opNorm _).trans_eq ?_
            congr 1
            rw [Fin.prod_univ_castSucc]
            simp [Fin.snoc_last, Fin.snoc_castSucc, axis])
      have hfun_eq : iteratedFDeriv ℝ k (fun w => fderiv ℝ φ w (axis j)) =
          fun w => L (iteratedFDeriv ℝ (k + 1) φ w) := by
        ext w u; exact ih w u
      have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ (k + 1) φ) z :=
        hφ.differentiable_iteratedFDeriv (m := k + 1) (by
          norm_cast; exact ENat.natCast_lt_top (k + 1)) z
      rw [iteratedFDeriv_succ_apply_left, hfun_eq]
      change fderiv ℝ (L ∘ iteratedFDeriv ℝ (k + 1) φ) z (v 0) (Fin.tail v) = _
      rw [(L.hasFDerivAt.comp z hd.hasFDerivAt).fderiv]
      rw [ContinuousLinearMap.comp_apply]
      change fderiv ℝ (iteratedFDeriv ℝ (k + 1) φ) z (v 0) (Fin.snoc (Fin.tail v) (axis j)) = _
      rw [iteratedFDeriv_succ_apply_left]
      have hcons : Fin.snoc (α := fun _ => V n) (Fin.tail v) (axis j) =
          Fin.tail (Fin.snoc (α := fun _ => V n) v (axis j)) := by
        ext t
        refine Fin.lastCases ?_ (fun r => ?_) t
        · simp [Fin.tail, Fin.snoc_last]
        · simp [Fin.tail, ← Fin.castSucc_succ, Fin.snoc_castSucc]
      have hhead : v 0 = Fin.snoc (α := fun _ => V n) v (axis j) 0 := by
        rw [show (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc from rfl, Fin.snoc_castSucc]
      rw [hcons, hhead]
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => ?_
  rw [hrel m x v]
  refine ((iteratedFDeriv ℝ (m + 1) φ x).le_opNorm _).trans_eq ?_
  congr 1
  rw [Fin.prod_univ_castSucc]
  simp [Fin.snoc_last, Fin.snoc_castSucc, axis]

/-- Exact `u`-derivative of `phiScaledDeriv φ k u v` is `phiScaledDeriv φ (k + 1) u v`. -/
theorem hasDerivAt_phiScaledDeriv {φ : V n → ℝ} (hφ : ContDiff ℝ ∞ φ) (k : ℕ) (u : ℝ) (v : V n) :
    HasDerivAt (fun r : ℝ => phiScaledDeriv φ k r v) (phiScaledDeriv φ (k + 1) u v) u := by
  let F : ℝ → ℝ → ℝ := fun r θ => (1 - θ) * θ ^ k * iteratedFDeriv ℝ (k + 2) φ ((θ * r) • v) (fun _ => v)
  let F' : ℝ → ℝ → ℝ := fun r θ => (1 - θ) * θ ^ (k + 1) * iteratedFDeriv ℝ (k + 3) φ ((θ * r) • v) (fun _ => v)
  have hF_d : ∀ r θ : ℝ, HasDerivAt (fun s => F s θ) (F' r θ) r := fun r θ => by
    have h1 := (hasDerivAt_iteratedFDeriv_ray hφ (k + 2) v (θ * r)).comp r
      ((hasDerivAt_id' r).const_mul θ)
    have h2 := h1.const_mul ((1 - θ) * θ ^ k)
    refine h2.congr_deriv ?_
    dsimp only [F']; ring
  -- Compactness bound on F' for r ∈ [u - 1, u + 1], θ ∈ [0, 1]
  have hF'_cont : Continuous (fun p : ℝ × ℝ => F' p.1 p.2) := by
    have h1 : Continuous (fun p : ℝ × ℝ => iteratedFDeriv ℝ (k + 3) φ ((p.2 * p.1) • v) (fun _ => v)) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (k + 3) => V n) ℝ (fun _ => v)).continuous.comp
        ((hφ.continuous_iteratedFDeriv (m := k + 3) (by simp)).comp
          ((continuous_snd.mul continuous_fst).smul continuous_const))
    exact (((continuous_const.sub continuous_snd).mul (continuous_snd.pow (k + 1))).mul h1)
  have hF_cont : ∀ r, Continuous (F r) := fun r => by
    have h1 : Continuous (fun θ : ℝ => iteratedFDeriv ℝ (k + 2) φ ((θ * r) • v) (fun _ => v)) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (k + 2) => V n) ℝ (fun _ => v)).continuous.comp
        ((hφ.continuous_iteratedFDeriv (m := k + 2) (by simp)).comp
          ((continuous_id.mul continuous_const).smul continuous_const))
    exact (((continuous_const.sub continuous_id).mul (continuous_id.pow k)).mul h1)
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := u - 1) (b := u + 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
    hF'_cont.continuousOn
  have hleib := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (s := Ioo (u - 1) (u + 1)) (F := F) (F' := F') (x₀ := u) (a := (0 : ℝ)) (b := 1)
    (bound := fun _ => max M 0)
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun r => (hF_cont r).aestronglyMeasurable)
    ((hF_cont u).intervalIntegrable 0 1)
    ((hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun θ hθ => fun r hr => by
      have hθ_icc : θ ∈ Icc (0 : ℝ) 1 := by
        rw [uIoc_of_le zero_le_one] at hθ; exact ⟨hθ.1.le, hθ.2⟩
      exact (hM (r, θ) ⟨⟨hr.1.le, hr.2.le⟩, hθ_icc⟩).trans (le_max_left _ _))
    (intervalIntegrable_const)
    (Eventually.of_forall fun θ _ => fun r _ => hF_d r θ)
  exact hleib.2

/-- Exact `u`-derivative of `gradPhiScaledDeriv φ k u v j` is `gradPhiScaledDeriv φ (k + 1) u v j`. -/
theorem hasDerivAt_gradPhiScaledDeriv {φ : V n → ℝ} (hφ : ContDiff ℝ ∞ φ) (k : ℕ) (u : ℝ)
    (v : V n) (j : Fin n) :
    HasDerivAt (fun r : ℝ => gradPhiScaledDeriv φ k r v j)
      (gradPhiScaledDeriv φ (k + 1) u v j) u := by
  let g : V n → ℝ := fun x => gradient φ x j
  have hg_cd : ContDiff ℝ ∞ g := contDiff_gradient_coord hφ j
  let F : ℝ → ℝ → ℝ := fun r θ => θ ^ k * iteratedFDeriv ℝ (k + 1) g ((θ * r) • v) (fun _ => v)
  let F' : ℝ → ℝ → ℝ := fun r θ => θ ^ (k + 1) * iteratedFDeriv ℝ (k + 2) g ((θ * r) • v) (fun _ => v)
  have hF_d : ∀ r θ : ℝ, HasDerivAt (fun s => F s θ) (F' r θ) r := fun r θ => by
    have h1 := (hasDerivAt_iteratedFDeriv_ray hg_cd (k + 1) v (θ * r)).comp r
      ((hasDerivAt_id' r).const_mul θ)
    have h2 := h1.const_mul (θ ^ k)
    refine h2.congr_deriv ?_
    dsimp only [F']; ring
  have hF'_cont : Continuous (fun p : ℝ × ℝ => F' p.1 p.2) := by
    have h1 : Continuous (fun p : ℝ × ℝ => iteratedFDeriv ℝ (k + 2) g ((p.2 * p.1) • v) (fun _ => v)) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (k + 2) => V n) ℝ (fun _ => v)).continuous.comp
        ((hg_cd.continuous_iteratedFDeriv (m := k + 2) (by simp)).comp
          ((continuous_snd.mul continuous_fst).smul continuous_const))
    exact (continuous_snd.pow (k + 1)).mul h1
  have hF_cont : ∀ r, Continuous (F r) := fun r => by
    have h1 : Continuous (fun θ : ℝ => iteratedFDeriv ℝ (k + 1) g ((θ * r) • v) (fun _ => v)) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (k + 1) => V n) ℝ (fun _ => v)).continuous.comp
        ((hg_cd.continuous_iteratedFDeriv (m := k + 1) (by simp)).comp
          ((continuous_id.mul continuous_const).smul continuous_const))
    exact (continuous_id.pow k).mul h1
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := u - 1) (b := u + 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
    hF'_cont.continuousOn
  have hleib := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (s := Ioo (u - 1) (u + 1)) (F := F) (F' := F') (x₀ := u) (a := (0 : ℝ)) (b := 1)
    (bound := fun _ => max M 0)
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun r => (hF_cont r).aestronglyMeasurable)
    ((hF_cont u).intervalIntegrable 0 1)
    ((hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun θ hθ => fun r hr => by
      have hθ_icc : θ ∈ Icc (0 : ℝ) 1 := by
        rw [uIoc_of_le zero_le_one] at hθ; exact ⟨hθ.1.le, hθ.2⟩
      exact (hM (r, θ) ⟨⟨hr.1.le, hr.2.le⟩, hθ_icc⟩).trans (le_max_left _ _))
    (intervalIntegrable_const)
    (Eventually.of_forall fun θ _ => fun r _ => hF_d r θ)
  exact hleib.2

/-- Exact value of `phiScaledDeriv φ k` at `u = 0` (homogeneous polynomial of degree `k + 2`). -/
theorem phiScaledDeriv_zero (φ : V n → ℝ) (k : ℕ) (v : V n) :
    phiScaledDeriv φ k 0 v =
      (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) * iteratedFDeriv ℝ (k + 2) φ 0 (fun _ => v) := by
  unfold phiScaledDeriv
  simp only [mul_zero, zero_smul]
  rw [intervalIntegral.integral_mul_const]
  congr 1
  have h1 : (∫ θ in (0 : ℝ)..1, (1 - θ) * θ ^ k) =
      (∫ θ in (0 : ℝ)..1, θ ^ k) - ∫ θ in (0 : ℝ)..1, θ ^ (k + 1) := by
    rw [← intervalIntegral.integral_sub ((continuous_pow k).intervalIntegrable 0 1)
      ((continuous_pow (k + 1)).intervalIntegrable 0 1)]
    refine intervalIntegral.integral_congr fun θ _ => ?_; ring
  rw [h1, integral_pow, integral_pow]
  have h1p : (k : ℝ) + 1 ≠ 0 := by positivity
  have h2p : (k : ℝ) + 2 ≠ 0 := by positivity
  simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
  push_cast
  field_simp [h1p, h2p]
  ring

/-- Exact value of `gradPhiScaledDeriv φ k` at `u = 0` (homogeneous polynomial of degree `k + 1`). -/
theorem gradPhiScaledDeriv_zero (φ : V n → ℝ) (k : ℕ) (v : V n) (j : Fin n) :
    gradPhiScaledDeriv φ k 0 v j =
      (1 / ((k : ℝ) + 1)) * iteratedFDeriv ℝ (k + 1) (fun x => gradient φ x j) 0 (fun _ => v) := by
  unfold gradPhiScaledDeriv
  simp only [mul_zero, zero_smul]
  rw [intervalIntegral.integral_mul_const, integral_pow]
  simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]

/-- Uniform polynomial bound on `phiScaledDeriv φ k u v` for all `u : ℝ` and `v : V n`. -/
theorem abs_phiScaledDeriv_le {φ : V n → ℝ} {B : ℕ → ℝ} (_hB_nn : ∀ m, 0 ≤ B m)
    (hB : ∀ m x, ‖iteratedFDeriv ℝ m φ x‖ ≤ B m) (k : ℕ) (u : ℝ) (v : V n) :
    |phiScaledDeriv φ k u v| ≤ B (k + 2) * ‖v‖ ^ (k + 2) := by
  unfold phiScaledDeriv
  have hbound : ∀ θ ∈ Ioc (0 : ℝ) 1,
      ‖(1 - θ) * θ ^ k * iteratedFDeriv ℝ (k + 2) φ ((θ * u) • v) (fun _ => v)‖ ≤
        B (k + 2) * ‖v‖ ^ (k + 2) := fun θ hθ => by
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr hθ.2),
      Real.norm_of_nonneg (pow_nonneg hθ.1.le k)]
    have hw : (1 - θ) * θ ^ k ≤ 1 := by
      have h1 : 1 - θ ≤ 1 := by linarith [hθ.1]
      have h2 : θ ^ k ≤ 1 := pow_le_one₀ hθ.1.le hθ.2
      nlinarith [sub_nonneg.mpr hθ.2, pow_nonneg hθ.1.le k]
    have hD : ‖iteratedFDeriv ℝ (k + 2) φ ((θ * u) • v) (fun _ => v)‖ ≤ B (k + 2) * ‖v‖ ^ (k + 2) := by
      refine ((iteratedFDeriv ℝ (k + 2) φ ((θ * u) • v)).le_opNorm _).trans ?_
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_right (hB (k + 2) _) (pow_nonneg (norm_nonneg v) _)
    calc (1 - θ) * θ ^ k * ‖iteratedFDeriv ℝ (k + 2) φ ((θ * u) • v) (fun _ => v)‖
        ≤ 1 * (B (k + 2) * ‖v‖ ^ (k + 2)) :=
          mul_le_mul hw hD (norm_nonneg _) zero_le_one
      _ = B (k + 2) * ‖v‖ ^ (k + 2) := one_mul _
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := B (k + 2) * ‖v‖ ^ (k + 2)) (by
      intro θ hθ; rw [uIoc_of_le zero_le_one] at hθ; exact hbound θ hθ)
  simpa [Real.norm_eq_abs] using h1

/-- Uniform polynomial bound on `gradPhiScaledDeriv φ k u v j` for all `u : ℝ`, `v : V n`, `j`. -/
theorem abs_gradPhiScaledDeriv_le {φ : V n → ℝ} (hφ : ContDiff ℝ ∞ φ) {B : ℕ → ℝ}
    (_hB_nn : ∀ m, 0 ≤ B m) (hB : ∀ m x, ‖iteratedFDeriv ℝ m φ x‖ ≤ B m)
    (k : ℕ) (u : ℝ) (v : V n) (j : Fin n) :
    |gradPhiScaledDeriv φ k u v j| ≤ B (k + 2) * ‖v‖ ^ (k + 1) := by
  unfold gradPhiScaledDeriv
  have hbound : ∀ θ ∈ Ioc (0 : ℝ) 1,
      ‖θ ^ k * iteratedFDeriv ℝ (k + 1) (fun x => gradient φ x j) ((θ * u) • v) (fun _ => v)‖ ≤
        B (k + 2) * ‖v‖ ^ (k + 1) := fun θ hθ => by
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hθ.1.le k)]
    have hw : θ ^ k ≤ 1 := pow_le_one₀ hθ.1.le hθ.2
    have hD : ‖iteratedFDeriv ℝ (k + 1) (fun x => gradient φ x j) ((θ * u) • v) (fun _ => v)‖ ≤
        B (k + 2) * ‖v‖ ^ (k + 1) := by
      refine ((iteratedFDeriv ℝ (k + 1) (fun x => gradient φ x j) ((θ * u) • v)).le_opNorm _).trans ?_
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_right
        ((norm_iteratedFDeriv_gradient_coord_le hφ j (k + 1) _).trans (hB (k + 2) _))
        (pow_nonneg (norm_nonneg v) _)
    calc θ ^ k * ‖iteratedFDeriv ℝ (k + 1) (fun x => gradient φ x j) ((θ * u) • v) (fun _ => v)‖
        ≤ 1 * (B (k + 2) * ‖v‖ ^ (k + 1)) := mul_le_mul hw hD (norm_nonneg _) zero_le_one
      _ = B (k + 2) * ‖v‖ ^ (k + 1) := one_mul _
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := B (k + 2) * ‖v‖ ^ (k + 1)) (by
      intro θ hθ; rw [uIoc_of_le zero_le_one] at hθ; exact hbound θ hθ)
  simpa [Real.norm_eq_abs] using h1

/-! ## Section 2: Reflection `J`, linear substitution `A_p`, and `Z_{p,u}` lower bound -/

/-- Orthogonal reflection across the tangent hyperplane `x_last = 0`: flips ONLY the last coordinate. -/
def reflectLast (n : ℕ) : V (n + 1) ≃ₗᵢ[ℝ] V (n + 1) where
  toFun x := WithLp.toLp 2 fun k => if k = Fin.last n then -x k else x k
  invFun x := WithLp.toLp 2 fun k => if k = Fin.last n then -x k else x k
  map_add' x y := by
    ext k
    simp only [PiLp.add_apply]
    split_ifs <;> ring
  map_smul' c x := by
    ext k
    simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> ring
  left_inv x := by
    ext k
    change (if k = Fin.last n then -(if k = Fin.last n then -x k else x k) else (if k = Fin.last n then -x k else x k)) = x k
    split_ifs <;> simp
  right_inv x := by
    ext k
    change (if k = Fin.last n then -(if k = Fin.last n then -x k else x k) else (if k = Fin.last n then -x k else x k)) = x k
    split_ifs <;> simp
  norm_map' x := by
    change ‖(WithLp.toLp 2 fun k => if k = Fin.last n then -x k else x k : V (n + 1))‖ = ‖x‖
    have hsq : ‖(WithLp.toLp 2 fun k => if k = Fin.last n then -x k else x k : V (n + 1))‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun k _ => ?_
      change ‖if k = Fin.last n then -x k else x k‖ ^ 2 = ‖x k‖ ^ 2
      split_ifs <;> simp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

@[simp]
theorem reflectLast_apply_last (x : V (n + 1)) : reflectLast n x (Fin.last n) = -x (Fin.last n) := by
  simp [reflectLast]

@[simp]
theorem reflectLast_apply_castSucc (x : V (n + 1)) (j : Fin n) :
    reflectLast n x j.castSucc = x j.castSucc := by
  simp [reflectLast, Fin.castSucc_ne_last j]

@[simp]
theorem reflectLast_symm : (reflectLast n).symm = reflectLast n := by
  ext x k; rfl

theorem reflectLast_invol (x : V (n + 1)) : reflectLast n (reflectLast n x) = x :=
  (reflectLast n).left_inv x

/-- Composition with `reflectLast n` preserves `schwartzL2 k` with factor `(1 + (n + 1))^k`! -/
theorem schwartzL2_reflectLast (k : ℕ) (F : 𝓢(V (n + 1), ℂ)) :
    schwartzL2 k (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (reflectLast n).toContinuousLinearEquiv F) ≤
      (1 + (n + 1 : ℝ)) ^ k * schwartzL2 k F := by
  have h := schwartzL2_compCLE (reflectLast n).toContinuousLinearEquiv k F
  have hdet_sq : (LinearMap.det ((reflectLast n).toContinuousLinearEquiv.toLinearEquiv : V (n + 1) →ₗ[ℝ] V (n + 1))) ^ 2 = 1 := by
    rw [sq, ← map_mul]
    have hid : ((reflectLast n).toContinuousLinearEquiv.toLinearEquiv : V (n + 1) →ₗ[ℝ] V (n + 1)) *
        ((reflectLast n).toContinuousLinearEquiv.toLinearEquiv : V (n + 1) →ₗ[ℝ] V (n + 1)) = 1 :=
      LinearMap.ext fun x => reflectLast_invol x
    rw [hid, map_one]
  have habs_det : |LinearMap.det ((reflectLast n).toContinuousLinearEquiv.toLinearEquiv : V (n + 1) →ₗ[ℝ] V (n + 1))| = 1 := by
    have hsq1 : |LinearMap.det ((reflectLast n).toContinuousLinearEquiv.toLinearEquiv : V (n + 1) →ₗ[ℝ] V (n + 1))| ^ 2 = 1 := by
      rw [sq_abs]; exact hdet_sq
    exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by simpa using hsq1)
  have hdet_inv : Real.sqrt |(LinearMap.det ((reflectLast n).toContinuousLinearEquiv.toLinearEquiv : V (n + 1) →ₗ[ℝ] V (n + 1)))⁻¹| = 1 := by
    rw [abs_inv, habs_det, inv_one, Real.sqrt_one]
  have hR : max ‖((reflectLast n).toContinuousLinearEquiv : V (n + 1) →L[ℝ] V (n + 1))‖
      ‖((reflectLast n).toContinuousLinearEquiv.symm : V (n + 1) →L[ℝ] V (n + 1))‖ ≤ 1 := by
    refine max_le ?_ ?_
    · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
        rw [one_mul]; exact ((reflectLast n).norm_map x).le
    · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
        rw [one_mul]; exact ((reflectLast n).symm.norm_map x).le
  refine h.trans ?_
  rw [hdet_inv, one_mul]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ k) (schwartzL2_nonneg k F)
  push_cast; nlinarith

/-- Linear substitution `A_p(v, w) = (v, 0) - 2 w p` on `V (n + 1)` (identifying `(v, w)` with `insertV (Fin.last n) v w`). -/
def linSub (p : V (n + 1)) (v : V n) (w : ℝ) : V (n + 1) :=
  insertV (Fin.last n) v 0 - (2 * w) • p

/-- Exact inverse coordinates `vOfZ p Z` and `wOfZ p Z` for `Z = A_p(v, w)`. -/
def wOfZ (p : V (n + 1)) (Z : V (n + 1)) : ℝ :=
  -(Z (Fin.last n) / (2 * p (Fin.last n)))

def vOfZ (p : V (n + 1)) (Z : V (n + 1)) : V n :=
  projV (Fin.last n) Z - (Z (Fin.last n) / p (Fin.last n)) • projV (Fin.last n) p

theorem wOfZ_linSub {p : V (n + 1)} (hp : p (Fin.last n) ≠ 0) (v : V n) (w : ℝ) :
    wOfZ p (linSub p v w) = w := by
  unfold wOfZ linSub
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, insertV_apply_self, zero_sub]
  field_simp [hp]

theorem vOfZ_linSub {p : V (n + 1)} (hp : p (Fin.last n) ≠ 0) (v : V n) (w : ℝ) :
    vOfZ p (linSub p v w) = v := by
  unfold vOfZ linSub
  ext j
  have hsuc : (Fin.last n).succAbove j = j.castSucc := congrFun Fin.succAbove_last j
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, projV, hsuc, insertV_apply_self, zero_sub]
  have hins : insertV (Fin.last n) v 0 j.castSucc = v j := by
    rw [← hsuc, insertV_apply_succAbove]
  rw [hins]
  field_simp [hp]
  ring

/-- Key reflection conjugacy: `A_{J p}(v, w) = J (A_p(v, w))`! -/
theorem linSub_reflectLast (p : V (n + 1)) (v : V n) (w : ℝ) :
    linSub (reflectLast n p) v w = reflectLast n (linSub p v w) := by
  unfold linSub
  ext k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · simp [insertV_apply_self]
  · rw [PiLp.sub_apply, PiLp.smul_apply, reflectLast_apply_castSucc, reflectLast_apply_castSucc,
      PiLp.sub_apply, PiLp.smul_apply]

/-- Scaled evaluation point `Z_{p, u}(v, w) = (v, u φ_u(v)) - 2 w p`. -/
def Zpu (φ : V n → ℝ) (p : V (n + 1)) (u : ℝ) (v : V n) (w : ℝ) : V (n + 1) :=
  insertV (Fin.last n) v (u * phiScaled φ u v) - (2 * w) • p

theorem Zpu_zero (φ : V n → ℝ) (p : V (n + 1)) (v : V n) (w : ℝ) :
    Zpu φ p 0 v w = linSub p v w := by
  simp [Zpu, linSub]

/-- Uniform coercive lower bound `‖Z_{p, u}(v, w)‖ ≥ (α / 20) * (‖v‖ + |w|)` (eq:Zlower in Section 11.3)! -/
theorem norm_Zpu_ge {φ : V n → ℝ} {B : ℕ → ℝ} (hB_nn : ∀ m, 0 ≤ B m)
    (hB : ∀ m x, ‖iteratedFDeriv ℝ m φ x‖ ≤ B m)
    {p : V (n + 1)} {α u b_star : ℝ}
    (hp_le : ‖p‖ ≤ 2) (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (hp_last : α / 2 ≤ |p (Fin.last n)|)
    (hu : 0 ≤ u) (v : V n) (w : ℝ)
    (huw : u * |w| ≤ b_star) (hb_small : 100 * B 2 * b_star ≤ α / 4) :
    (α / 20) * (‖v‖ + |w|) ≤ ‖Zpu φ p u v w‖ := by
  by_cases hv : 10 * |w| ≤ ‖v‖
  · -- Tangential part dominates: ‖v - 2 w p'‖ ≥ ‖v‖ - 4|w| ≥ (6/10) ‖v‖ ≥ (3/11)(‖v‖ + |w|)
    have htan_le : ‖projV (Fin.last n) (Zpu φ p u v w)‖ ≤ ‖Zpu φ p u v w‖ :=
      norm_projLastCLM_le n (Zpu φ p u v w)
    have htan_eq : projV (Fin.last n) (Zpu φ p u v w) = v - (2 * w) • projV (Fin.last n) p := by
      ext j
      simp only [projV, Zpu, PiLp.sub_apply, PiLp.smul_apply, insertV_apply_succAbove]
    have hp'_le : ‖projV (Fin.last n) p‖ ≤ 2 := (norm_projLastCLM_le n p).trans hp_le
    have h2wp : ‖(2 * w) • projV (Fin.last n) p‖ ≤ 4 * |w| := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [abs_nonneg w, norm_nonneg (projV (Fin.last n) p)]
    have hsub : ‖v‖ - 4 * |w| ≤ ‖v - (2 * w) • projV (Fin.last n) p‖ := by
      linarith [norm_sub_norm_le v ((2 * w) • projV (Fin.last n) p)]
    rw [← htan_eq] at hsub
    nlinarith [abs_nonneg w, norm_nonneg v]
  · -- Normal part dominates: ‖v‖ < 10 |w| so |u φ_u(v)| ≤ 100 B₂ (u |w|) |w| ≤ (α/4) |w| while |2 w p_last| ≥ α |w|
    push Not at hv
    have hlast_le : |Zpu φ p u v w (Fin.last n)| ≤ ‖Zpu φ p u v w‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Zpu φ p u v w) (Fin.last n)
    have hlast_eq : Zpu φ p u v w (Fin.last n) = u * phiScaled φ u v - 2 * w * p (Fin.last n) := by
      simp [Zpu, insertV_apply_self]
    have hphi_le : |phiScaled φ u v| ≤ B 2 * ‖v‖ ^ 2 := abs_phiScaledDeriv_le hB_nn hB 0 u v
    have huphi : |u * phiScaled φ u v| ≤ (α / 4) * |w| := by
      rw [abs_mul, abs_of_nonneg hu]
      have hv_sq : ‖v‖ ^ 2 ≤ 100 * |w| ^ 2 := by nlinarith [norm_nonneg v, abs_nonneg w]
      calc u * |phiScaled φ u v|
          ≤ u * (B 2 * (100 * |w| ^ 2)) := mul_le_mul_of_nonneg_left
            (hphi_le.trans (mul_le_mul_of_nonneg_left hv_sq (hB_nn 2))) hu
        _ = (100 * B 2 * (u * |w|)) * |w| := by ring
        _ ≤ (100 * B 2 * b_star) * |w| := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left huw (mul_nonneg (by positivity) (hB_nn 2))) (abs_nonneg w)
        _ ≤ (α / 4) * |w| := mul_le_mul_of_nonneg_right hb_small (abs_nonneg w)
    have h2w_ge : α * |w| ≤ |2 * w * p (Fin.last n)| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [abs_nonneg w]
    have hdiff : |2 * w * p (Fin.last n)| - |u * phiScaled φ u v| ≤
        |u * phiScaled φ u v - 2 * w * p (Fin.last n)| := by
      have := abs_sub_abs_le_abs_sub (2 * w * p (Fin.last n)) (u * phiScaled φ u v)
      rwa [abs_sub_comm] at this
    rw [← hlast_eq] at hdiff
    nlinarith [abs_nonneg w, norm_nonneg v]

/-! ## Section 3: Symbolic 3-term `u`-derivative algebra (`SymCoeff`, `DiffOp`, `SymExpr`) -/

/-- Symbolic coefficient algebra closed under `∂_u` (evaluated at `(u, v, w)`). -/
inductive SymCoeff (n : ℕ) where
  | const : ℂ → SymCoeff n
  | varU : SymCoeff n
  | varW : SymCoeff n
  | phiD : ℕ → SymCoeff n
  | gradPhiD : ℕ → Fin n → SymCoeff n
  | add : SymCoeff n → SymCoeff n → SymCoeff n
  | mul : SymCoeff n → SymCoeff n → SymCoeff n

/-- Symbolic differential operator on `𝓢(V (n + 1), ℂ)` closed under `i Δ` and `∂_j`. -/
inductive DiffOp (n : ℕ) where
  | id : DiffOp n
  | lapI : DiffOp n → DiffOp n
  | deriv : Fin (n + 1) → DiffOp n → DiffOp n

/-- A symbolic reflection expression is a finite sum (list) of `(coefficient, diffOp)` terms. -/
abbrev SymExpr (n : ℕ) := List (SymCoeff n × DiffOp n)

/-- Degree (maximum polynomial degree in `(v, w)` at `u = 0`) of a `SymCoeff`. -/
def SymCoeff.deg : SymCoeff n → ℕ
  | .const _ => 0
  | .varU => 0
  | .varW => 1
  | .phiD k => k + 2
  | .gradPhiD k _ => k + 1
  | .add a b => max a.deg b.deg
  | .mul a b => a.deg + b.deg

/-- Derivative order of a `DiffOp`. -/
def DiffOp.deg : DiffOp n → ℕ
  | .id => 0
  | .lapI op => op.deg + 2
  | .deriv _ op => op.deg + 1

/-- Evaluate a `DiffOp` as a continuous linear operator on `𝓢(V (n + 1), ℂ)`. -/
def evalDiffOp : DiffOp n → (𝓢(V (n + 1), ℂ) →L[ℂ] 𝓢(V (n + 1), ℂ))
  | .id => ContinuousLinearMap.id ℂ _
  | .lapI op => ∑ i : Fin (n + 1),
      Complex.I • ((coordDeriv i).comp ((coordDeriv i).comp (evalDiffOp op)))
  | .deriv i op => (coordDeriv i).comp (evalDiffOp op)

theorem evalDiffOp_id (F : 𝓢(V (n + 1), ℂ)) : evalDiffOp .id F = F := rfl

theorem evalDiffOp_deriv (i : Fin (n + 1)) (op : DiffOp n) (F : 𝓢(V (n + 1), ℂ)) :
    evalDiffOp (.deriv i op) F = coordDeriv i (evalDiffOp op F) := rfl

theorem evalDiffOp_lapI_apply (op : DiffOp n) (F : 𝓢(V (n + 1), ℂ)) (Z : V (n + 1)) :
    evalDiffOp (.lapI op) F Z = Complex.I * lap (fun x => evalDiffOp op F x) Z := by
  rw [lap_eq_sum_partialAt ((evalDiffOp op F).smooth ⊤) Z, Finset.mul_sum, evalDiffOp, clm_sum_apply, sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [clm_smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul, coordDeriv_apply]
  have heq : (fun x => coordDeriv i (evalDiffOp op F) x) = partialAt i (evalDiffOp op F) :=
    funext fun x => coordDeriv_apply i (evalDiffOp op F) x
  exact congrArg (Complex.I * ·) (congrArg (fun g : V (n + 1) → ℂ => fderiv ℝ g Z (axis i)) heq)

/-- `freeEvol τ` commutes with `coordDeriv i` and `evalDiffOp op`! -/
theorem coordDeriv_freeEvol (τ : ℝ) (i : Fin (n + 1)) (F : 𝓢(V (n + 1), ℂ)) :
    coordDeriv i (freeEvol τ F) = freeEvol τ (coordDeriv i F) :=
  lineDerivOp_freeEvol τ (axis i) F

private theorem fourier_coordDeriv_freeEvol_apply (τ₀ : ℝ) (k : Fin (n + 1))
    (H : 𝓢(V (n + 1), ℂ)) (ξ : V (n + 1)) :
    𝓕 (coordDeriv k (freeEvol τ₀ H)) ξ =
      Complex.I * ((2 * Real.pi * ξ k : ℝ) : ℂ) * (freePhase τ₀ ξ * 𝓕 H ξ) := by
  have h1 := congrArg (fun S : 𝓢(V (n + 1), ℂ) => S ξ)
    (SchwartzMap.fourier_lineDerivOp_eq (freeEvol τ₀ H) (axis k))
  have htg : (fun x : V (n + 1) => inner ℝ x (axis k)).HasTemperateGrowth :=
    ((innerSL ℝ).flip (axis k)).hasTemperateGrowth
  change 𝓕 (LineDeriv.lineDerivOp (axis k) (freeEvol τ₀ H)) ξ = _
  rw [h1, smul_apply, SchwartzMap.smulLeftCLM_apply_apply htg,
    fourier_freeEvol_apply, smul_eq_mul, Complex.real_smul, axis, EuclideanSpace.inner_single_right]
  simp only [starRingEnd_apply, star_trivial]
  push_cast; ring

theorem evalDiffOp_freeEvol (τ : ℝ) (op : DiffOp n) (F : 𝓢(V (n + 1), ℂ)) :
    evalDiffOp op (freeEvol τ F) = freeEvol τ (evalDiffOp op F) := by
  induction op with
  | id => rfl
  | deriv i op ih =>
    rw [evalDiffOp_deriv, evalDiffOp_deriv, ih, coordDeriv_freeEvol]
  | lapI op ih =>
    rw [evalDiffOp, clm_sum_apply, clm_sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [clm_smul_apply, ContinuousLinearMap.comp_apply]
    rw [map_smul, ih, coordDeriv_freeEvol, coordDeriv_freeEvol]

/-- Seminorm bound for `evalDiffOp`: loses at most `op.deg` orders with factor `(n + 1)^op.deg`. -/
theorem schwartzL2_evalDiffOp (op : DiffOp n) (k : ℕ) (F : 𝓢(V (n + 1), ℂ)) :
    schwartzL2 k (evalDiffOp op F) ≤ ((n + 1 : ℝ)) ^ op.deg * schwartzL2 (k + op.deg) F := by
  induction op generalizing k with
  | id => simp [evalDiffOp, DiffOp.deg]
  | deriv i op ih =>
    rw [evalDiffOp_deriv, DiffOp.deg]
    calc schwartzL2 k (coordDeriv i (evalDiffOp op F))
        ≤ schwartzL2 (k + 1) (evalDiffOp op F) := schwartzL2_coordDeriv_le k i _
      _ ≤ ((n + 1 : ℝ)) ^ op.deg * schwartzL2 (k + 1 + op.deg) F := ih (k + 1)
      _ ≤ ((n + 1 : ℝ)) ^ (op.deg + 1) * schwartzL2 (k + (op.deg + 1)) F := by
          rw [show k + 1 + op.deg = k + (op.deg + 1) by omega, pow_succ]
          have h1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have hnn : 0 ≤ ((n + 1 : ℝ)) ^ op.deg * schwartzL2 (k + (op.deg + 1)) F :=
            mul_nonneg (by positivity) (schwartzL2_nonneg _ _)
          nlinarith
  | lapI op ih =>
    rw [DiffOp.deg, evalDiffOp, clm_sum_apply]
    refine (schwartzL2_finset_sum Finset.univ k _).trans ?_
    have hterm : ∀ i : Fin (n + 1),
        schwartzL2 k ((Complex.I • (coordDeriv i).comp ((coordDeriv i).comp (evalDiffOp op))) F) ≤
          ((n + 1 : ℝ)) ^ op.deg * schwartzL2 (k + (op.deg + 2)) F := fun i => by
      simp only [clm_smul_apply, ContinuousLinearMap.comp_apply]
      rw [schwartzL2_smul, Complex.norm_I, one_mul]
      calc schwartzL2 k (coordDeriv i (coordDeriv i (evalDiffOp op F)))
          ≤ schwartzL2 (k + 1) (coordDeriv i (evalDiffOp op F)) := schwartzL2_coordDeriv_le k i _
        _ ≤ schwartzL2 (k + 2) (evalDiffOp op F) := schwartzL2_coordDeriv_le (k + 1) i _
        _ ≤ ((n + 1 : ℝ)) ^ op.deg * schwartzL2 (k + 2 + op.deg) F := ih (k + 2)
        _ = ((n + 1 : ℝ)) ^ op.deg * schwartzL2 (k + (op.deg + 2)) F := by
            rw [show k + 2 + op.deg = k + (op.deg + 2) by omega]
    calc ∑ i : Fin (n + 1), schwartzL2 k ((Complex.I • (coordDeriv i).comp ((coordDeriv i).comp (evalDiffOp op))) F)
        ≤ ∑ _i : Fin (n + 1), (((n + 1 : ℝ)) ^ op.deg * schwartzL2 (k + (op.deg + 2)) F) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = ((n + 1 : ℝ)) * (((n + 1 : ℝ)) ^ op.deg * schwartzL2 (k + (op.deg + 2)) F) := by
          simp [Finset.sum_const, Finset.card_univ]
      _ ≤ ((n + 1 : ℝ)) ^ (op.deg + 2) * schwartzL2 (k + (op.deg + 2)) F := by
          rw [pow_succ, pow_succ]
          have h1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have hnn : 0 ≤ ((n + 1 : ℝ)) ^ op.deg * ((n + 1 : ℝ)) * schwartzL2 (k + (op.deg + 2)) F :=
            mul_nonneg (by positivity) (schwartzL2_nonneg _ _)
          nlinarith

/-- Evaluate a `SymCoeff` at `(φ, u, v, w)`. -/
def evalCoeff (φ : V n → ℝ) : SymCoeff n → ℝ → V n → ℝ → ℂ
  | .const c, _, _, _ => c
  | .varU, u, _, _ => (u : ℂ)
  | .varW, _, _, w => (w : ℂ)
  | .phiD k, u, v, _ => (phiScaledDeriv φ k u v : ℂ)
  | .gradPhiD k j, u, v, _ => (gradPhiScaledDeriv φ k u v j : ℂ)
  | .add a b, u, v, w => evalCoeff φ a u v w + evalCoeff φ b u v w
  | .mul a b, u, v, w => evalCoeff φ a u v w * evalCoeff φ b u v w

/-- Symbolic `u`-derivative on `SymCoeff`. -/
def SymCoeff.diffU : SymCoeff n → SymCoeff n
  | .const _ => .const 0
  | .varU => .const 1
  | .varW => .const 0
  | .phiD k => .phiD (k + 1)
  | .gradPhiD k j => .gradPhiD (k + 1) j
  | .add a b => .add a.diffU b.diffU
  | .mul a b => .add (.mul a.diffU b) (.mul a b.diffU)

theorem hasDerivAt_evalCoeff {φ : V n → ℝ} (hφ : ContDiff ℝ ∞ φ) (g : SymCoeff n)
    (u : ℝ) (v : V n) (w : ℝ) :
    HasDerivAt (fun r : ℝ => evalCoeff φ g r v w) (evalCoeff φ g.diffU u v w) u := by
  induction g with
  | const c => exact hasDerivAt_const u c
  | varU =>
    simpa [evalCoeff, SymCoeff.diffU] using (hasDerivAt_id' u).ofReal_comp
  | varW => exact hasDerivAt_const u (w : ℂ)
  | phiD k =>
    simpa [evalCoeff, SymCoeff.diffU] using (hasDerivAt_phiScaledDeriv hφ k u v).ofReal_comp
  | gradPhiD k j =>
    simpa [evalCoeff, SymCoeff.diffU] using (hasDerivAt_gradPhiScaledDeriv hφ k u v j).ofReal_comp
  | add a b iha ihb => exact iha.add ihb
  | mul a b iha ihb => exact iha.mul ihb

/-- Exact `u`-derivative of `r ↦ freeEvol (r * w) H (Zpu φ p r v w)` via Fourier inversion! -/
theorem hasDerivAt_freeEvol_Zpu {φ : V n → ℝ} (hφ : ContDiff ℝ ∞ φ) (p : V (n + 1))
    (H : 𝓢(V (n + 1), ℂ)) (u : ℝ) (v : V n) (w : ℝ) :
    HasDerivAt (fun r : ℝ => freeEvol (r * w) H (Zpu φ p r v w))
      ((w : ℂ) * freeEvol (u * w) (evalDiffOp (.lapI .id) H) (Zpu φ p u v w) +
        ((phiScaledDeriv φ 0 u v + u * phiScaledDeriv φ 1 u v : ℝ) : ℂ) *
          freeEvol (u * w) (coordDeriv (Fin.last n) H) (Zpu φ p u v w)) u := by
  -- Express via Fourier inversion: freeEvol (r * w) H (Zpu r) = ∫ ξ, exp(2π i ⟨ξ, Zpu r⟩) * freePhase (r * w) ξ * 𝓕 H ξ
  have hval : ∀ r : ℝ, freeEvol (r * w) H (Zpu φ p r v w) =
      ∫ ξ : V (n + 1), Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ (Zpu φ p r v w) : ℝ) : ℂ)) *
        (freePhase (r * w) ξ * 𝓕 H ξ) := fun r => by
    rw [freeEvol_apply, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [SchwartzMap.smulLeftCLM_apply_apply (freePhase_hasTemperateGrowth (r * w)), smul_eq_mul,
      Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    congr 2; push_cast; rw [real_inner_comm]; ring
  -- Derivative of r ↦ Zpu φ p r v w is c_u(r) • axis (Fin.last n)
  let cU : ℝ → ℝ := fun r => phiScaledDeriv φ 0 r v + r * phiScaledDeriv φ 1 r v
  have hZ_d : ∀ r : ℝ, HasDerivAt (fun s => Zpu φ p s v w) (cU r • axis (Fin.last n)) r := fun r => by
    have hprod : HasDerivAt (fun s => s * phiScaled φ s v) (cU r) r := by
      have h1 := (hasDerivAt_id' r).mul (hasDerivAt_phiScaledDeriv hφ 0 r v)
      refine h1.congr_deriv ?_
      simp only [cU, one_mul]
    have heq : (fun s => Zpu φ p s v w) =
        fun s => (insertV (Fin.last n) v 0 - (2 * w) • p) + (s * phiScaled φ s v) • axis (Fin.last n) := by
      ext s k
      rcases Fin.eq_self_or_eq_succAbove (Fin.last n) k with rfl | ⟨j, rfl⟩
      · simp [Zpu, axis, insertV_apply_self, EuclideanSpace.single]
        ring
      · rw [Zpu, PiLp.add_apply, PiLp.sub_apply, PiLp.sub_apply, insertV_apply_succAbove, insertV_apply_succAbove]
        simp [axis, EuclideanSpace.single]
    rw [heq]
    exact (hprod.smul_const (axis (Fin.last n))).const_add _
  have hcU_cont : Continuous cU := by
    have h0 : Continuous (fun r => phiScaledDeriv φ 0 r v) :=
      continuous_iff_continuousAt.mpr fun r => (hasDerivAt_phiScaledDeriv hφ 0 r v).continuousAt
    have h1 : Continuous (fun r => phiScaledDeriv φ 1 r v) :=
      continuous_iff_continuousAt.mpr fun r => (hasDerivAt_phiScaledDeriv hφ 1 r v).continuousAt
    exact h0.add (continuous_id.mul h1)
  obtain ⟨Mc, hMc⟩ := (isCompact_Icc (a := u - 1) (b := u + 1)).exists_bound_of_continuousOn hcU_cont.continuousOn
  let M : ℝ := max Mc 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  let K : ℝ → V (n + 1) → ℂ := fun r ξ =>
    Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ (Zpu φ p r v w) : ℝ) : ℂ)) *
      (freePhase (r * w) ξ * 𝓕 H ξ)
  let K' : ℝ → V (n + 1) → ℂ := fun r ξ =>
    Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ (Zpu φ p r v w) : ℝ) : ℂ)) *
      (((Complex.I * ((2 * Real.pi * cU r * ξ (Fin.last n) : ℝ) : ℂ) +
        (-4 * Real.pi ^ 2 * Complex.I * (w : ℂ) * (‖ξ‖ ^ 2 : ℂ))) * freePhase (r * w) ξ) * 𝓕 H ξ)
  have hK_d : ∀ ξ : V (n + 1), ∀ r : ℝ, HasDerivAt (fun s => K s ξ) (K' r ξ) r := fun ξ r => by
    have harg1 : HasDerivAt (fun s => Complex.I * ((2 * Real.pi * inner ℝ ξ (Zpu φ p s v w) : ℝ) : ℂ))
        (Complex.I * ((2 * Real.pi * cU r * ξ (Fin.last n) : ℝ) : ℂ)) r := by
      have hin : HasDerivAt (fun s => 2 * Real.pi * inner ℝ ξ (Zpu φ p s v w))
          (2 * Real.pi * inner ℝ ξ (cU r • axis (Fin.last n))) r :=
        ((innerSL ℝ ξ).hasFDerivAt.comp_hasDerivAt r (hZ_d r)).const_mul (2 * Real.pi)
      have h1 := hin.ofReal_comp.const_mul Complex.I
      refine h1.congr_deriv ?_
      simp only [inner_smul_right, axis, EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial]
      push_cast; ring
    have harg2 : HasDerivAt (fun s => freePhase (s * w) ξ)
        ((-4 * Real.pi ^ 2 * Complex.I * (w : ℂ) * (‖ξ‖ ^ 2 : ℂ)) * freePhase (r * w) ξ) r := by
      unfold freePhase
      have h1 : HasDerivAt (fun s : ℝ => -(4 * Real.pi ^ 2 * (s * w) * ‖ξ‖ ^ 2))
          (-(4 * Real.pi ^ 2 * w * ‖ξ‖ ^ 2)) r := by
        have := ((((hasDerivAt_id' r).mul_const w).const_mul (4 * Real.pi ^ 2)).mul_const (‖ξ‖ ^ 2)).neg
        refine this.congr_deriv ?_; ring
      have h2 := h1.ofReal_comp.const_mul Complex.I
      refine h2.cexp.congr_deriv ?_
      push_cast; ring
    have hprod := harg1.cexp.mul (harg2.mul_const (𝓕 H ξ))
    refine hprod.congr_deriv ?_
    dsimp only [K']; ring
  have hdom_int : Integrable (fun ξ : V (n + 1) =>
      (2 * Real.pi * M) * (‖ξ‖ ^ 1 * ‖𝓕 H ξ‖) + (4 * Real.pi ^ 2 * |w|) * (‖ξ‖ ^ 2 * ‖𝓕 H ξ‖)) volume :=
    (((𝓕 H).integrable_pow_mul volume 1).const_mul _).add
      (((𝓕 H).integrable_pow_mul volume 2).const_mul _)
  have hZ_cont : ∀ r, Continuous (fun ξ : V (n + 1) => K r ξ) := fun r => by
    unfold K freePhase; fun_prop
  have hleib := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Ioo (u - 1) (u + 1)) (F := K) (F' := K') (x₀ := u)
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun r => (hZ_cont r).aestronglyMeasurable)
    (by
      refine (𝓕 H).integrable.norm.mono' (hZ_cont u).aestronglyMeasurable
        (Eventually.of_forall fun ξ => ?_)
      simp only [K, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, norm_freePhase, one_mul]
      exact le_rfl)
    (by
      have hc : Continuous (fun ξ : V (n + 1) => K' u ξ) := by
        unfold K' freePhase; fun_prop
      exact hc.aestronglyMeasurable)
    (Eventually.of_forall fun ξ => fun r hr => by
      dsimp only [K']
      rw [norm_mul, norm_mul, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
        one_mul, norm_freePhase, mul_one]
      have h1 : ‖Complex.I * ((2 * Real.pi * cU r * ξ (Fin.last n) : ℝ) : ℂ)‖ ≤
          (2 * Real.pi * M) * ‖ξ‖ ^ 1 := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), pow_one]
        have hcM : |cU r| ≤ M := by
          have := hMc r ⟨hr.1.le, hr.2.le⟩
          rw [Real.norm_eq_abs] at this
          exact this.trans (le_max_left _ _)
        have hξn : |ξ (Fin.last n)| ≤ ‖ξ‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ (Fin.last n)
        have hprod := mul_le_mul hcM hξn (abs_nonneg _) hM_nn
        nlinarith [Real.pi_pos]
      have h2 : ‖-4 * (Real.pi : ℂ) ^ 2 * Complex.I * (w : ℂ) * (‖ξ‖ ^ 2 : ℂ)‖ ≤
          (4 * Real.pi ^ 2 * |w|) * ‖ξ‖ ^ 2 := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_neg,
          show ‖(4 : ℂ)‖ = 4 by norm_num, norm_pow, Complex.norm_real, Complex.norm_I,
          Complex.norm_real, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs, Real.norm_of_nonneg (norm_nonneg ξ)]
        ring_nf; exact le_rfl
      calc ‖Complex.I * ((2 * Real.pi * cU r * ξ (Fin.last n) : ℝ) : ℂ) +
              -4 * (Real.pi : ℂ) ^ 2 * Complex.I * (w : ℂ) * (‖ξ‖ ^ 2 : ℂ)‖ * ‖𝓕 H ξ‖
          ≤ ((2 * Real.pi * M) * ‖ξ‖ ^ 1 + (4 * Real.pi ^ 2 * |w|) * ‖ξ‖ ^ 2) * ‖𝓕 H ξ‖ :=
            mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (add_le_add h1 h2)) (norm_nonneg _)
        _ = (2 * Real.pi * M) * (‖ξ‖ ^ 1 * ‖𝓕 H ξ‖) + (4 * Real.pi ^ 2 * |w|) * (‖ξ‖ ^ 2 * ‖𝓕 H ξ‖) := by ring)
    hdom_int
    (Eventually.of_forall fun ξ => fun r _ => hK_d ξ r)
  have hfun_eq : (fun r => freeEvol (r * w) H (Zpu φ p r v w)) = fun r => ∫ ξ, K r ξ :=
    funext hval
  rw [hfun_eq]
  -- Split ∫ ξ, K' u ξ into the two target terms!
  let Z₀ : V (n + 1) := Zpu φ p u v w
  let τ₀ : ℝ := u * w
  let T1 : V (n + 1) → ℂ := fun ξ =>
    Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ Z₀ : ℝ) : ℂ)) *
      ((Complex.I * ((2 * Real.pi * cU u * ξ (Fin.last n) : ℝ) : ℂ)) * freePhase τ₀ ξ * 𝓕 H ξ)
  let T2 : V (n + 1) → ℂ := fun ξ =>
    Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ Z₀ : ℝ) : ℂ)) *
      ((-4 * Real.pi ^ 2 * Complex.I * (w : ℂ) * (‖ξ‖ ^ 2 : ℂ)) * freePhase τ₀ ξ * 𝓕 H ξ)
  have hK'_split : ∀ ξ, K' u ξ = T1 ξ + T2 ξ := fun ξ => by
    dsimp only [K', T1, T2, Z₀, τ₀]; ring
  have hT1_int : Integrable T1 volume := by
    refine (((𝓕 H).integrable_pow_mul volume 1).const_mul (2 * Real.pi * |cU u|)).mono'
      (by unfold T1 freePhase; fun_prop : Continuous T1).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
    dsimp only [T1]
    rw [norm_mul, norm_mul, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
      norm_freePhase, mul_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), pow_one]
    have hξn : |ξ (Fin.last n)| ≤ ‖ξ‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ (Fin.last n)
    have h1 := mul_le_mul_of_nonneg_left hξn (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (abs_nonneg (cU u)))
    calc 2 * Real.pi * |cU u| * |ξ (Fin.last n)| * ‖𝓕 H ξ‖
        ≤ (2 * Real.pi * |cU u| * ‖ξ‖) * ‖𝓕 H ξ‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = 2 * Real.pi * |cU u| * (‖ξ‖ * ‖𝓕 H ξ‖) := by ring
  have hT2_int : Integrable T2 volume := by
    refine (((𝓕 H).integrable_pow_mul volume 2).const_mul (4 * Real.pi ^ 2 * |w|)).mono'
      (by unfold T2 freePhase; fun_prop : Continuous T2).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
    dsimp only [T2]
    rw [norm_mul, norm_mul, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
      norm_freePhase, mul_one, norm_mul, norm_mul, norm_mul, norm_mul, norm_neg,
      show ‖(4 : ℂ)‖ = 4 by norm_num, norm_pow, Complex.norm_real, Complex.norm_I,
      Complex.norm_real, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs, Real.norm_of_nonneg (norm_nonneg ξ)]
    ring_nf; exact le_rfl
  -- Match ∫ T1 with (cU u : ℂ) * freeEvol τ₀ (coordDeriv (Fin.last n) H) Z₀
  have hT1_eq : (∫ ξ, T1 ξ) = ((cU u : ℝ) : ℂ) * freeEvol τ₀ (coordDeriv (Fin.last n) H) Z₀ := by
    rw [← coordDeriv_freeEvol τ₀ (Fin.last n) H]
    -- Use Fourier inversion on coordDeriv (Fin.last n) (freeEvol τ₀ H)
    have hF_deriv : ∀ ξ : V (n + 1), 𝓕 (coordDeriv (Fin.last n) (freeEvol τ₀ H)) ξ =
        Complex.I * ((2 * Real.pi * ξ (Fin.last n) : ℝ) : ℂ) * (freePhase τ₀ ξ * 𝓕 H ξ) :=
      fourier_coordDeriv_freeEvol_apply τ₀ (Fin.last n) H
    have hinv_d : coordDeriv (Fin.last n) (freeEvol τ₀ H) Z₀ =
        ∫ ξ : V (n + 1), Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ Z₀ : ℝ) : ℂ)) *
          (Complex.I * ((2 * Real.pi * ξ (Fin.last n) : ℝ) : ℂ) * (freePhase τ₀ ξ * 𝓕 H ξ)) := by
      have hfi : 𝓕⁻ (𝓕 (coordDeriv (Fin.last n) (freeEvol τ₀ H))) Z₀ =
          coordDeriv (Fin.last n) (freeEvol τ₀ H) Z₀ := by
        rw [FourierTransform.fourierInv_fourier_eq]
      rw [← hfi, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [hF_deriv ξ, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
      congr 2; push_cast; rw [real_inner_comm]; ring
    rw [hinv_d, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only [T1]; push_cast; ring
  -- Match ∫ T2 with (w : ℂ) * freeEvol τ₀ (evalDiffOp (.lapI .id) H) Z₀
  have hT2_eq : (∫ ξ, T2 ξ) = (w : ℂ) * freeEvol τ₀ (evalDiffOp (.lapI .id) H) Z₀ := by
    rw [← evalDiffOp_freeEvol τ₀ (.lapI .id) H, evalDiffOp_lapI_apply, evalDiffOp_id]
    -- Compare via hasDerivAt_freeEvol H Z₀ τ₀!
    have hd_ev : HasDerivAt (fun s : ℝ => freeEvol s H Z₀) (Complex.I * lap (fun x => freeEvol τ₀ H x) Z₀) τ₀ :=
      hasDerivAt_freeEvol H Z₀ τ₀
    -- Also differentiate the Fourier integral of freeEvol s H Z₀ at s = τ₀
    let J : ℝ → V (n + 1) → ℂ := fun s ξ =>
      Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ Z₀ : ℝ) : ℂ)) * (freePhase s ξ * 𝓕 H ξ)
    let J' : ℝ → V (n + 1) → ℂ := fun s ξ =>
      Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ Z₀ : ℝ) : ℂ)) *
        ((-4 * Real.pi ^ 2 * Complex.I * (‖ξ‖ ^ 2 : ℂ)) * freePhase s ξ * 𝓕 H ξ)
    have hJ_val : ∀ s : ℝ, freeEvol s H Z₀ = ∫ ξ, J s ξ := fun s => by
      rw [freeEvol_apply, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only [J]
      rw [SchwartzMap.smulLeftCLM_apply_apply (freePhase_hasTemperateGrowth s), smul_eq_mul,
        Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
      congr 2; push_cast; rw [real_inner_comm]; ring
    have hJ_d : ∀ ξ s, HasDerivAt (fun r => J r ξ) (J' s ξ) s := fun ξ s => by
      have h1 : HasDerivAt (fun r : ℝ => -(4 * Real.pi ^ 2 * r * ‖ξ‖ ^ 2)) (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)) s := by
        have := (((hasDerivAt_id' s).const_mul (4 * Real.pi ^ 2)).mul_const (‖ξ‖ ^ 2)).neg
        refine this.congr_deriv ?_; ring
      have h2 := h1.ofReal_comp.const_mul Complex.I
      have hph : HasDerivAt (fun r => freePhase r ξ) ((-4 * Real.pi ^ 2 * Complex.I * (‖ξ‖ ^ 2 : ℂ)) * freePhase s ξ) s := by
        unfold freePhase
        refine h2.cexp.congr_deriv ?_
        push_cast; ring
      exact ((hph.mul_const (𝓕 H ξ)).const_mul _)
    have hleib2 := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := Ioo (τ₀ - 1) (τ₀ + 1)) (F := J) (F' := J') (x₀ := τ₀)
      (Ioo_mem_nhds (by linarith) (by linarith))
      (Eventually.of_forall fun s => (by unfold J freePhase; fun_prop : Continuous (J s)).aestronglyMeasurable)
      (by
        refine (𝓕 H).integrable.norm.mono' (by unfold J freePhase; fun_prop : Continuous (J τ₀)).aestronglyMeasurable
          (Eventually.of_forall fun ξ => ?_)
        simp only [J, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, norm_freePhase, one_mul]
        exact le_rfl)
      (by unfold J' freePhase; fun_prop : Continuous (J' τ₀)).aestronglyMeasurable
      (Eventually.of_forall fun ξ s _ => by
        dsimp only [J']
        rw [norm_mul, norm_mul, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
          norm_freePhase, mul_one, norm_mul, norm_mul, norm_mul, norm_neg,
          show ‖(4 : ℂ)‖ = 4 by norm_num, norm_pow, Complex.norm_real, Complex.norm_I,
          norm_pow, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
          Real.norm_of_nonneg (norm_nonneg ξ)]
        ring_nf; exact le_rfl)
      (((𝓕 H).integrable_pow_mul volume 2).const_mul (4 * Real.pi ^ 2))
      (Eventually.of_forall fun ξ s _ => hJ_d ξ s)
    have hlap_int : Complex.I * lap (fun x => freeEvol τ₀ H x) Z₀ = ∫ ξ, J' τ₀ ξ :=
      hd_ev.unique ((funext hJ_val).symm ▸ hleib2.2)
    rw [hlap_int, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only [T2, J']; ring
  refine hleib.2.congr_deriv ?_
  rw [show (fun ξ => K' u ξ) = fun ξ => T1 ξ + T2 ξ from funext hK'_split,
    integral_add hT1_int hT2_int, hT1_eq, hT2_eq, add_comm]

/-- Evaluate a symbolic expression `E : SymExpr n` at `(φ, p, F, u, v, w)`. -/
def evalExpr (φ : V n → ℝ) (p : V (n + 1)) (E : SymExpr n) (F : 𝓢(V (n + 1), ℂ))
    (u : ℝ) (v : V n) (w : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((p (Fin.last n) * phiScaled φ u v : ℝ) : ℂ)) *
    (E.map fun t => evalCoeff φ t.1 u v w *
      freeEvol (u * w) (evalDiffOp t.2 F) (Zpu φ p u v w)).sum

/-- 3-term closed symbolic `u`-derivative on a single `(SymCoeff, DiffOp)` term. -/
def diffU_term (p_last : ℝ) (t : SymCoeff n × DiffOp n) : SymExpr n :=
  [ (.add (.mul (.mul (.const (Complex.I * (p_last : ℂ))) (.phiD 1)) t.1) t.1.diffU, t.2),
    (.mul .varW t.1, .lapI t.2),
    (.mul (.add (.phiD 0) (.mul .varU (.phiD 1))) t.1, .deriv (Fin.last n) t.2) ]

/-- Symbolic `u`-derivative on `SymExpr`. -/
def diffU_expr (p_last : ℝ) (E : SymExpr n) : SymExpr n :=
  E.flatMap (diffU_term p_last)

/-- **Master Symbolic Differentiation Theorem**: `∂_u (evalExpr φ p E F u v w) = evalExpr φ p (diffU_expr p_last E) F u v w`! -/
theorem hasDerivAt_evalExpr {φ : V n → ℝ} (hφ : ContDiff ℝ ∞ φ) (p : V (n + 1))
    (E : SymExpr n) (F : 𝓢(V (n + 1), ℂ)) (u : ℝ) (v : V n) (w : ℝ) :
    HasDerivAt (fun r : ℝ => evalExpr φ p E F r v w)
      (evalExpr φ p (diffU_expr (p (Fin.last n)) E) F u v w) u := by
  let Φ : ℝ → ℂ := fun r => Complex.exp (Complex.I * ((p (Fin.last n) * phiScaled φ r v : ℝ) : ℂ))
  have hΦ_d : HasDerivAt Φ
      (Complex.I * (p (Fin.last n) : ℂ) * (phiScaledDeriv φ 1 u v : ℂ) * Φ u) u := by
    have h1 : HasDerivAt (fun r => p (Fin.last n) * phiScaled φ r v)
        (p (Fin.last n) * phiScaledDeriv φ 1 u v) u :=
      (hasDerivAt_phiScaledDeriv hφ 0 u v).const_mul (p (Fin.last n))
    have h2 := h1.ofReal_comp.const_mul Complex.I
    refine h2.cexp.congr_deriv ?_
    simp only [Φ]
    push_cast; ring
  induction E with
  | nil =>
    simp only [evalExpr, diffU_expr, List.flatMap_nil, List.map_nil, List.sum_nil, mul_zero]
    exact hasDerivAt_const u (0 : ℂ)
  | cons t ts ih =>
    have hhead_fun : (fun r => evalExpr φ p (t :: ts) F r v w) =
        fun r => Φ r * (evalCoeff φ t.1 r v w * freeEvol (r * w) (evalDiffOp t.2 F) (Zpu φ p r v w)) +
          evalExpr φ p ts F r v w := by
      ext r; simp [evalExpr, Φ, mul_add]
    have hterm_d : HasDerivAt
        (fun r => Φ r * (evalCoeff φ t.1 r v w * freeEvol (r * w) (evalDiffOp t.2 F) (Zpu φ p r v w)))
        (evalExpr φ p (diffU_term (p (Fin.last n)) t) F u v w) u := by
      have hc := hasDerivAt_evalCoeff hφ t.1 u v w
      have hf := hasDerivAt_freeEvol_Zpu hφ p (evalDiffOp t.2 F) u v w
      have hprod := hΦ_d.mul (hc.mul hf)
      refine hprod.congr_deriv ?_
      -- Note evalDiffOp (.lapI .id) (evalDiffOp t.2 F) = evalDiffOp (.lapI t.2) F!
      have hlap_eq : evalDiffOp (.lapI .id) (evalDiffOp t.2 F) = evalDiffOp (.lapI t.2) F := by
        ext Z
        rw [evalDiffOp_lapI_apply, evalDiffOp_lapI_apply, evalDiffOp_id]
      rw [hlap_eq]
      simp only [evalExpr, diffU_term, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, evalCoeff, evalDiffOp_deriv, Φ, Pi.mul_apply]
      push_cast
      ring
    rw [hhead_fun]
    have hsum_d := hterm_d.add ih
    refine hsum_d.congr_deriv ?_
    simp only [evalExpr, diffU_expr, List.flatMap_cons, List.map_append, List.sum_append, mul_add]

/-- Iterated `u`-derivative of `evalExpr`: `iteratedDeriv k = evalExpr ((diffU_expr p_last)^[k] E)`! -/
theorem iteratedDeriv_evalExpr {φ : V n → ℝ} (hφ : ContDiff ℝ ∞ φ) (p : V (n + 1))
    (E : SymExpr n) (F : 𝓢(V (n + 1), ℂ)) (k : ℕ) (u : ℝ) (v : V n) (w : ℝ) :
    iteratedDeriv k (fun r : ℝ => evalExpr φ p E F r v w) u =
      evalExpr φ p ((diffU_expr (p (Fin.last n)))^[k] E) F u v w := by
  induction k generalizing E u with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    have hfun : deriv (fun r : ℝ => evalExpr φ p E F r v w) =
        fun r => evalExpr φ p (diffU_expr (p (Fin.last n)) E) F r v w :=
      funext fun r => (hasDerivAt_evalExpr hφ p E F r v w).deriv
    rw [hfun]
    exact ih (diffU_expr (p (Fin.last n)) E) u

/-- Initial symbolic expression `P_{p, u}` for wall `w` (Dirichlet or unnormalized Neumann). -/
def initExpr (w : Wall) (p : V (n + 1)) : SymExpr n :=
  match w with
  | .dirichlet => [(.const 1, .id)]
  | .neumann =>
      [(.const (p (Fin.last n) : ℂ), .id),
       (.mul (.const (-Complex.I)) .varU, .deriv (Fin.last n) .id)] ++
      (List.finRange n).map (fun j =>
        (.mul (.const (-(p j.castSucc : ℂ))) (.mul .varU (.gradPhiD 0 j)), .id)) ++
      (List.finRange n).map (fun j =>
        (.mul (.const Complex.I) (.mul .varU (.mul .varU (.gradPhiD 0 j))), .deriv j.castSucc .id))

/-- Leading wall multiplier `χ_w(p)`: `1` for Dirichlet, `p (Fin.last n)` for Neumann. -/
def wallChi (w : Wall) (p : V (n + 1)) : ℂ :=
  match w with
  | .dirichlet => 1
  | .neumann => (p (Fin.last n) : ℂ)

/-- Wall reflection sign `ε_w`: `-1` for Dirichlet, `+1` for Neumann (`= -χ_w(p⁻) / χ_w(p⁺)`). -/
def wallReflectSign (w : Wall) : ℂ :=
  match w with
  | .dirichlet => -1
  | .neumann => 1

theorem neg_wallChi_div (w : Wall) {p : V (n + 1)} (hp : p (Fin.last n) ≠ 0) :
    -(wallChi w p) / wallChi w (reflectLast n p) = wallReflectSign w := by
  cases w
  · simp [wallChi, wallReflectSign]
  · simp only [wallChi, wallReflectSign, reflectLast_apply_last, Complex.ofReal_neg]
    have hpC : (p (Fin.last n) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp
    field_simp [hpC]

/-! ## Section 4: Order-`0` conjugated operators `Btilde`, recursive `reflectProfiles`, and `eq:seminorm` -/

/-- Multilinear expansion of `M (fun _ => v)` in the standard Euclidean basis `axis j`. -/
theorem multilinear_apply_const_eq_sum {m : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin m => V n) ℝ) (v : V n) :
    M (fun _ => v) =
      ∑ α : Fin m → Fin n, M (fun r => axis (α r)) * ∏ r : Fin m, v (α r) := by
  have hv : v = ∑ j : Fin n, v j • axis j := (axis_expansion v).symm
  have h1 : M (fun _ : Fin m => v) = M (fun _ : Fin m => ∑ j : Fin n, v j • axis j) := by
    congr 1; funext _; exact hv
  rw [h1]
  have h2 := M.toMultilinearMap.map_sum_finset (fun _ j => v j • axis j)
    (fun _ : Fin m => (Finset.univ : Finset (Fin n)))
  change M (fun _ => ∑ j : Fin n, v j • axis j) = _ at h2
  rw [h2]
  have huniv : Fintype.piFinset (fun _ : Fin m => (Finset.univ : Finset (Fin n))) = Finset.univ := by
    ext α; simp
  rw [huniv]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hsm := M.map_smul_univ (fun r => v (α r)) (fun r => axis (α r))
  change M (fun r => v (α r) • axis (α r)) = (∏ r : Fin m, v (α r)) * M (fun r => axis (α r)) at hsm
  change M (fun i => v (α i) • axis (α i)) = _
  rw [hsm, mul_comm]

/-- Multiplication by `v_j(Z) = Z_j - (p_j / p_last) Z_last` on `𝓢(V (n + 1), ℂ)`. -/
def mulV (p : V (n + 1)) (j : Fin n) : 𝓢(V (n + 1), ℂ) →L[ℂ] 𝓢(V (n + 1), ℂ) :=
  coordMul j.castSucc - ((p j.castSucc / p (Fin.last n) : ℝ) : ℂ) • coordMul (Fin.last n)

/-- Multiplication by `w(Z) = -Z_last / (2 p_last)` on `𝓢(V (n + 1), ℂ)`. -/
def mulW (p : V (n + 1)) : 𝓢(V (n + 1), ℂ) →L[ℂ] 𝓢(V (n + 1), ℂ) :=
  ((-(1 / (2 * p (Fin.last n))) : ℝ) : ℂ) • coordMul (Fin.last n)

theorem mulV_apply_linSub {p : V (n + 1)} (hp : p (Fin.last n) ≠ 0) (j : Fin n)
    (F : 𝓢(V (n + 1), ℂ)) (v : V n) (w : ℝ) :
    mulV p j F (linSub p v w) = (v j : ℂ) * F (linSub p v w) := by
  change (coordMul j.castSucc F - ((p j.castSucc / p (Fin.last n) : ℝ) : ℂ) • coordMul (Fin.last n) F) (linSub p v w) = _
  rw [sub_apply, smul_apply, smul_eq_mul, coordMul_apply, coordMul_apply]
  have h1 : inner ℝ (linSub p v w) (axis j.castSucc) = v j - 2 * w * p j.castSucc := by
    rw [axis, EuclideanSpace.inner_single_right]; simp only [one_mul, starRingEnd_apply, star_trivial]
    have hsuc : (Fin.last n).succAbove j = j.castSucc := congrFun Fin.succAbove_last j
    rw [linSub, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ← hsuc, insertV_apply_succAbove]
  have h2 : inner ℝ (linSub p v w) (axis (Fin.last n)) = -(2 * w * p (Fin.last n)) := by
    rw [axis, EuclideanSpace.inner_single_right]; simp only [one_mul, starRingEnd_apply, star_trivial]
    simp [linSub, insertV_apply_self]
  rw [h1, h2]
  have hreal : (v j - 2 * w * p j.castSucc) - (p j.castSucc / p (Fin.last n)) * (-(2 * w * p (Fin.last n))) = v j := by
    field_simp [hp]; ring
  calc (((v j - 2 * w * p j.castSucc : ℝ) : ℂ) * F (linSub p v w) -
          ((p j.castSucc / p (Fin.last n) : ℝ) : ℂ) * (((-(2 * w * p (Fin.last n)) : ℝ) : ℂ) * F (linSub p v w)))
      = ((((v j - 2 * w * p j.castSucc) - (p j.castSucc / p (Fin.last n)) * (-(2 * w * p (Fin.last n))) : ℝ) : ℂ)) *
          F (linSub p v w) := by push_cast; ring
    _ = (v j : ℂ) * F (linSub p v w) := by rw [hreal]

theorem mulW_apply_linSub {p : V (n + 1)} (hp : p (Fin.last n) ≠ 0)
    (F : 𝓢(V (n + 1), ℂ)) (v : V n) (w : ℝ) :
    mulW p F (linSub p v w) = (w : ℂ) * F (linSub p v w) := by
  change (((-(1 / (2 * p (Fin.last n))) : ℝ) : ℂ) • coordMul (Fin.last n) F) (linSub p v w) = _
  rw [smul_apply, smul_eq_mul, coordMul_apply]
  have h2 : inner ℝ (linSub p v w) (axis (Fin.last n)) = -(2 * w * p (Fin.last n)) := by
    rw [axis, EuclideanSpace.inner_single_right]; simp only [one_mul, starRingEnd_apply, star_trivial]
    simp [linSub, insertV_apply_self]
  rw [h2]
  have hreal : -(1 / (2 * p (Fin.last n))) * (-(2 * w * p (Fin.last n))) = w := by
    field_simp [hp]
  calc (((-(1 / (2 * p (Fin.last n))) : ℝ) : ℂ) * (((-(2 * w * p (Fin.last n)) : ℝ) : ℂ) * F (linSub p v w)))
      = (((-(1 / (2 * p (Fin.last n))) * (-(2 * w * p (Fin.last n))) : ℝ) : ℂ)) * F (linSub p v w) := by
        push_cast; ring
    _ = (w : ℂ) * F (linSub p v w) := by rw [hreal]

theorem schwartzL2_mulV_le {p : V (n + 1)} {α : ℝ} (hp_le : ‖p‖ ≤ 2)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hp_last : α / 2 ≤ |p (Fin.last n)|)
    (j : Fin n) (k : ℕ) (F : 𝓢(V (n + 1), ℂ)) :
    schwartzL2 k (mulV p j F) ≤ (5 / α) * schwartzL2 (k + 1) F := by
  change schwartzL2 k (coordMul j.castSucc F - ((p j.castSucc / p (Fin.last n) : ℝ) : ℂ) • coordMul (Fin.last n) F) ≤ _
  refine (schwartzL2_sub k _ _).trans ?_
  rw [schwartzL2_smul, Complex.norm_real, Real.norm_eq_abs, abs_div]
  have hpj : |p j.castSucc| ≤ 2 :=
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p j.castSucc : |p j.castSucc| ≤ ‖p‖).trans hp_le
  have hdiv : |p j.castSucc| / |p (Fin.last n)| ≤ 4 / α := by
    have hpos : 0 < |p (Fin.last n)| := by linarith
    rw [div_le_div_iff₀ hpos hα_pos]
    nlinarith
  have h1 : schwartzL2 k (coordMul j.castSucc F) ≤ schwartzL2 (k + 1) F := schwartzL2_coordMul_le k j.castSucc F
  have h2 : schwartzL2 k (coordMul (Fin.last n) F) ≤ schwartzL2 (k + 1) F := schwartzL2_coordMul_le k (Fin.last n) F
  have h1_le : (1 : ℝ) ≤ 1 / α := (one_le_div hα_pos).mpr hα_le
  have hnn : 0 ≤ schwartzL2 (k + 1) F := schwartzL2_nonneg _ _
  calc schwartzL2 k (coordMul j.castSucc F) + |p j.castSucc| / |p (Fin.last n)| * schwartzL2 k (coordMul (Fin.last n) F)
      ≤ 1 * schwartzL2 (k + 1) F + (4 / α) * schwartzL2 (k + 1) F :=
        add_le_add (by linarith) (mul_le_mul hdiv h2 (schwartzL2_nonneg _ _) (by positivity))
    _ ≤ (1 / α) * schwartzL2 (k + 1) F + (4 / α) * schwartzL2 (k + 1) F :=
        add_le_add (mul_le_mul_of_nonneg_right h1_le hnn) le_rfl
    _ = (5 / α) * schwartzL2 (k + 1) F := by ring

theorem schwartzL2_mulW_le {p : V (n + 1)} {α : ℝ}
    (hα_pos : 0 < α) (hp_last : α / 2 ≤ |p (Fin.last n)|)
    (k : ℕ) (F : 𝓢(V (n + 1), ℂ)) :
    schwartzL2 k (mulW p F) ≤ (1 / α) * schwartzL2 (k + 1) F := by
  change schwartzL2 k (((-(1 / (2 * p (Fin.last n))) : ℝ) : ℂ) • coordMul (Fin.last n) F) ≤ _
  rw [schwartzL2_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg, one_div, abs_inv, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hinv : (2 * |p (Fin.last n)|)⁻¹ ≤ 1 / α := by
    rw [one_div]; exact inv_anti₀ hα_pos (by linarith)
  exact mul_le_mul hinv (schwartzL2_coordMul_le k (Fin.last n) F) (schwartzL2_nonneg _ _) (by positivity)

/-- Iterated product of `mulV p (α r)` operators on `𝓢(V (n + 1), ℂ)`. -/
def mulVChain (p : V (n + 1)) : ∀ {m : ℕ}, (Fin m → Fin n) → (𝓢(V (n + 1), ℂ) →L[ℂ] 𝓢(V (n + 1), ℂ))
  | 0, _ => ContinuousLinearMap.id ℂ _
  | _ + 1, α => (mulV p (α 0)).comp (mulVChain p (Fin.tail α))

theorem mulVChain_apply_linSub {p : V (n + 1)} (hp : p (Fin.last n) ≠ 0) :
    ∀ {m : ℕ} (α : Fin m → Fin n) (F : 𝓢(V (n + 1), ℂ)) (v : V n) (w : ℝ),
      mulVChain p α F (linSub p v w) = (∏ r : Fin m, (v (α r) : ℂ)) * F (linSub p v w)
  | 0, _, F, _, _ => by simp [mulVChain]
  | m + 1, α, F, v, w => by
    change mulV p (α 0) (mulVChain p (Fin.tail α) F) (linSub p v w) = _
    rw [mulV_apply_linSub hp, mulVChain_apply_linSub hp (Fin.tail α), Fin.prod_univ_succ, mul_assoc]
    rfl

theorem schwartzL2_mulVChain_le {p : V (n + 1)} {α₀ : ℝ} (hp_le : ‖p‖ ≤ 2)
    (hα_pos : 0 < α₀) (hα_le : α₀ ≤ 1) (hp_last : α₀ / 2 ≤ |p (Fin.last n)|) :
    ∀ {m : ℕ} (α : Fin m → Fin n) (k : ℕ) (F : 𝓢(V (n + 1), ℂ)),
      schwartzL2 k (mulVChain p α F) ≤ (5 / α₀) ^ m * schwartzL2 (k + m) F
  | 0, _, k, F => by simp [mulVChain]
  | m + 1, α, k, F => by
    change schwartzL2 k (mulV p (α 0) (mulVChain p (Fin.tail α) F)) ≤ _
    calc schwartzL2 k (mulV p (α 0) (mulVChain p (Fin.tail α) F))
        ≤ (5 / α₀) * schwartzL2 (k + 1) (mulVChain p (Fin.tail α) F) :=
          schwartzL2_mulV_le hp_le hα_pos hα_le hp_last (α 0) k _
      _ ≤ (5 / α₀) * ((5 / α₀) ^ m * schwartzL2 (k + 1 + m) F) :=
          mul_le_mul_of_nonneg_left (schwartzL2_mulVChain_le hp_le hα_pos hα_le hp_last (Fin.tail α) (k + 1) F)
            (by positivity)
      _ = (5 / α₀) ^ (m + 1) * schwartzL2 (k + (m + 1)) F := by
          rw [pow_succ', show k + 1 + m = k + (m + 1) by omega]; ring

/-- Exact conjugated Schwartz multiplication operator corresponding to `evalCoeff φ g 0 v w`! -/
def mulCoeffAtZero (φ : V n → ℝ) (p : V (n + 1)) : SymCoeff n → (𝓢(V (n + 1), ℂ) →L[ℂ] 𝓢(V (n + 1), ℂ))
  | .const c => c • ContinuousLinearMap.id ℂ _
  | .varU => 0
  | .varW => mulW p
  | .phiD k =>
      ((1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) : ℝ) : ℂ) •
        ∑ α : Fin (k + 2) → Fin n,
          ((iteratedFDeriv ℝ (k + 2) φ 0 (fun r => axis (α r)) : ℝ) : ℂ) • mulVChain p α
  | .gradPhiD k j =>
      ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) •
        ∑ α : Fin (k + 1) → Fin n,
          ((iteratedFDeriv ℝ (k + 1) (fun x => gradient φ x j) 0 (fun r => axis (α r)) : ℝ) : ℂ) •
            mulVChain p α
  | .add a b => mulCoeffAtZero φ p a + mulCoeffAtZero φ p b
  | .mul a b => (mulCoeffAtZero φ p a).comp (mulCoeffAtZero φ p b)

theorem mulCoeffAtZero_apply_linSub {φ : V n → ℝ} {p : V (n + 1)} (hp : p (Fin.last n) ≠ 0)
    (g : SymCoeff n) (F : 𝓢(V (n + 1), ℂ)) (v : V n) (w : ℝ) :
    mulCoeffAtZero φ p g F (linSub p v w) = evalCoeff φ g 0 v w * F (linSub p v w) := by
  induction g generalizing F with
  | const c => simp [mulCoeffAtZero, evalCoeff]
  | varU => simp [mulCoeffAtZero, evalCoeff]
  | varW => exact mulW_apply_linSub hp F v w
  | phiD k =>
    simp only [mulCoeffAtZero, evalCoeff, phiScaledDeriv_zero,
      smul_apply, sum_apply, smul_eq_mul]
    rw [multilinear_apply_const_eq_sum (iteratedFDeriv ℝ (k + 2) φ 0) v]
    push_cast
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [mulVChain_apply_linSub hp α F v w, ← Complex.ofReal_prod]
    ring
  | gradPhiD k j =>
    simp only [mulCoeffAtZero, evalCoeff, gradPhiScaledDeriv_zero,
      smul_apply, sum_apply, smul_eq_mul]
    rw [multilinear_apply_const_eq_sum (iteratedFDeriv ℝ (k + 1) (fun x => gradient φ x j) 0) v]
    push_cast
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [mulVChain_apply_linSub hp α F v w, ← Complex.ofReal_prod]
    ring
  | add a b iha ihb =>
    simp only [mulCoeffAtZero, evalCoeff, add_apply]
    rw [iha F, ihb F]; ring
  | mul a b iha ihb =>
    simp only [mulCoeffAtZero, evalCoeff, ContinuousLinearMap.comp_apply]
    rw [iha (mulCoeffAtZero φ p b F), ihb F]; ring

/-- Predicate that every scalar constant in a `SymCoeff` has norm `≤ M`. -/
def SymCoeff.AllConstLe (M : ℝ) : SymCoeff n → Prop
  | .const c => ‖c‖ ≤ M
  | .varU => True
  | .varW => True
  | .phiD _ => True
  | .gradPhiD _ _ => True
  | .add a b => a.AllConstLe M ∧ b.AllConstLe M
  | .mul a b => a.AllConstLe M ∧ b.AllConstLe M

/-- Shape-only uniform seminorm bound constant (independent of scalar values `c` and momentum `p`)! -/
def SymCoeff.shapeBound (B : ℕ → ℝ) : SymCoeff n → ℝ
  | .const _ => 2
  | .varU => 0
  | .varW => 1
  | .phiD k => ((n : ℝ) * 5) ^ (k + 2) * B (k + 2)
  | .gradPhiD k _ => ((n : ℝ) * 5) ^ (k + 1) * B (k + 2)
  | .add a b => a.shapeBound B + b.shapeBound B
  | .mul a b => a.shapeBound B * b.shapeBound B

theorem SymCoeff.shapeBound_nonneg {B : ℕ → ℝ} (hB_nn : ∀ m, 0 ≤ B m) (g : SymCoeff n) :
    0 ≤ g.shapeBound B := by
  induction g with
  | const _ => norm_num [shapeBound]
  | varU => norm_num [shapeBound]
  | varW => norm_num [shapeBound]
  | phiD k => exact mul_nonneg (by positivity) (hB_nn (k + 2))
  | gradPhiD k _ => exact mul_nonneg (by positivity) (hB_nn (k + 2))
  | add _ _ iha ihb => exact add_nonneg iha ihb
  | mul _ _ iha ihb => exact mul_nonneg iha ihb

theorem schwartzL2_mulCoeffAtZero_le {φ : V n → ℝ} (hφ : ContDiff ℝ ∞ φ) {B : ℕ → ℝ}
    (hB_nn : ∀ m, 0 ≤ B m) (hB : ∀ m x, ‖iteratedFDeriv ℝ m φ x‖ ≤ B m)
    {p : V (n + 1)} {α : ℝ} (hp_le : ‖p‖ ≤ 2) (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (hp_last : α / 2 ≤ |p (Fin.last n)|)
    (g : SymCoeff n) (hg : g.AllConstLe 2) (m : ℕ) (F : 𝓢(V (n + 1), ℂ)) :
    schwartzL2 m (mulCoeffAtZero φ p g F) ≤
      g.shapeBound B * (1 / α) ^ g.deg * schwartzL2 (m + g.deg) F := by
  have hinv_ge1 : (1 : ℝ) ≤ 1 / α := (one_le_div hα_pos).mpr hα_le
  induction g generalizing m F with
  | const c =>
    simp only [mulCoeffAtZero, SymCoeff.shapeBound, SymCoeff.deg, pow_zero, mul_one, add_zero,
      clm_smul_apply, ContinuousLinearMap.id_apply, schwartzL2_smul]
    exact mul_le_mul_of_nonneg_right hg (schwartzL2_nonneg m F)
  | varU =>
    simp only [mulCoeffAtZero, SymCoeff.shapeBound, SymCoeff.deg, zero_mul]
    change schwartzL2 m (0 : 𝓢(V (n + 1), ℂ)) ≤ 0
    have h0 : schwartzL2 m (0 : 𝓢(V (n + 1), ℂ)) = 0 := by
      rw [show (0 : 𝓢(V (n + 1), ℂ)) = (0 : ℂ) • (0 : 𝓢(V (n + 1), ℂ)) by simp, schwartzL2_smul, norm_zero, zero_mul]
    rw [h0]
  | varW =>
    simp only [mulCoeffAtZero, SymCoeff.shapeBound, SymCoeff.deg, one_mul, pow_one]
    exact schwartzL2_mulW_le hα_pos hp_last m F
  | phiD k =>
    simp only [mulCoeffAtZero, SymCoeff.shapeBound, SymCoeff.deg, clm_smul_apply, clm_sum_apply, schwartzL2_smul]
    have hfac : ‖((1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (by nlinarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    refine (mul_le_mul_of_nonneg_right hfac (schwartzL2_nonneg _ _)).trans ?_
    rw [one_mul]
    refine (schwartzL2_finset_sum Finset.univ m _).trans ?_
    have hterm : ∀ α_idx : Fin (k + 2) → Fin n,
        schwartzL2 m (((iteratedFDeriv ℝ (k + 2) φ 0 (fun r => axis (α_idx r)) : ℝ) : ℂ) • mulVChain p α_idx F) ≤
          B (k + 2) * (5 / α) ^ (k + 2) * schwartzL2 (m + (k + 2)) F := fun α_idx => by
      rw [schwartzL2_smul, Complex.norm_real]
      have hD : ‖iteratedFDeriv ℝ (k + 2) φ 0 (fun r => axis (α_idx r))‖ ≤ B (k + 2) := by
        refine ((iteratedFDeriv ℝ (k + 2) φ 0).le_opNorm _).trans ?_
        simp only [axis, EuclideanSpace.single, PiLp.norm_single, norm_one, Finset.prod_const_one, mul_one]
        exact hB (k + 2) 0
      calc ‖iteratedFDeriv ℝ (k + 2) φ 0 (fun r => axis (α_idx r))‖ * schwartzL2 m (mulVChain p α_idx F)
          ≤ B (k + 2) * ((5 / α) ^ (k + 2) * schwartzL2 (m + (k + 2)) F) :=
            mul_le_mul hD (schwartzL2_mulVChain_le hp_le hα_pos hα_le hp_last α_idx m F)
              (schwartzL2_nonneg _ _) (hB_nn (k + 2))
        _ = B (k + 2) * (5 / α) ^ (k + 2) * schwartzL2 (m + (k + 2)) F := by ring
    calc ∑ α_idx : Fin (k + 2) → Fin n, _
        ≤ ∑ _α_idx : Fin (k + 2) → Fin n, (B (k + 2) * (5 / α) ^ (k + 2) * schwartzL2 (m + (k + 2)) F) :=
          Finset.sum_le_sum fun α_idx _ => hterm α_idx
      _ = ((n : ℝ) ^ (k + 2)) * (B (k + 2) * (5 / α) ^ (k + 2) * schwartzL2 (m + (k + 2)) F) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_pi]
      _ = ((n : ℝ) * 5) ^ (k + 2) * B (k + 2) * (1 / α) ^ (k + 2) * schwartzL2 (m + (k + 2)) F := by
          rw [mul_pow, show (5 / α : ℝ) = 5 * (1 / α) by ring, mul_pow]; ring
  | gradPhiD k j =>
    simp only [mulCoeffAtZero, SymCoeff.shapeBound, SymCoeff.deg, clm_smul_apply, clm_sum_apply, schwartzL2_smul]
    have hfac : ‖((1 / ((k : ℝ) + 1) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    refine (mul_le_mul_of_nonneg_right hfac (schwartzL2_nonneg _ _)).trans ?_
    rw [one_mul]
    refine (schwartzL2_finset_sum Finset.univ m _).trans ?_
    have hterm : ∀ α_idx : Fin (k + 1) → Fin n,
        schwartzL2 m (((iteratedFDeriv ℝ (k + 1) (fun x => gradient φ x j) 0 (fun r => axis (α_idx r)) : ℝ) : ℂ) •
            mulVChain p α_idx F) ≤
          B (k + 2) * (5 / α) ^ (k + 1) * schwartzL2 (m + (k + 1)) F := fun α_idx => by
      rw [schwartzL2_smul, Complex.norm_real]
      have hD : ‖iteratedFDeriv ℝ (k + 1) (fun x => gradient φ x j) 0 (fun r => axis (α_idx r))‖ ≤ B (k + 2) := by
        refine ((iteratedFDeriv ℝ (k + 1) (fun x => gradient φ x j) 0).le_opNorm _).trans ?_
        simp only [axis, EuclideanSpace.single, PiLp.norm_single, norm_one, Finset.prod_const_one, mul_one]
        exact (norm_iteratedFDeriv_gradient_coord_le hφ j (k + 1) 0).trans (hB (k + 2) 0)
      calc ‖iteratedFDeriv ℝ (k + 1) (fun x => gradient φ x j) 0 (fun r => axis (α_idx r))‖ *
              schwartzL2 m (mulVChain p α_idx F)
          ≤ B (k + 2) * ((5 / α) ^ (k + 1) * schwartzL2 (m + (k + 1)) F) :=
            mul_le_mul hD (schwartzL2_mulVChain_le hp_le hα_pos hα_le hp_last α_idx m F)
              (schwartzL2_nonneg _ _) (hB_nn (k + 2))
        _ = B (k + 2) * (5 / α) ^ (k + 1) * schwartzL2 (m + (k + 1)) F := by ring
    calc ∑ α_idx : Fin (k + 1) → Fin n, _
        ≤ ∑ _α_idx : Fin (k + 1) → Fin n, (B (k + 2) * (5 / α) ^ (k + 1) * schwartzL2 (m + (k + 1)) F) :=
          Finset.sum_le_sum fun α_idx _ => hterm α_idx
      _ = ((n : ℝ) ^ (k + 1)) * (B (k + 2) * (5 / α) ^ (k + 1) * schwartzL2 (m + (k + 1)) F) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_pi]
      _ = ((n : ℝ) * 5) ^ (k + 1) * B (k + 2) * (1 / α) ^ (k + 1) * schwartzL2 (m + (k + 1)) F := by
          rw [mul_pow, show (5 / α : ℝ) = 5 * (1 / α) by ring, mul_pow]; ring
  | add a b iha ihb =>
    simp only [mulCoeffAtZero, SymCoeff.shapeBound, SymCoeff.deg, clm_add_apply]
    refine (schwartzL2_add m _ _).trans ?_
    have ha := iha hg.1 m F
    have hb := ihb hg.2 m F
    have hpa : (1 / α) ^ a.deg ≤ (1 / α) ^ max a.deg b.deg := pow_le_pow_right₀ hinv_ge1 (le_max_left _ _)
    have hpb : (1 / α) ^ b.deg ≤ (1 / α) ^ max a.deg b.deg := pow_le_pow_right₀ hinv_ge1 (le_max_right _ _)
    have hsa : schwartzL2 (m + a.deg) F ≤ schwartzL2 (m + max a.deg b.deg) F :=
      schwartzL2_mono (Nat.add_le_add_left (le_max_left _ _) m) F
    have hsb : schwartzL2 (m + b.deg) F ≤ schwartzL2 (m + max a.deg b.deg) F :=
      schwartzL2_mono (Nat.add_le_add_left (le_max_right _ _) m) F
    have hta : a.shapeBound B * (1 / α) ^ a.deg * schwartzL2 (m + a.deg) F ≤
        a.shapeBound B * (1 / α) ^ max a.deg b.deg * schwartzL2 (m + max a.deg b.deg) F :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpa (a.shapeBound_nonneg hB_nn)) hsa
        (schwartzL2_nonneg _ _) (mul_nonneg (a.shapeBound_nonneg hB_nn) (by positivity))
    have htb : b.shapeBound B * (1 / α) ^ b.deg * schwartzL2 (m + b.deg) F ≤
        b.shapeBound B * (1 / α) ^ max a.deg b.deg * schwartzL2 (m + max a.deg b.deg) F :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpb (b.shapeBound_nonneg hB_nn)) hsb
        (schwartzL2_nonneg _ _) (mul_nonneg (b.shapeBound_nonneg hB_nn) (by positivity))
    linarith
  | mul a b iha ihb =>
    simp only [mulCoeffAtZero, SymCoeff.shapeBound, SymCoeff.deg, ContinuousLinearMap.comp_apply]
    calc schwartzL2 m (mulCoeffAtZero φ p a (mulCoeffAtZero φ p b F))
        ≤ a.shapeBound B * (1 / α) ^ a.deg * schwartzL2 (m + a.deg) (mulCoeffAtZero φ p b F) :=
          iha hg.1 m (mulCoeffAtZero φ p b F)
      _ ≤ a.shapeBound B * (1 / α) ^ a.deg *
            (b.shapeBound B * (1 / α) ^ b.deg * schwartzL2 (m + a.deg + b.deg) F) :=
          mul_le_mul_of_nonneg_left (ihb hg.2 (m + a.deg) F)
            (mul_nonneg (a.shapeBound_nonneg hB_nn) (by positivity))
      _ = (a.shapeBound B * b.shapeBound B) * (1 / α) ^ (a.deg + b.deg) *
            schwartzL2 (m + (a.deg + b.deg)) F := by
          rw [pow_add, add_assoc]; ring

/-- Order-`k` conjugated boundary operator `B̃_{p, k}` on `𝓢(V (n + 1), ℂ)`:
`(1 / k!) ∂_u^k (P_{p, u} F)|_{u=0}(v, w) = exp(i p_last φ_0(v)) * (Btilde φ p w k F)(A_p(v, w))`. -/
def evalExprAtZeroOp (φ : V n → ℝ) (p : V (n + 1)) : SymExpr n → (𝓢(V (n + 1), ℂ) →L[ℂ] 𝓢(V (n + 1), ℂ))
  | [] => 0
  | t :: ts => (mulCoeffAtZero φ p t.1).comp (evalDiffOp t.2) + evalExprAtZeroOp φ p ts

theorem evalExprAtZeroOp_apply_linSub {φ : V n → ℝ} {p : V (n + 1)} (hp : p (Fin.last n) ≠ 0)
    (E : SymExpr n) (F : 𝓢(V (n + 1), ℂ)) (v : V n) (w : ℝ) :
    Complex.exp (Complex.I * ((p (Fin.last n) * phiScaled φ 0 v : ℝ) : ℂ)) *
        evalExprAtZeroOp φ p E F (linSub p v w) =
      evalExpr φ p E F 0 v w := by
  induction E with
  | nil => simp [evalExprAtZeroOp, evalExpr]
  | cons t ts ih =>
    simp only [evalExprAtZeroOp, ContinuousLinearMap.comp_apply,
      add_apply, evalExpr, List.map_cons, List.sum_cons, zero_mul, freeEvol_zero,
      Zpu_zero, mul_add]
    rw [mulCoeffAtZero_apply_linSub hp]
    congr 1
    simpa only [evalExpr, zero_mul, freeEvol_zero, Zpu_zero] using ih

def Btilde (φ : V n → ℝ) (p : V (n + 1)) (w : Wall) (k : ℕ) :
    𝓢(V (n + 1), ℂ) →L[ℂ] 𝓢(V (n + 1), ℂ) :=
  ((1 / (Nat.factorial k : ℝ) : ℝ) : ℂ) •
    evalExprAtZeroOp φ p ((diffU_expr (p (Fin.last n)))^[k] (initExpr w p))

theorem Btilde_zero (φ : V n → ℝ) (p : V (n + 1)) (w : Wall) (F : 𝓢(V (n + 1), ℂ)) :
    Btilde φ p w 0 F = wallChi w p • F := by
  cases w
  · simp [Btilde, initExpr, evalExprAtZeroOp, mulCoeffAtZero, evalDiffOp, wallChi]
  · ext Z
    simp only [Btilde, Function.iterate_zero_apply, Nat.factorial_zero, Nat.cast_one, div_one,
      Complex.ofReal_one, one_smul, initExpr, wallChi]
    -- Every term in the appended maps has a factor of varU, whose mulCoeffAtZero is 0!
    have hzero_list : ∀ (L : SymExpr n),
        (∀ t ∈ L, mulCoeffAtZero φ p t.1 = 0) → evalExprAtZeroOp φ p L F = 0 := by
      intro L hL
      induction L with
      | nil => rfl
      | cons t ts ih =>
        have ht0 : mulCoeffAtZero φ p t.1 = 0 := hL t List.mem_cons_self
        have hts0 : evalExprAtZeroOp φ p ts F = 0 := ih fun s hs => hL s (List.mem_cons_of_mem _ hs)
        simp [evalExprAtZeroOp, ht0, hts0]
    have happ : ∀ (L₁ L₂ : SymExpr n),
        evalExprAtZeroOp φ p (L₁ ++ L₂) F = evalExprAtZeroOp φ p L₁ F + evalExprAtZeroOp φ p L₂ F := by
      intro L₁ L₂
      induction L₁ with
      | nil => simp [evalExprAtZeroOp]
      | cons t ts ih => simp [evalExprAtZeroOp, ih, add_assoc]
    rw [happ, happ]
    have hz1 : evalExprAtZeroOp φ p ((List.finRange n).map fun j =>
        (.mul (.const (-(p j.castSucc : ℂ))) (.mul .varU (.gradPhiD 0 j)), .id)) F = 0 :=
      hzero_list _ fun t ht => by
        rcases List.mem_map.mp ht with ⟨j, _, rfl⟩
        simp [mulCoeffAtZero]
    have hz2 : evalExprAtZeroOp φ p ((List.finRange n).map fun j =>
        (.mul (.const Complex.I) (.mul .varU (.mul .varU (.gradPhiD 0 j))), .deriv j.castSucc .id)) F = 0 :=
      hzero_list _ fun t ht => by
        rcases List.mem_map.mp ht with ⟨j, _, rfl⟩
        simp [mulCoeffAtZero]
    rw [hz1, hz2, add_zero, add_zero]
    simp [evalExprAtZeroOp, mulCoeffAtZero, evalDiffOp]

/-- Exact relation between `Btilde` and the `k`-th Taylor coefficient of `evalExpr`. -/
theorem Btilde_eq_taylor_coeff {φ : V n → ℝ} (hφ : ContDiff ℝ ∞ φ) {p : V (n + 1)}
    (hp : p (Fin.last n) ≠ 0) (w : Wall) (k : ℕ) (F : 𝓢(V (n + 1), ℂ)) (v : V n) (t : ℝ) :
    Complex.exp (Complex.I * ((p (Fin.last n) * phiScaled φ 0 v : ℝ) : ℂ)) *
        Btilde φ p w k F (linSub p v t) =
      ((1 / (Nat.factorial k : ℝ) : ℝ) : ℂ) *
        iteratedDeriv k (fun r => evalExpr φ p (initExpr w p) F r v t) 0 := by
  rw [iteratedDeriv_evalExpr hφ p (initExpr w p) F k 0 v t]
  unfold Btilde
  rw [clm_smul_apply, smul_apply, smul_eq_mul, ← mul_assoc,
    mul_comm (Complex.exp _), mul_assoc, evalExprAtZeroOp_apply_linSub hp]

/-- Shape-only uniform seminorm bound for `Btilde φ p w k` (independent of `p` and `φ`!). -/
def symExprMaxDeg : SymExpr n → ℕ
  | [] => 0
  | t :: ts => max (t.1.deg + t.2.deg) (symExprMaxDeg ts)

def symExprShapeBound (B : ℕ → ℝ) : SymExpr n → ℝ
  | [] => 0
  | t :: ts => t.1.shapeBound B * ((n + 1 : ℝ)) ^ t.2.deg + symExprShapeBound B ts

theorem symExprShapeBound_nonneg {B : ℕ → ℝ} (hB_nn : ∀ m, 0 ≤ B m) (E : SymExpr n) :
    0 ≤ symExprShapeBound B E := by
  induction E with
  | nil => exact le_rfl
  | cons t ts ih => exact add_nonneg (mul_nonneg (t.1.shapeBound_nonneg hB_nn) (by positivity)) ih

/-- Shape invariance: replacing scalar constants in `SymCoeff` preserves `deg` and `shapeBound`! -/
private def SymCoeff.SameShape : SymCoeff n → SymCoeff n → Prop
  | .const _, .const _ => True
  | .varU, .varU => True
  | .varW, .varW => True
  | .phiD k₁, .phiD k₂ => k₁ = k₂
  | .gradPhiD k₁ j₁, .gradPhiD k₂ j₂ => k₁ = k₂ ∧ j₁ = j₂
  | .add a₁ b₁, .add a₂ b₂ => a₁.SameShape a₂ ∧ b₁.SameShape b₂
  | .mul a₁ b₁, .mul a₂ b₂ => a₁.SameShape a₂ ∧ b₁.SameShape b₂
  | _, _ => False

private theorem forall₂_append {α β : Type*} {R : α → β → Prop} {l₁ l₂ : List α} {m₁ m₂ : List β}
    (h₁ : List.Forall₂ R l₁ m₁) (h₂ : List.Forall₂ R l₂ m₂) :
    List.Forall₂ R (l₁ ++ l₂) (m₁ ++ m₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons ha _ ih => exact List.Forall₂.cons ha ih

private theorem SymCoeff.SameShape.deg_eq {a b : SymCoeff n} (h : a.SameShape b) : a.deg = b.deg := by
  induction a generalizing b with
  | add a₁ a₂ ih₁ ih₂ =>
    cases b <;> simp_all [SameShape, deg]
    exact congrArg₂ max (ih₁ h.1) (ih₂ h.2)
  | mul a₁ a₂ ih₁ ih₂ =>
    cases b <;> simp_all [SameShape, deg]
    exact congrArg₂ (· + ·) (ih₁ h.1) (ih₂ h.2)
  | _ => cases b <;> simp_all [SameShape, deg]

private theorem SymCoeff.SameShape.shapeBound_eq {B : ℕ → ℝ} {a b : SymCoeff n} (h : a.SameShape b) :
    a.shapeBound B = b.shapeBound B := by
  induction a generalizing b with
  | add a₁ a₂ ih₁ ih₂ =>
    cases b <;> simp_all [SameShape, shapeBound]
    exact congrArg₂ (· + ·) (ih₁ h.1) (ih₂ h.2)
  | mul a₁ a₂ ih₁ ih₂ =>
    cases b <;> simp_all [SameShape, shapeBound]
    exact congrArg₂ (· * ·) (ih₁ h.1) (ih₂ h.2)
  | _ => cases b <;> simp_all [SameShape, shapeBound]

private theorem SymCoeff.SameShape.diffU {a b : SymCoeff n} (h : a.SameShape b) :
    a.diffU.SameShape b.diffU := by
  induction a generalizing b with
  | add a₁ a₂ ih₁ ih₂ =>
    cases b <;> simp_all [SameShape, SymCoeff.diffU]
  | mul a₁ a₂ ih₁ ih₂ =>
    cases b <;> simp_all [SameShape, SymCoeff.diffU]
  | _ => cases b <;> simp_all [SameShape, SymCoeff.diffU]

private def SymExpr.SameShape (E₁ E₂ : SymExpr n) : Prop :=
  List.Forall₂ (fun t₁ t₂ => t₁.1.SameShape t₂.1 ∧ t₁.2 = t₂.2) E₁ E₂

private theorem SymExpr.SameShape.maxDeg_eq {E₁ E₂ : SymExpr n} (h : SymExpr.SameShape E₁ E₂) :
    symExprMaxDeg E₁ = symExprMaxDeg E₂ := by
  induction h with
  | nil => rfl
  | cons hhead _ ih => simp [symExprMaxDeg, hhead.1.deg_eq, hhead.2, ih]

private theorem SymExpr.SameShape.shapeBound_eq {B : ℕ → ℝ} {E₁ E₂ : SymExpr n}
    (h : SymExpr.SameShape E₁ E₂) : symExprShapeBound B E₁ = symExprShapeBound B E₂ := by
  induction h with
  | nil => rfl
  | cons hhead _ ih => simp [symExprShapeBound, hhead.1.shapeBound_eq, hhead.2, ih]

private theorem SymExpr.SameShape.diffU {p₁ p₂ : ℝ} {E₁ E₂ : SymExpr n}
    (h : SymExpr.SameShape E₁ E₂) :
    SymExpr.SameShape (diffU_expr p₁ E₁) (diffU_expr p₂ E₂) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hhead _ ih =>
    unfold diffU_expr at ih ⊢
    rw [List.flatMap_cons, List.flatMap_cons]
    refine forall₂_append ?_ ih
    rcases hhead with ⟨h1, h2⟩
    refine List.Forall₂.cons ⟨⟨⟨⟨trivial, rfl⟩, h1⟩, h1.diffU⟩, h2⟩
      (List.Forall₂.cons ⟨⟨trivial, h1⟩, congrArg DiffOp.lapI h2⟩
        (List.Forall₂.cons ⟨⟨⟨rfl, ⟨trivial, rfl⟩⟩, h1⟩, congrArg (DiffOp.deriv (Fin.last n)) h2⟩
          List.Forall₂.nil))

private theorem initExpr_sameShape (w : Wall) (p : V (n + 1)) :
    SymExpr.SameShape (initExpr w p) (initExpr w 0) := by
  cases w
  · exact List.Forall₂.cons ⟨trivial, rfl⟩ List.Forall₂.nil
  · unfold initExpr
    refine forall₂_append (forall₂_append ?_ ?_) ?_
    · exact List.Forall₂.cons ⟨trivial, rfl⟩ (List.Forall₂.cons ⟨⟨trivial, trivial⟩, rfl⟩ List.Forall₂.nil)
    · refine List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr ?_)
      exact List.forall₂_same.mpr fun _ _ => ⟨⟨trivial, ⟨trivial, ⟨rfl, rfl⟩⟩⟩, rfl⟩
    · refine List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr ?_)
      exact List.forall₂_same.mpr fun _ _ => ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨rfl, rfl⟩⟩⟩⟩, rfl⟩

private theorem allConstLe_diffU_expr {p_last : ℝ} (hp : |p_last| ≤ 2) {E : SymExpr n}
    (hE : ∀ t ∈ E, t.1.AllConstLe 2) :
    ∀ t ∈ diffU_expr p_last E, t.1.AllConstLe 2 := by
  have hdiff_c : ∀ g : SymCoeff n, g.AllConstLe 2 → g.diffU.AllConstLe 2 := by
    intro g hg
    induction g with
    | const _ => simp [SymCoeff.diffU, SymCoeff.AllConstLe]
    | varU => simp [SymCoeff.diffU, SymCoeff.AllConstLe]
    | varW => simp [SymCoeff.diffU, SymCoeff.AllConstLe]
    | phiD _ => simp [SymCoeff.diffU, SymCoeff.AllConstLe]
    | gradPhiD _ _ => simp [SymCoeff.diffU, SymCoeff.AllConstLe]
    | add _ _ iha ihb => exact ⟨iha hg.1, ihb hg.2⟩
    | mul _ _ iha ihb => exact ⟨⟨iha hg.1, hg.2⟩, ⟨hg.1, ihb hg.2⟩⟩
  intro t ht
  rcases List.mem_flatMap.mp ht with ⟨s, hs, hts⟩
  have hs2 := hE s hs
  simp only [diffU_term, List.mem_cons, List.not_mem_nil, or_false] at hts
  rcases hts with rfl | rfl | rfl
  · refine ⟨⟨⟨?_, trivial⟩, hs2⟩, hdiff_c s.1 hs2⟩
    change ‖Complex.I * (p_last : ℂ)‖ ≤ 2
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; exact hp
  · exact ⟨trivial, hs2⟩
  · exact ⟨⟨trivial, ⟨trivial, trivial⟩⟩, hs2⟩

private theorem allConstLe_initExpr (w : Wall) {p : V (n + 1)} (hp : ‖p‖ ≤ 2) :
    ∀ t ∈ initExpr w p, t.1.AllConstLe 2 := by
  cases w
  · intro t ht; simp only [initExpr, List.mem_singleton] at ht; subst ht
    change ‖(1 : ℂ)‖ ≤ 2; norm_num
  · intro t ht
    simp only [initExpr, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at ht
    rcases ht with ((rfl | rfl) | ⟨j, _, rfl⟩) | ⟨j, _, rfl⟩
    · change ‖(p (Fin.last n) : ℂ)‖ ≤ 2
      rw [Complex.norm_real]; exact (PiLp.norm_apply_le p (Fin.last n)).trans hp
    · refine ⟨?_, trivial⟩
      change ‖(-Complex.I)‖ ≤ 2; simp
    · refine ⟨?_, ⟨trivial, trivial⟩⟩
      change ‖(-(p j.castSucc : ℂ))‖ ≤ 2
      rw [norm_neg, Complex.norm_real]; exact (PiLp.norm_apply_le p j.castSucc).trans hp
    · refine ⟨?_, ⟨trivial, ⟨trivial, trivial⟩⟩⟩
      change ‖Complex.I‖ ≤ 2; simp

/-- Uniform seminorm bound on `Btilde φ p w k` with constants depending ONLY on `(n, B, w, k)`! -/
def btildeDeg (w : Wall) (k : ℕ) : ℕ :=
  symExprMaxDeg ((diffU_expr (n := n) 0)^[k] (initExpr w 0))

def btildeConst (B : ℕ → ℝ) (w : Wall) (k : ℕ) : ℝ :=
  symExprShapeBound B ((diffU_expr (n := n) 0)^[k] (initExpr w 0))

theorem btildeConst_nonneg {B : ℕ → ℝ} (hB_nn : ∀ m, 0 ≤ B m) (w : Wall) (k : ℕ) :
    0 ≤ btildeConst (n := n) B w k :=
  symExprShapeBound_nonneg hB_nn _

theorem schwartzL2_Btilde_le {φ : V n → ℝ} (hφ : ContDiff ℝ ∞ φ) {B : ℕ → ℝ}
    (hB_nn : ∀ m, 0 ≤ B m) (hB : ∀ m x, ‖iteratedFDeriv ℝ m φ x‖ ≤ B m)
    {p : V (n + 1)} {α : ℝ} (hp_le : ‖p‖ ≤ 2) (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (hp_last : α / 2 ≤ |p (Fin.last n)|)
    (w : Wall) (k m : ℕ) (F : 𝓢(V (n + 1), ℂ)) :
    schwartzL2 m (Btilde φ p w k F) ≤
      btildeConst (n := n) B w k * (1 / α) ^ (btildeDeg (n := n) w k) *
        schwartzL2 (m + btildeDeg (n := n) w k) F := by
  have hinv_ge1 : (1 : ℝ) ≤ 1 / α := (one_le_div hα_pos).mpr hα_le
  -- General list lemma for evalExprAtZeroOp
  have hlist : ∀ (E : SymExpr n), (∀ t ∈ E, t.1.AllConstLe 2) →
      schwartzL2 m (evalExprAtZeroOp φ p E F) ≤
        symExprShapeBound B E * (1 / α) ^ (symExprMaxDeg E) *
          schwartzL2 (m + symExprMaxDeg E) F := by
    intro E hE
    induction E with
    | nil =>
      simp only [evalExprAtZeroOp, symExprShapeBound, zero_mul]
      change schwartzL2 m (0 : 𝓢(V (n + 1), ℂ)) ≤ 0
      have h0 : schwartzL2 m (0 : 𝓢(V (n + 1), ℂ)) = 0 := by
        rw [show (0 : 𝓢(V (n + 1), ℂ)) = (0 : ℂ) • (0 : 𝓢(V (n + 1), ℂ)) by simp, schwartzL2_smul, norm_zero, zero_mul]
      rw [h0]
    | cons t ts ih =>
      simp only [evalExprAtZeroOp, clm_add_apply, ContinuousLinearMap.comp_apply,
        symExprShapeBound, symExprMaxDeg]
      refine (schwartzL2_add m _ _).trans ?_
      have ht_le : schwartzL2 m (mulCoeffAtZero φ p t.1 (evalDiffOp t.2 F)) ≤
          t.1.shapeBound B * ((n + 1 : ℝ)) ^ t.2.deg * (1 / α) ^ (t.1.deg + t.2.deg) *
            schwartzL2 (m + (t.1.deg + t.2.deg)) F := by
        have h1 := schwartzL2_mulCoeffAtZero_le hφ hB_nn hB hp_le hα_pos hα_le hp_last t.1
          (hE t List.mem_cons_self) m (evalDiffOp t.2 F)
        have h2 := schwartzL2_evalDiffOp t.2 (m + t.1.deg) F
        have hpow : (1 / α) ^ t.1.deg ≤ (1 / α) ^ (t.1.deg + t.2.deg) :=
          pow_le_pow_right₀ hinv_ge1 (Nat.le_add_right _ _)
        calc schwartzL2 m (mulCoeffAtZero φ p t.1 (evalDiffOp t.2 F))
            ≤ t.1.shapeBound B * (1 / α) ^ t.1.deg * (((n + 1 : ℝ)) ^ t.2.deg * schwartzL2 (m + t.1.deg + t.2.deg) F) :=
              h1.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg (t.1.shapeBound_nonneg hB_nn) (by positivity)))
          _ = t.1.shapeBound B * ((n + 1 : ℝ)) ^ t.2.deg * (1 / α) ^ t.1.deg * schwartzL2 (m + (t.1.deg + t.2.deg)) F := by
              rw [add_assoc]; ring
          _ ≤ t.1.shapeBound B * ((n + 1 : ℝ)) ^ t.2.deg * (1 / α) ^ (t.1.deg + t.2.deg) *
                schwartzL2 (m + (t.1.deg + t.2.deg)) F :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpow (mul_nonneg (t.1.shapeBound_nonneg hB_nn) (by positivity)))
                (schwartzL2_nonneg _ _)
      have hts_le := ih fun s hs => hE s (List.mem_cons_of_mem _ hs)
      have h1' : t.1.shapeBound B * ((n + 1 : ℝ)) ^ t.2.deg * (1 / α) ^ (t.1.deg + t.2.deg) *
            schwartzL2 (m + (t.1.deg + t.2.deg)) F ≤
          t.1.shapeBound B * ((n + 1 : ℝ)) ^ t.2.deg * (1 / α) ^ max (t.1.deg + t.2.deg) (symExprMaxDeg ts) *
            schwartzL2 (m + max (t.1.deg + t.2.deg) (symExprMaxDeg ts)) F :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hinv_ge1 (le_max_left _ _))
            (mul_nonneg (t.1.shapeBound_nonneg hB_nn) (by positivity)))
          (schwartzL2_mono (Nat.add_le_add_left (le_max_left _ _) m) F)
          (schwartzL2_nonneg _ _)
          (mul_nonneg (mul_nonneg (t.1.shapeBound_nonneg hB_nn) (by positivity)) (by positivity))
      have h2' : symExprShapeBound B ts * (1 / α) ^ symExprMaxDeg ts * schwartzL2 (m + symExprMaxDeg ts) F ≤
          symExprShapeBound B ts * (1 / α) ^ max (t.1.deg + t.2.deg) (symExprMaxDeg ts) *
            schwartzL2 (m + max (t.1.deg + t.2.deg) (symExprMaxDeg ts)) F :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hinv_ge1 (le_max_right _ _))
            (symExprShapeBound_nonneg hB_nn ts))
          (schwartzL2_mono (Nat.add_le_add_left (le_max_right _ _) m) F)
          (schwartzL2_nonneg _ _)
          (mul_nonneg (symExprShapeBound_nonneg hB_nn ts) (by positivity))
      linarith
  -- Apply hlist to E = (diffU_expr p_last)^[k] (initExpr w p)
  have hplast : |p (Fin.last n)| ≤ 2 :=
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p (Fin.last n) : |p (Fin.last n)| ≤ ‖p‖).trans hp_le
  have hall : ∀ r : ℕ, ∀ t ∈ (diffU_expr (p (Fin.last n)))^[r] (initExpr w p), t.1.AllConstLe 2 := by
    intro r
    induction r with
    | zero => exact allConstLe_initExpr w hp_le
    | succ r ih => rw [Function.iterate_succ_apply']; exact allConstLe_diffU_expr hplast ih
  have hshape : ∀ r : ℕ,
      SymExpr.SameShape ((diffU_expr (p (Fin.last n)))^[r] (initExpr w p))
        ((diffU_expr (n := n) 0)^[r] (initExpr w 0)) := by
    intro r
    induction r with
    | zero => exact initExpr_sameShape w p
    | succ r ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact ih.diffU
  unfold Btilde
  rw [clm_smul_apply, schwartzL2_smul]
  have hfac : ‖((1 / (Nat.factorial k : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by exact_mod_cast Nat.factorial_pos k) (by positivity)
  refine (mul_le_mul_of_nonneg_right hfac (schwartzL2_nonneg _ _)).trans ?_
  rw [one_mul]
  have hmain := hlist _ (hall k)
  rw [(hshape k).shapeBound_eq, (hshape k).maxDeg_eq] at hmain
  exact hmain

/-- Exact quadratic phase multiplier `Z ↦ exp(2 i p_minus_last φ_0(vOfZ p_plus Z))` on `𝓢(V (n + 1), ℂ)`. -/
def quadPhaseMat (φ : V n → ℝ) (p_minus : V (n + 1)) (a b : Fin (n + 1)) : ℝ :=
  let p_plus := reflectLast n p_minus
  let c : Fin n → Fin (n + 1) → ℝ := fun j k =>
    if k = j.castSucc then 1
    else if k = Fin.last n then -(p_plus j.castSucc / p_plus (Fin.last n))
    else 0
  p_minus (Fin.last n) *
    ∑ i : Fin n, ∑ j : Fin n, iteratedFDeriv ℝ 2 φ 0 ![axis i, axis j] * c i a * c j b

def quadPhaseFn (φ : V n → ℝ) (p_minus : V (n + 1)) (Z : V (n + 1)) : ℂ :=
  Complex.exp (Complex.I * ((∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
    quadPhaseMat φ p_minus a b * inner ℝ Z (axis a) * inner ℝ Z (axis b) : ℝ) : ℂ))

theorem quadPhaseFn_eq_phi0 (φ : V n → ℝ) (p_minus : V (n + 1)) (Z : V (n + 1)) :
    quadPhaseFn φ p_minus Z =
      Complex.exp (Complex.I * ((2 * p_minus (Fin.last n) * phiScaled φ 0 (vOfZ (reflectLast n p_minus) Z) : ℝ) : ℂ)) := by
  unfold quadPhaseFn
  congr 2
  set p_plus := reflectLast n p_minus
  let c : Fin n → Fin (n + 1) → ℝ := fun j k =>
    if k = j.castSucc then 1
    else if k = Fin.last n then -(p_plus j.castSucc / p_plus (Fin.last n))
    else 0
  have hv_coord : ∀ j : Fin n, vOfZ p_plus Z j = ∑ a : Fin (n + 1), c j a * inner ℝ Z (axis a) := fun j => by
    rw [Fin.sum_univ_castSucc]
    have hlast : c j (Fin.last n) * inner ℝ Z (axis (Fin.last n)) =
        -(p_plus j.castSucc / p_plus (Fin.last n)) * Z (Fin.last n) := by
      simp only [c, (Fin.castSucc_ne_last j).symm, ↓reduceIte, axis, EuclideanSpace.inner_single_right, one_mul,
        starRingEnd_apply, star_trivial]
    have hcast : ∑ k : Fin n, c j k.castSucc * inner ℝ Z (axis k.castSucc) = Z j.castSucc := by
      have hterm : ∀ k : Fin n, c j k.castSucc * inner ℝ Z (axis k.castSucc) = if k = j then Z j.castSucc else 0 := fun k => by
        by_cases hk : k = j
        · subst hk; simp [c, axis, EuclideanSpace.inner_single_right]
        · have hne1 : k.castSucc ≠ j.castSucc := fun h => hk (Fin.castSucc_inj.mp h)
          have hne2 : k.castSucc ≠ Fin.last n := Fin.castSucc_ne_last k
          simp [c, hne1, hne2, hk]
      simp_rw [hterm]
      simp
    rw [hcast, hlast]
    have hsuc : (Fin.last n).succAbove j = j.castSucc := congrFun Fin.succAbove_last j
    simp only [vOfZ, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, projV, hsuc]
    ring
  have hphi0 : 2 * phiScaled φ 0 (vOfZ p_plus Z) =
      ∑ i : Fin n, ∑ j : Fin n, iteratedFDeriv ℝ 2 φ 0 ![axis i, axis j] *
        vOfZ p_plus Z i * vOfZ p_plus Z j := by
    rw [phiScaled, phiScaledDeriv_zero]
    have hcoeff : 2 * (1 / (((0 : ℕ) : ℝ) + 1) / (((0 : ℕ) : ℝ) + 2)) = 1 := by norm_num
    have hmul : 2 * ((1 / ((((0 : ℕ) : ℝ) + 1) * (((0 : ℕ) : ℝ) + 2))) *
        iteratedFDeriv ℝ 2 φ 0 (fun _ => vOfZ p_plus Z)) =
        iteratedFDeriv ℝ 2 φ 0 (fun _ => vOfZ p_plus Z) := by ring
    rw [hmul, multilinear_apply_const_eq_sum (iteratedFDeriv ℝ 2 φ 0) (vOfZ p_plus Z)]
    -- Reindex Fin 2 → Fin n as Fin n × Fin n
    let e : (Fin n × Fin n) ≃ (Fin 2 → Fin n) :=
      { toFun := fun p => ![p.1, p.2]
        invFun := fun α => (α 0, α 1)
        left_inv := fun ⟨a, b⟩ => rfl
        right_inv := fun α => by ext r; fin_cases r <;> rfl }
    rw [← e.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hfun : (fun r : Fin 2 => axis (e (i, j) r)) = ![axis i, axis j] := by
      ext r; fin_cases r <;> rfl
    rw [hfun, Fin.prod_univ_two]
    simp only [e, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  congr 1
  rw [mul_assoc, mul_left_comm, hphi0]
  simp only [quadPhaseMat]
  simp_rw [hv_coord]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs =>
    rw [Finset.sum_comm]
  -- Both sides are identical quadruple sums over a, b : Fin (n+1) and i, j : Fin n
  have hlhs : (∑ b : Fin (n + 1), ∑ a : Fin (n + 1),
        ∑ i : Fin n, ∑ j : Fin n, p_minus (Fin.last n) *
          (iteratedFDeriv ℝ 2 φ 0 ![axis i, axis j] * c i a * c j b) *
          inner ℝ Z (axis a) * inner ℝ Z (axis b)) =
      (∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        p_minus (Fin.last n) * (iteratedFDeriv ℝ 2 φ 0 ![axis i, axis j] *
          (c i a * inner ℝ Z (axis a)) * (c j b * inner ℝ Z (axis b)))) := by
    rw [Finset.sum_comm]
    trans (∑ a : Fin (n + 1), ∑ i : Fin n, ∑ b : Fin (n + 1), ∑ j : Fin n,
        p_minus (Fin.last n) * (iteratedFDeriv ℝ 2 φ 0 ![axis i, axis j] *
          (c i a * inner ℝ Z (axis a)) * (c j b * inner ℝ Z (axis b))))
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun j _ => by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hswap : (∑ a : Fin (n + 1), ∑ b : Fin (n + 1), ∑ j : Fin n,
          p_minus (Fin.last n) * (iteratedFDeriv ℝ 2 φ 0 ![axis i, axis j] *
            (c i a * inner ℝ Z (axis a)) * (c j b * inner ℝ Z (axis b)))) =
        ∑ a : Fin (n + 1), ∑ j : Fin n, ∑ b : Fin (n + 1),
          p_minus (Fin.last n) * (iteratedFDeriv ℝ 2 φ 0 ![axis i, axis j] *
            (c i a * inner ℝ Z (axis a)) * (c j b * inner ℝ Z (axis b))) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
      rw [hswap]
      exact Finset.sum_comm
  have hrhs : (∑ j : Fin n, ∑ i : Fin n, ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        p_minus (Fin.last n) * (iteratedFDeriv ℝ 2 φ 0 ![axis i, axis j] *
          (c i a * inner ℝ Z (axis a)) * (c j b * inner ℝ Z (axis b)))) =
      (∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        p_minus (Fin.last n) * (iteratedFDeriv ℝ 2 φ 0 ![axis i, axis j] *
          (c i a * inner ℝ Z (axis a)) * (c j b * inner ℝ Z (axis b)))) := Finset.sum_comm
  have hlhs_eq : (∑ b : Fin (n + 1), ∑ a : Fin (n + 1),
      p_minus (Fin.last n) * (∑ i : Fin n, ∑ j : Fin n,
        iteratedFDeriv ℝ 2 φ 0 ![axis i, axis j] * c i a * c j b) *
        inner ℝ Z (axis a) * inner ℝ Z (axis b)) =
      ∑ b : Fin (n + 1), ∑ a : Fin (n + 1), ∑ i : Fin n, ∑ j : Fin n,
        p_minus (Fin.last n) * (iteratedFDeriv ℝ 2 φ 0 ![axis i, axis j] * c i a * c j b) *
          inner ℝ Z (axis a) * inner ℝ Z (axis b) := by
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    simp_rw [Finset.mul_sum, Finset.sum_mul]
  have hrhs_eq : (∑ j : Fin n, ∑ i : Fin n, p_minus (Fin.last n) *
      (iteratedFDeriv ℝ 2 φ 0 ![axis i, axis j] * (∑ a : Fin (n + 1), c i a * inner ℝ Z (axis a)) *
        ∑ b : Fin (n + 1), c j b * inner ℝ Z (axis b))) =
      ∑ j : Fin n, ∑ i : Fin n, ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        p_minus (Fin.last n) * (iteratedFDeriv ℝ 2 φ 0 ![axis i, axis j] *
          (c i a * inner ℝ Z (axis a)) * (c j b * inner ℝ Z (axis b))) := by
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  have hcomb : (∑ b : Fin (n + 1), ∑ a : Fin (n + 1),
      p_minus (Fin.last n) * (∑ i : Fin n, ∑ j : Fin n,
        iteratedFDeriv ℝ 2 φ 0 ![axis i, axis j] * c i a * c j b) *
        inner ℝ Z (axis a) * inner ℝ Z (axis b)) =
      ∑ j : Fin n, ∑ i : Fin n, p_minus (Fin.last n) *
        (iteratedFDeriv ℝ 2 φ 0 ![axis i, axis j] * (∑ a : Fin (n + 1), c i a * inner ℝ Z (axis a)) *
          ∑ b : Fin (n + 1), c j b * inner ℝ Z (axis b)) := by
    rw [hlhs_eq, hrhs_eq, hlhs, ← hrhs]
  simpa only [Finset.mul_sum, Finset.sum_mul, mul_assoc] using hcomb

def quadPhaseOp (φ : V n → ℝ) (p_minus : V (n + 1)) : 𝓢(V (n + 1), ℂ) →L[ℂ] 𝓢(V (n + 1), ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (quadPhaseFn φ p_minus)

theorem quadPhaseOp_apply (φ : V n → ℝ) (p_minus : V (n + 1)) (F : 𝓢(V (n + 1), ℂ)) (Z : V (n + 1)) :
    quadPhaseOp φ p_minus F Z =
      Complex.exp (Complex.I * ((2 * p_minus (Fin.last n) * phiScaled φ 0 (vOfZ (reflectLast n p_minus) Z) : ℝ) : ℂ)) *
        F Z := by
  have hQ_tg : Function.HasTemperateGrowth (quadPhaseFn φ p_minus) := by
    refine hasTemperateGrowth_cexp_I_comp ?_
    refine Function.HasTemperateGrowth.sum fun a _ => Function.HasTemperateGrowth.sum fun b _ => ?_
    exact ((Function.HasTemperateGrowth.const _).mul
      ((innerSL ℝ).flip (axis a)).hasTemperateGrowth).mul ((innerSL ℝ).flip (axis b)).hasTemperateGrowth
  unfold quadPhaseOp
  rw [SchwartzMap.smulLeftCLM_apply_apply hQ_tg, smul_eq_mul, quadPhaseFn_eq_phi0]

theorem schwartzL2_quadPhaseOp_le {φ : V n → ℝ} {B : ℕ → ℝ} (hB_nn : ∀ m, 0 ≤ B m)
    (hB : ∀ m x, ‖iteratedFDeriv ℝ m φ x‖ ≤ B m)
    {p_minus : V (n + 1)} {α : ℝ} (hp_le : ‖p_minus‖ ≤ 2) (hα_pos : 0 < α) (_hα_le : α ≤ 1)
    (hp_last : α / 2 ≤ |p_minus (Fin.last n)|) (k : ℕ) (F : 𝓢(V (n + 1), ℂ)) :
    schwartzL2 k (quadPhaseOp φ p_minus F) ≤
      (1 + 16 * (n + 1 : ℝ) * (n : ℝ) ^ 2 * B 2 / α) ^ k * schwartzL2 k F := by
  let C_M : ℝ := 8 * (n : ℝ) ^ 2 * B 2 / α
  have hCM_nn : 0 ≤ C_M := div_nonneg (mul_nonneg (by positivity) (hB_nn 2)) hα_pos.le
  have hM : ∀ a b : Fin (n + 1), |quadPhaseMat φ p_minus a b| ≤ C_M := by
    intro a b
    unfold quadPhaseMat
    dsimp only
    set p_plus := reflectLast n p_minus
    have hpm_le : |p_minus (Fin.last n)| ≤ 2 :=
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p_minus (Fin.last n) : |p_minus (Fin.last n)| ≤ ‖p_minus‖).trans hp_le
    have hpp_last : |p_plus (Fin.last n)| = |p_minus (Fin.last n)| := by simp [p_plus]
    have hpm_pos : 0 < |p_minus (Fin.last n)| := by linarith
    have hc_le : ∀ (j : Fin n) (k : Fin (n + 1)),
        |if k = j.castSucc then (1 : ℝ)
         else if k = Fin.last n then -(p_plus j.castSucc / p_plus (Fin.last n))
         else 0| ≤ 2 / |p_minus (Fin.last n)| := fun j k => by
      split_ifs with h1 h2
      · rw [abs_one]; exact (one_le_div hpm_pos).mpr hpm_le
      · rw [abs_neg, abs_div, hpp_last]
        have hpj : |p_plus j.castSucc| ≤ 2 := by
          have : p_plus j.castSucc = p_minus j.castSucc := reflectLast_apply_castSucc p_minus j
          rw [this]
          exact (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p_minus j.castSucc : |p_minus j.castSucc| ≤ ‖p_minus‖).trans hp_le
        exact div_le_div_of_nonneg_right hpj hpm_pos.le
      · rw [abs_zero]; positivity
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)).trans ?_
    have hterm : ∀ i j : Fin n,
        |iteratedFDeriv ℝ 2 φ 0 ![axis i, axis j] *
          (if a = i.castSucc then (1 : ℝ) else if a = Fin.last n then -(p_plus i.castSucc / p_plus (Fin.last n)) else 0) *
          (if b = j.castSucc then (1 : ℝ) else if b = Fin.last n then -(p_plus j.castSucc / p_plus (Fin.last n)) else 0)| ≤
          B 2 * (4 / |p_minus (Fin.last n)| ^ 2) := fun i j => by
      rw [abs_mul, abs_mul]
      have hD : |iteratedFDeriv ℝ 2 φ 0 ![axis i, axis j]| ≤ B 2 := by
        have h1 := (iteratedFDeriv ℝ 2 φ 0).le_opNorm ![axis i, axis j]
        simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          axis, EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs] at h1
        exact h1.trans (hB 2 0)
      calc _ ≤ B 2 * (2 / |p_minus (Fin.last n)|) * (2 / |p_minus (Fin.last n)|) :=
            mul_le_mul (mul_le_mul hD (hc_le i a) (abs_nonneg _) (hB_nn 2)) (hc_le j b)
              (abs_nonneg _) (mul_nonneg (hB_nn 2) (by positivity))
        _ = B 2 * (4 / |p_minus (Fin.last n)| ^ 2) := by ring
    have hsum_le : ∑ i : Fin n, |∑ j : Fin n,
          iteratedFDeriv ℝ 2 φ 0 ![axis i, axis j] *
            (if a = i.castSucc then (1 : ℝ) else if a = Fin.last n then -(p_plus i.castSucc / p_plus (Fin.last n)) else 0) *
            (if b = j.castSucc then (1 : ℝ) else if b = Fin.last n then -(p_plus j.castSucc / p_plus (Fin.last n)) else 0)| ≤
        (n : ℝ) ^ 2 * (B 2 * (4 / |p_minus (Fin.last n)| ^ 2)) := by
      calc _ ≤ ∑ i : Fin n, ∑ j : Fin n, (B 2 * (4 / |p_minus (Fin.last n)| ^ 2)) :=
            Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun j _ => hterm i j)
        _ = (n : ℝ) ^ 2 * (B 2 * (4 / |p_minus (Fin.last n)| ^ 2)) := by
            simp [Finset.sum_const, Finset.card_univ]; ring
    calc |p_minus (Fin.last n)| * ∑ i : Fin n, |∑ j : Fin n,
            iteratedFDeriv ℝ 2 φ 0 ![axis i, axis j] *
              (if a = i.castSucc then (1 : ℝ) else if a = Fin.last n then -(p_plus i.castSucc / p_plus (Fin.last n)) else 0) *
              (if b = j.castSucc then (1 : ℝ) else if b = Fin.last n then -(p_plus j.castSucc / p_plus (Fin.last n)) else 0)|
        ≤ |p_minus (Fin.last n)| * ((n : ℝ) ^ 2 * (B 2 * (4 / |p_minus (Fin.last n)| ^ 2))) :=
          mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
      _ = 4 * (n : ℝ) ^ 2 * B 2 / |p_minus (Fin.last n)| := by field_simp [hpm_pos.ne']
      _ ≤ 8 * (n : ℝ) ^ 2 * B 2 / α := by
          rw [div_le_div_iff₀ hpm_pos hα_pos]
          have hnn : 0 ≤ (n : ℝ) ^ 2 * B 2 := mul_nonneg (sq_nonneg _) (hB_nn 2)
          nlinarith
  have hq := schwartzL2_quadPhase (quadPhaseMat φ p_minus) hCM_nn hM k F
  have hfac : 1 + 2 * ((n + 1 : ℕ) : ℝ) * C_M = 1 + 16 * (n + 1 : ℝ) * (n : ℝ) ^ 2 * B 2 / α := by
    dsimp only [C_M]; push_cast; ring
  rw [hfac] at hq
  exact hq

/-- Recursive outgoing wave-packet profiles `F⁺_0, ..., F⁺_K` solving `eq:recursive`! -/
def reflectProfilesAux (φ : V n → ℝ) (p_minus : V (n + 1)) (w : Wall) (K : ℕ)
    (F_minus : Fin (K + 1) → 𝓢(V (n + 1), ℂ)) : ∀ (j : ℕ), j ≤ K → 𝓢(V (n + 1), ℂ) :=
  fun j hj =>
    let p_plus := reflectLast n p_minus
    let J := (reflectLast n).toContinuousLinearEquiv
    let Q := quadPhaseOp φ p_minus
    let R0 : 𝓢(V (n + 1), ℂ) :=
      wallReflectSign w • Q (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ J (F_minus ⟨j, Nat.lt_succ_of_le hj⟩))
    let lower : 𝓢(V (n + 1), ℂ) :=
      ∑ r : Fin j,
        (Q (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ J
            (Btilde φ p_minus w (j - r.1) (F_minus ⟨r.1, by omega⟩))) +
          Btilde φ p_plus w (j - r.1) (reflectProfilesAux φ p_minus w K F_minus r.1 (by omega)))
    R0 - (wallChi w p_plus)⁻¹ • lower

def reflectProfiles (φ : V n → ℝ) (p_minus : V (n + 1)) (w : Wall) (K : ℕ)
    (F_minus : Fin (K + 1) → 𝓢(V (n + 1), ℂ)) : Fin (K + 1) → 𝓢(V (n + 1), ℂ) :=
  fun j => reflectProfilesAux φ p_minus w K F_minus j.1 (Nat.lt_succ_iff.mp j.2)

/-- **Exact Taylor Cancellation (`eq:recursive`)**: for every `j ≤ K`, the total order-`j`
Taylor coefficient of `∑_{r=0}^j (P_{p⁻, u} F⁻_r + P_{p⁺, u} F⁺_r)` vanishes identically! -/
theorem reflectProfiles_cancel {φ : V n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {p_minus : V (n + 1)} (hp : p_minus (Fin.last n) ≠ 0) (w : Wall) (K : ℕ)
    (F_minus : Fin (K + 1) → 𝓢(V (n + 1), ℂ)) (j : Fin (K + 1)) (v : V n) (t : ℝ) :
    let p_plus := reflectLast n p_minus
    let F_plus := reflectProfiles φ p_minus w K F_minus
    ∑ r : Fin (j.1 + 1),
      ((1 / (Nat.factorial (j.1 - r.1) : ℝ) : ℝ) : ℂ) *
        (iteratedDeriv (j.1 - r.1) (fun u => evalExpr φ p_minus (initExpr w p_minus) (F_minus ⟨r.1, by omega⟩) u v t) 0 +
         iteratedDeriv (j.1 - r.1) (fun u => evalExpr φ p_plus (initExpr w p_plus) (F_plus ⟨r.1, by omega⟩) u v t) 0) = 0 := by
  intro p_plus F_plus
  have hp_plus : p_plus (Fin.last n) ≠ 0 := by simp [p_plus, hp]
  have hchi_ne : wallChi w p_plus ≠ 0 := by
    cases w
    · simp [wallChi]
    · exact Complex.ofReal_ne_zero.mpr hp_plus
  -- Rewrite each term via Btilde_eq_taylor_coeff
  have hterm : ∀ r : Fin (j.1 + 1),
      ((1 / (Nat.factorial (j.1 - r.1) : ℝ) : ℝ) : ℂ) *
        (iteratedDeriv (j.1 - r.1) (fun u => evalExpr φ p_minus (initExpr w p_minus) (F_minus ⟨r.1, by omega⟩) u v t) 0 +
         iteratedDeriv (j.1 - r.1) (fun u => evalExpr φ p_plus (initExpr w p_plus) (F_plus ⟨r.1, by omega⟩) u v t) 0) =
      Complex.exp (Complex.I * ((p_plus (Fin.last n) * phiScaled φ 0 v : ℝ) : ℂ)) *
        (quadPhaseOp φ p_minus (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (reflectLast n).toContinuousLinearEquiv
            (Btilde φ p_minus w (j.1 - r.1) (F_minus ⟨r.1, by omega⟩))) (linSub p_plus v t) +
          Btilde φ p_plus w (j.1 - r.1) (F_plus ⟨r.1, by omega⟩) (linSub p_plus v t)) := fun r => by
    rw [mul_add, ← Btilde_eq_taylor_coeff hφ hp w (j.1 - r.1), ← Btilde_eq_taylor_coeff hφ hp_plus w (j.1 - r.1)]
    rw [quadPhaseOp_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      show (reflectLast n).toContinuousLinearEquiv (linSub p_plus v t) = linSub p_minus v t by
        change reflectLast n (linSub (reflectLast n p_minus) v t) = linSub p_minus v t
        rw [linSub_reflectLast, reflectLast_invol]]
    rw [vOfZ_linSub hp_plus v t, mul_add]
    congr 1
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    have hp_eq : p_plus (Fin.last n) = -p_minus (Fin.last n) := reflectLast_apply_last p_minus
    rw [hp_eq]; push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum]
  suffices hsum0 : ∑ r : Fin (j.1 + 1),
      (quadPhaseOp φ p_minus (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (reflectLast n).toContinuousLinearEquiv
          (Btilde φ p_minus w (j.1 - r.1) (F_minus ⟨r.1, by omega⟩))) (linSub p_plus v t) +
        Btilde φ p_plus w (j.1 - r.1) (F_plus ⟨r.1, by omega⟩) (linSub p_plus v t)) = 0 by
    rw [hsum0, mul_zero]
  rw [Fin.sum_univ_castSucc]
  -- Evaluate the last term (r = Fin.last j.1, so j.1 - r.1 = 0)
  have hlast_minus : Btilde φ p_minus w (j.1 - j.1) (F_minus j) = wallChi w p_minus • F_minus j := by
    rw [Nat.sub_self]; exact Btilde_zero φ p_minus w (F_minus j)
  have hlast_plus : Btilde φ p_plus w (j.1 - j.1) (F_plus j) = wallChi w p_plus • F_plus j := by
    rw [Nat.sub_self]; exact Btilde_zero φ p_plus w (F_plus j)
  have hF_def : F_plus j =
      wallReflectSign w • quadPhaseOp φ p_minus
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (reflectLast n).toContinuousLinearEquiv (F_minus j)) -
      (wallChi w p_plus)⁻¹ • ∑ r : Fin j.1,
        (quadPhaseOp φ p_minus (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (reflectLast n).toContinuousLinearEquiv
            (Btilde φ p_minus w (j.1 - r.1) (F_minus ⟨r.1, by omega⟩))) +
          Btilde φ p_plus w (j.1 - r.1) (F_plus ⟨r.1, by omega⟩)) := by
    change reflectProfilesAux φ p_minus w K F_minus j.1 (Nat.lt_succ_iff.mp j.2) = _
    rw [reflectProfilesAux]
    rfl
  -- Expand wallChi w p_plus * (F_plus j) (linSub p_plus v t)
  simp only [Fin.val_last, Fin.val_castSucc]
  have hfin_j : (⟨j.1, by omega⟩ : Fin (K + 1)) = j := Fin.ext rfl
  rw [hfin_j, hlast_minus, hlast_plus, map_smul, map_smul, smul_apply, smul_apply,
    hF_def, sub_apply, smul_apply, smul_apply, sum_apply]
  simp only [add_apply, smul_eq_mul]
  have hsign : wallChi w p_plus * wallReflectSign w = -wallChi w p_minus := by
    rw [← neg_wallChi_div w hp]
    change wallChi w p_plus * (-wallChi w p_minus / wallChi w p_plus) = -wallChi w p_minus
    field_simp [hchi_ne]
  have hinv_cancel : wallChi w p_plus * (wallChi w p_plus)⁻¹ = 1 := mul_inv_cancel₀ hchi_ne
  calc ∑ x : Fin j.1,
          (quadPhaseOp φ p_minus (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (reflectLast n).toContinuousLinearEquiv
              (Btilde φ p_minus w (j.1 - x.1) (F_minus ⟨x.1, by omega⟩))) (linSub p_plus v t) +
            Btilde φ p_plus w (j.1 - x.1) (F_plus ⟨x.1, by omega⟩) (linSub p_plus v t)) +
        (wallChi w p_minus * quadPhaseOp φ p_minus
            (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (reflectLast n).toContinuousLinearEquiv (F_minus j))
            (linSub p_plus v t) +
          wallChi w p_plus * (wallReflectSign w * quadPhaseOp φ p_minus
            (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (reflectLast n).toContinuousLinearEquiv (F_minus j))
            (linSub p_plus v t) -
            (wallChi w p_plus)⁻¹ * ∑ x : Fin j.1,
              (quadPhaseOp φ p_minus (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (reflectLast n).toContinuousLinearEquiv
                  (Btilde φ p_minus w (j.1 - x.1) (F_minus ⟨x.1, by omega⟩))) (linSub p_plus v t) +
                Btilde φ p_plus w (j.1 - x.1) (F_plus ⟨x.1, by omega⟩) (linSub p_plus v t))))
      = ∑ x : Fin j.1,
          (quadPhaseOp φ p_minus (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (reflectLast n).toContinuousLinearEquiv
              (Btilde φ p_minus w (j.1 - x.1) (F_minus ⟨x.1, by omega⟩))) (linSub p_plus v t) +
            Btilde φ p_plus w (j.1 - x.1) (F_plus ⟨x.1, by omega⟩) (linSub p_plus v t)) +
        (wallChi w p_minus * quadPhaseOp φ p_minus
            (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (reflectLast n).toContinuousLinearEquiv (F_minus j))
            (linSub p_plus v t) +
          ((wallChi w p_plus * wallReflectSign w) * quadPhaseOp φ p_minus
            (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (reflectLast n).toContinuousLinearEquiv (F_minus j))
            (linSub p_plus v t) -
            (wallChi w p_plus * (wallChi w p_plus)⁻¹) * ∑ x : Fin j.1,
              (quadPhaseOp φ p_minus (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (reflectLast n).toContinuousLinearEquiv
                  (Btilde φ p_minus w (j.1 - x.1) (F_minus ⟨x.1, by omega⟩))) (linSub p_plus v t) +
                Btilde φ p_plus w (j.1 - x.1) (F_plus ⟨x.1, by omega⟩) (linSub p_plus v t)))) := by ring
    _ = 0 := by rw [hsign, hinv_cancel]; ring

/-- Graded seminorm `N(F) = ∑_{j=0}^K schwartzL2 (m₀ + (K - j) * A_K) (F j)` (Section 11.2)! -/
def stepLoss (w : Wall) (K : ℕ) : ℕ :=
  (Finset.range (K + 1)).sup (fun k => btildeDeg (n := n) w k)

def gradedNorm (K m₀ A_K : ℕ) (F : Fin (K + 1) → 𝓢(V (n + 1), ℂ)) : ℝ :=
  ∑ j : Fin (K + 1), schwartzL2 (m₀ + (K - j.1) * A_K) (F j)

theorem gradedNorm_nonneg (K m₀ A_K : ℕ) (F : Fin (K + 1) → 𝓢(V (n + 1), ℂ)) :
    0 ≤ gradedNorm K m₀ A_K F :=
  Finset.sum_nonneg fun _ _ => schwartzL2_nonneg _ _

theorem schwartzL2_le_gradedNorm (K m₀ A_K : ℕ) (F : Fin (K + 1) → 𝓢(V (n + 1), ℂ))
    (j : Fin (K + 1)) {m : ℕ} (hm : m ≤ m₀ + (K - j.1) * A_K) :
    schwartzL2 m (F j) ≤ gradedNorm K m₀ A_K F :=
  (schwartzL2_mono hm (F j)).trans
    (Finset.single_le_sum (f := fun r : Fin (K + 1) => schwartzL2 (m₀ + (K - r.1) * A_K) (F r))
      (fun r _ => schwartzL2_nonneg _ (F r)) (Finset.mem_univ j))

/-- **Single-Hit Graded Seminorm Step (`N_i ≤ C * α^{-P} * N_{i-1}` in Section 11.2)**:
for fixed `(n, B, w, K, m₀)`, there exist universal `C_hit ≥ 1` and `P_hit : ℕ` (independent of
`p_minus`, `φ`, `α`, `F_minus`) such that
`gradedNorm K m₀ (stepLoss w K) (reflectProfiles φ p_minus w K F_minus) ≤ C_hit * α⁻¹ ^ P_hit * gradedNorm K m₀ (stepLoss w K) F_minus`! -/
theorem exists_gradedNorm_reflectProfiles_bound (B : ℕ → ℝ) (hB_nn : ∀ m, 0 ≤ B m)
    (w : Wall) (K m₀ : ℕ) :
    ∃ (C_hit : ℝ) (P_hit : ℕ), 1 ≤ C_hit ∧
      ∀ {φ : V n → ℝ}, ContDiff ℝ ∞ φ → (∀ m x, ‖iteratedFDeriv ℝ m φ x‖ ≤ B m) →
      ∀ {p_minus : V (n + 1)} {α : ℝ}, ‖p_minus‖ ≤ 2 → 0 < α → α ≤ 1 → α / 2 ≤ |p_minus (Fin.last n)| →
      ∀ (F_minus : Fin (K + 1) → 𝓢(V (n + 1), ℂ)),
        gradedNorm K m₀ (stepLoss (n := n) w K) (reflectProfiles φ p_minus w K F_minus) ≤
          C_hit * (1 / α) ^ P_hit * gradedNorm K m₀ (stepLoss (n := n) w K) F_minus := by
  let A_K : ℕ := stepLoss (n := n) w K
  let M_ord : ℕ := m₀ + K * A_K
  let C_J : ℝ := (1 + (n + 1 : ℝ)) ^ M_ord
  let C_Q : ℝ := (1 + 16 * (n + 1 : ℝ) * (n : ℝ) ^ 2 * B 2) ^ M_ord
  let C_Bmax : ℝ := (Finset.range (K + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos K)⟩
    (fun k => btildeConst (n := n) B w k)
  have hCJ : 1 ≤ C_J := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hCQ : 1 ≤ C_Q := one_le_pow₀ (by
    have : 0 ≤ 16 * (n + 1 : ℝ) * (n : ℝ) ^ 2 * B 2 := mul_nonneg (by positivity) (hB_nn 2)
    linarith)
  have hCB_nn : 0 ≤ C_Bmax :=
    (btildeConst_nonneg hB_nn w 0).trans (Finset.le_sup' (fun k => btildeConst (n := n) B w k)
      (Finset.mem_range.mpr (Nat.succ_pos K)))
  -- Single-step base factor for each j: C_step * (1/α)^P_step
  let C_step : ℝ := max 1 (C_Q * C_J + 2 * (K + 1 : ℝ) * (C_Q * C_J + 1) * C_Bmax)
  let P_step : ℕ := M_ord + A_K + 1
  have hCstep : 1 ≤ C_step := le_max_left _ _
  -- By strong induction on j ≤ K, schwartzL2 (m₀ + (K - j) * A_K) (F⁺_j) ≤ C_step^(j + 1) * (1/α)^((j + 1) * P_step) * gradedNorm F⁻
  refine ⟨(K + 1 : ℝ) * C_step ^ (K + 1), (K + 1) * P_step, ?_, ?_⟩
  · have hK1 : (1 : ℝ) ≤ (K + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) K]
    have hpow : 1 ≤ C_step ^ (K + 1) := one_le_pow₀ hCstep
    nlinarith
  · intro φ hφ hB p_minus α hp_le hα_pos hα_le hp_last F_minus
    set p_plus := reflectLast n p_minus
    have hpp_le : ‖p_plus‖ ≤ 2 := by rw [(reflectLast n).norm_map]; exact hp_le
    have hpp_last : α / 2 ≤ |p_plus (Fin.last n)| := by simp [p_plus, hp_last]
    have hinv_ge1 : (1 : ℝ) ≤ 1 / α := (one_le_div hα_pos).mpr hα_le
    have hchi_inv : ‖(wallChi w p_plus)⁻¹‖ ≤ 2 * (1 / α) := by
      cases w
      · simp only [wallChi, inv_one, norm_one]; linarith
      · simp only [wallChi, norm_inv, Complex.norm_real, Real.norm_eq_abs]
        have hpos : 0 < |p_plus (Fin.last n)| := by linarith
        rw [inv_le_iff_one_le_mul₀ hpos]
        have : 1 ≤ 2 * (1 / α) * (α / 2) := by field_simp [hα_pos.ne']; linarith
        nlinarith [inv_pos.mpr hα_pos]
    -- Uniform bound on quadPhaseOp and reflectLast for any order m ≤ M_ord
    have hQ_le : ∀ {m : ℕ}, m ≤ M_ord → ∀ H : 𝓢(V (n + 1), ℂ),
        schwartzL2 m (quadPhaseOp φ p_minus H) ≤ C_Q * (1 / α) ^ M_ord * schwartzL2 m H := fun {m} hm H => by
      have h1 := schwartzL2_quadPhaseOp_le hB_nn hB hp_le hα_pos hα_le hp_last m H
      have hbase : 1 + 16 * (n + 1 : ℝ) * (n : ℝ) ^ 2 * B 2 / α ≤
          (1 + 16 * (n + 1 : ℝ) * (n : ℝ) ^ 2 * B 2) * (1 / α) := by
        have hnn : 0 ≤ 16 * (n + 1 : ℝ) * (n : ℝ) ^ 2 * B 2 := mul_nonneg (by positivity) (hB_nn 2)
        have : 16 * (n + 1 : ℝ) * (n : ℝ) ^ 2 * B 2 / α = (16 * (n + 1 : ℝ) * (n : ℝ) ^ 2 * B 2) * (1 / α) := by ring
        rw [this]; nlinarith
      have hpow1 : (1 + 16 * (n + 1 : ℝ) * (n : ℝ) ^ 2 * B 2 / α) ^ m ≤
          ((1 + 16 * (n + 1 : ℝ) * (n : ℝ) ^ 2 * B 2) * (1 / α)) ^ m :=
        pow_le_pow_left₀ (by
          have : 0 ≤ 16 * (n + 1 : ℝ) * (n : ℝ) ^ 2 * B 2 / α :=
            div_nonneg (mul_nonneg (by positivity) (hB_nn 2)) hα_pos.le
          linarith) hbase m
      have hpow2 : ((1 + 16 * (n + 1 : ℝ) * (n : ℝ) ^ 2 * B 2) * (1 / α)) ^ m ≤
          C_Q * (1 / α) ^ M_ord := by
        rw [mul_pow]
        exact mul_le_mul (pow_le_pow_right₀ (by
          have : 0 ≤ 16 * (n + 1 : ℝ) * (n : ℝ) ^ 2 * B 2 := mul_nonneg (by positivity) (hB_nn 2)
          linarith) hm) (pow_le_pow_right₀ hinv_ge1 hm) (by positivity) (by positivity)
      exact h1.trans (mul_le_mul_of_nonneg_right (hpow1.trans hpow2) (schwartzL2_nonneg _ _))
    have hJ_le : ∀ {m : ℕ}, m ≤ M_ord → ∀ H : 𝓢(V (n + 1), ℂ),
        schwartzL2 m (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (reflectLast n).toContinuousLinearEquiv H) ≤
          C_J * schwartzL2 m H := fun {m} hm H =>
      (schwartzL2_reflectLast m H).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) hm) (schwartzL2_nonneg _ _))
    -- Strong induction on j ≤ K
    have hind : ∀ (j : ℕ) (hj : j ≤ K),
        schwartzL2 (m₀ + (K - j) * A_K) (reflectProfilesAux φ p_minus w K F_minus j hj) ≤
          C_step ^ (j + 1) * (1 / α) ^ ((j + 1) * P_step) * gradedNorm K m₀ A_K F_minus := by
      intro j
      induction j using Nat.strong_induction_on with
      | ind j ih =>
        intro hj
        let mj : ℕ := m₀ + (K - j) * A_K
        have hmj_le : mj ≤ M_ord := Nat.add_le_add_left (Nat.mul_le_mul_right A_K (Nat.sub_le K j)) m₀
        rw [reflectProfilesAux]
        refine (schwartzL2_sub mj _ _).trans ?_
        -- Order-0 term R0
        have hR0 : schwartzL2 mj (wallReflectSign w • quadPhaseOp φ p_minus
            (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (reflectLast n).toContinuousLinearEquiv
              (F_minus ⟨j, Nat.lt_succ_of_le hj⟩))) ≤
            C_Q * C_J * (1 / α) ^ M_ord * gradedNorm K m₀ A_K F_minus := by
          rw [schwartzL2_smul]
          have hsign1 : ‖wallReflectSign w‖ = 1 := by cases w <;> simp [wallReflectSign]
          rw [hsign1, one_mul]
          calc schwartzL2 mj (quadPhaseOp φ p_minus _)
              ≤ C_Q * (1 / α) ^ M_ord * schwartzL2 mj (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ _ _) :=
                hQ_le hmj_le _
            _ ≤ C_Q * (1 / α) ^ M_ord * (C_J * schwartzL2 mj (F_minus ⟨j, Nat.lt_succ_of_le hj⟩)) :=
                mul_le_mul_of_nonneg_left (hJ_le hmj_le _) (by positivity)
            _ = C_Q * C_J * (1 / α) ^ M_ord * schwartzL2 mj (F_minus ⟨j, Nat.lt_succ_of_le hj⟩) := by ring
            _ ≤ C_Q * C_J * (1 / α) ^ M_ord * gradedNorm K m₀ A_K F_minus :=
                mul_le_mul_of_nonneg_left (schwartzL2_le_gradedNorm K m₀ A_K F_minus ⟨j, Nat.lt_succ_of_le hj⟩ le_rfl)
                  (by positivity)
        -- Lower-index sum
        have hlow : schwartzL2 mj ((wallChi w p_plus)⁻¹ • ∑ r : Fin j,
            (quadPhaseOp φ p_minus (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (reflectLast n).toContinuousLinearEquiv
                (Btilde φ p_minus w (j - r.1) (F_minus ⟨r.1, by omega⟩))) +
              Btilde φ p_plus w (j - r.1) (reflectProfilesAux φ p_minus w K F_minus r.1 (by omega)))) ≤
            2 * (K + 1 : ℝ) * (C_Q * C_J + 1) * C_Bmax * (1 / α) ^ P_step *
              (C_step ^ j * (1 / α) ^ (j * P_step) * gradedNorm K m₀ A_K F_minus) := by
          rw [schwartzL2_smul]
          refine (mul_le_mul hchi_inv (schwartzL2_finset_sum Finset.univ mj _) (schwartzL2_nonneg _ _) (by positivity)).trans ?_
          have hterm : ∀ r : Fin j,
              schwartzL2 mj (quadPhaseOp φ p_minus (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (reflectLast n).toContinuousLinearEquiv
                  (Btilde φ p_minus w (j - r.1) (F_minus ⟨r.1, by omega⟩))) +
                Btilde φ p_plus w (j - r.1) (reflectProfilesAux φ p_minus w K F_minus r.1 (by omega))) ≤
              (C_Q * C_J + 1) * C_Bmax * (1 / α) ^ (M_ord + A_K) *
                (C_step ^ j * (1 / α) ^ (j * P_step) * gradedNorm K m₀ A_K F_minus) := fun r => by
            have hk_le : j - r.1 ≤ K := by omega
            have hdeg_le : btildeDeg (n := n) w (j - r.1) ≤ A_K :=
              Finset.le_sup (f := fun k => btildeDeg (n := n) w k) (Finset.mem_range.mpr (by omega))
            have hB_le : btildeConst (n := n) B w (j - r.1) ≤ C_Bmax :=
              Finset.le_sup' (fun k => btildeConst (n := n) B w k) (Finset.mem_range.mpr (by omega))
            have hord_le : mj + btildeDeg (n := n) w (j - r.1) ≤ m₀ + (K - r.1) * A_K := by
              have hsub : K - j + 1 ≤ K - r.1 := by omega
              have hmul : (K - j) * A_K + A_K ≤ (K - r.1) * A_K := by
                have := Nat.mul_le_mul_right A_K hsub
                rwa [Nat.add_mul, one_mul] at this
              dsimp only [mj]; omega
            have hpow_j : (1 : ℝ) ≤ C_step ^ j * (1 / α) ^ (j * P_step) :=
              mul_le_mul (one_le_pow₀ hCstep) (one_le_pow₀ hinv_ge1) zero_le_one (by positivity) |>.trans_eq' (one_mul 1)
            refine (schwartzL2_add mj _ _).trans ?_
            -- Incoming term
            have ht1 : schwartzL2 mj (quadPhaseOp φ p_minus
                (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (reflectLast n).toContinuousLinearEquiv
                  (Btilde φ p_minus w (j - r.1) (F_minus ⟨r.1, by omega⟩)))) ≤
                C_Q * C_J * C_Bmax * (1 / α) ^ (M_ord + A_K) *
                  (C_step ^ j * (1 / α) ^ (j * P_step) * gradedNorm K m₀ A_K F_minus) := by
              calc schwartzL2 mj (quadPhaseOp φ p_minus _)
                  ≤ C_Q * (1 / α) ^ M_ord * (C_J * schwartzL2 mj (Btilde φ p_minus w (j - r.1) (F_minus ⟨r.1, by omega⟩))) :=
                    (hQ_le hmj_le _).trans (mul_le_mul_of_nonneg_left (hJ_le hmj_le _) (by positivity))
                _ ≤ C_Q * (1 / α) ^ M_ord * (C_J * (btildeConst (n := n) B w (j - r.1) *
                      (1 / α) ^ (btildeDeg (n := n) w (j - r.1)) *
                      schwartzL2 (mj + btildeDeg (n := n) w (j - r.1)) (F_minus ⟨r.1, by omega⟩))) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                      (schwartzL2_Btilde_le hφ hB_nn hB hp_le hα_pos hα_le hp_last w (j - r.1) mj _) (by positivity))
                      (by positivity)
                _ ≤ C_Q * C_J * C_Bmax * (1 / α) ^ (M_ord + A_K) * gradedNorm K m₀ A_K F_minus := by
                    rw [pow_add (1 / α) M_ord A_K]
                    have h1 : btildeConst (n := n) B w (j - r.1) * (1 / α) ^ (btildeDeg (n := n) w (j - r.1)) ≤
                        C_Bmax * (1 / α) ^ A_K :=
                      mul_le_mul hB_le (pow_le_pow_right₀ hinv_ge1 hdeg_le) (by positivity) hCB_nn
                    have h2 := schwartzL2_le_gradedNorm K m₀ A_K F_minus ⟨r.1, by omega⟩ hord_le
                    calc C_Q * (1 / α) ^ M_ord * (C_J * (btildeConst (n := n) B w (j - r.1) *
                            (1 / α) ^ (btildeDeg (n := n) w (j - r.1)) *
                            schwartzL2 (mj + btildeDeg (n := n) w (j - r.1)) (F_minus ⟨r.1, by omega⟩)))
                        = C_Q * C_J * (1 / α) ^ M_ord * (btildeConst (n := n) B w (j - r.1) *
                            (1 / α) ^ (btildeDeg (n := n) w (j - r.1)) *
                            schwartzL2 (mj + btildeDeg (n := n) w (j - r.1)) (F_minus ⟨r.1, by omega⟩)) := by ring
                      _ ≤ C_Q * C_J * (1 / α) ^ M_ord * (C_Bmax * (1 / α) ^ A_K * gradedNorm K m₀ A_K F_minus) :=
                          mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (schwartzL2_nonneg _ _) (by positivity)) (by positivity)
                      _ = C_Q * C_J * C_Bmax * ((1 / α) ^ M_ord * (1 / α) ^ A_K) * gradedNorm K m₀ A_K F_minus := by ring
                _ ≤ C_Q * C_J * C_Bmax * (1 / α) ^ (M_ord + A_K) *
                      (C_step ^ j * (1 / α) ^ (j * P_step) * gradedNorm K m₀ A_K F_minus) := by
                    have hgn := gradedNorm_nonneg K m₀ A_K F_minus
                    exact mul_le_mul_of_nonneg_left
                      (by nlinarith) (by positivity)
            -- Outgoing lower-index term (uses IH at r < j!)
            have ht2 : schwartzL2 mj (Btilde φ p_plus w (j - r.1)
                (reflectProfilesAux φ p_minus w K F_minus r.1 (by omega))) ≤
                C_Bmax * (1 / α) ^ (M_ord + A_K) *
                  (C_step ^ j * (1 / α) ^ (j * P_step) * gradedNorm K m₀ A_K F_minus) := by
              have hih := ih r.1 r.2 (by omega)
              have hr_pow : C_step ^ (r.1 + 1) * (1 / α) ^ ((r.1 + 1) * P_step) ≤
                  C_step ^ j * (1 / α) ^ (j * P_step) :=
                mul_le_mul (pow_le_pow_right₀ hCstep (by omega))
                  (pow_le_pow_right₀ hinv_ge1 (Nat.mul_le_mul_right P_step (by omega)))
                  (by positivity) (by positivity)
              calc schwartzL2 mj (Btilde φ p_plus w (j - r.1) _)
                  ≤ btildeConst (n := n) B w (j - r.1) * (1 / α) ^ (btildeDeg (n := n) w (j - r.1)) *
                      schwartzL2 (mj + btildeDeg (n := n) w (j - r.1)) _ :=
                    schwartzL2_Btilde_le hφ hB_nn hB hpp_le hα_pos hα_le hpp_last w (j - r.1) mj _
                _ ≤ C_Bmax * (1 / α) ^ (M_ord + A_K) *
                      schwartzL2 (m₀ + (K - r.1) * A_K) (reflectProfilesAux φ p_minus w K F_minus r.1 (by omega)) :=
                    mul_le_mul
                      (mul_le_mul hB_le (pow_le_pow_right₀ hinv_ge1 (hdeg_le.trans (Nat.le_add_left _ _)))
                        (by positivity) hCB_nn)
                      (schwartzL2_mono hord_le _) (schwartzL2_nonneg _ _) (by positivity)
                _ ≤ C_Bmax * (1 / α) ^ (M_ord + A_K) *
                      (C_step ^ (r.1 + 1) * (1 / α) ^ ((r.1 + 1) * P_step) * gradedNorm K m₀ A_K F_minus) :=
                    mul_le_mul_of_nonneg_left hih (by positivity)
                _ ≤ C_Bmax * (1 / α) ^ (M_ord + A_K) *
                      (C_step ^ j * (1 / α) ^ (j * P_step) * gradedNorm K m₀ A_K F_minus) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_right hr_pow (gradedNorm_nonneg K m₀ A_K F_minus)) (by positivity)
            linarith
          have hsum_le : (∑ r : Fin j,
                schwartzL2 mj (quadPhaseOp φ p_minus (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (reflectLast n).toContinuousLinearEquiv
                    (Btilde φ p_minus w (j - r.1) (F_minus ⟨r.1, by omega⟩))) +
                  Btilde φ p_plus w (j - r.1) (reflectProfilesAux φ p_minus w K F_minus r.1 (by omega)))) ≤
              (K + 1 : ℝ) * ((C_Q * C_J + 1) * C_Bmax * (1 / α) ^ (M_ord + A_K) *
                (C_step ^ j * (1 / α) ^ (j * P_step) * gradedNorm K m₀ A_K F_minus)) := by
            calc _ ≤ ∑ _r : Fin j, ((C_Q * C_J + 1) * C_Bmax * (1 / α) ^ (M_ord + A_K) *
                    (C_step ^ j * (1 / α) ^ (j * P_step) * gradedNorm K m₀ A_K F_minus)) :=
                  Finset.sum_le_sum fun r _ => hterm r
              _ = (j : ℝ) * ((C_Q * C_J + 1) * C_Bmax * (1 / α) ^ (M_ord + A_K) *
                    (C_step ^ j * (1 / α) ^ (j * P_step) * gradedNorm K m₀ A_K F_minus)) := by
                  simp [Finset.sum_const, Finset.card_univ]
              _ ≤ (K + 1 : ℝ) * ((C_Q * C_J + 1) * C_Bmax * (1 / α) ^ (M_ord + A_K) *
                    (C_step ^ j * (1 / α) ^ (j * P_step) * gradedNorm K m₀ A_K F_minus)) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j ≤ K + 1))
                    (mul_nonneg (by positivity) (mul_nonneg (by positivity) (gradedNorm_nonneg _ _ _ _)))
          calc 2 * (1 / α) * (∑ r : Fin j,
                  schwartzL2 mj (quadPhaseOp φ p_minus (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (reflectLast n).toContinuousLinearEquiv
                      (Btilde φ p_minus w (j - r.1) (F_minus ⟨r.1, by omega⟩))) +
                    Btilde φ p_plus w (j - r.1) (reflectProfilesAux φ p_minus w K F_minus r.1 (by omega))))
              ≤ 2 * (1 / α) * ((K + 1 : ℝ) * ((C_Q * C_J + 1) * C_Bmax * (1 / α) ^ (M_ord + A_K) *
                  (C_step ^ j * (1 / α) ^ (j * P_step) * gradedNorm K m₀ A_K F_minus))) :=
                mul_le_mul_of_nonneg_left hsum_le (by positivity)
            _ = 2 * (K + 1 : ℝ) * (C_Q * C_J + 1) * C_Bmax * (1 / α) ^ P_step *
                  (C_step ^ j * (1 / α) ^ (j * P_step) * gradedNorm K m₀ A_K F_minus) := by
                dsimp only [P_step]; rw [pow_succ]; ring
        -- Combine R0 and lower-index sum
        have hR0_up : C_Q * C_J * (1 / α) ^ M_ord * gradedNorm K m₀ A_K F_minus ≤
            C_Q * C_J * (1 / α) ^ P_step * (C_step ^ j * (1 / α) ^ (j * P_step) * gradedNorm K m₀ A_K F_minus) := by
          have hp1 : (1 / α) ^ M_ord ≤ (1 / α) ^ P_step :=
            pow_le_pow_right₀ hinv_ge1 (by dsimp only [P_step]; omega)
          have hpow_j : (1 : ℝ) ≤ C_step ^ j * (1 / α) ^ (j * P_step) :=
            (mul_le_mul (one_le_pow₀ hCstep) (one_le_pow₀ hinv_ge1) zero_le_one (by positivity)).trans_eq' (one_mul 1)
          have hgn := gradedNorm_nonneg K m₀ A_K F_minus
          calc C_Q * C_J * (1 / α) ^ M_ord * gradedNorm K m₀ A_K F_minus
              ≤ C_Q * C_J * (1 / α) ^ P_step * gradedNorm K m₀ A_K F_minus :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp1 (by positivity)) hgn
            _ ≤ C_Q * C_J * (1 / α) ^ P_step * (C_step ^ j * (1 / α) ^ (j * P_step) * gradedNorm K m₀ A_K F_minus) :=
                mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        have hcomb : C_Q * C_J + 2 * (K + 1 : ℝ) * (C_Q * C_J + 1) * C_Bmax ≤ C_step := le_max_right _ _
        have hstep_eq : C_step * (1 / α) ^ P_step * (C_step ^ j * (1 / α) ^ (j * P_step) * gradedNorm K m₀ A_K F_minus) =
            C_step ^ (j + 1) * (1 / α) ^ ((j + 1) * P_step) * gradedNorm K m₀ A_K F_minus := by
          rw [pow_succ', Nat.add_mul, one_mul, pow_add]; ring
        rw [← hstep_eq]
        have hsum_le' := add_le_add (hR0.trans hR0_up) hlow
        refine hsum_le'.trans ?_
        have hfact : C_Q * C_J * (1 / α) ^ P_step * (C_step ^ j * (1 / α) ^ (j * P_step) * gradedNorm K m₀ A_K F_minus) +
            2 * (K + 1 : ℝ) * (C_Q * C_J + 1) * C_Bmax * (1 / α) ^ P_step *
              (C_step ^ j * (1 / α) ^ (j * P_step) * gradedNorm K m₀ A_K F_minus) =
            (C_Q * C_J + 2 * (K + 1 : ℝ) * (C_Q * C_J + 1) * C_Bmax) *
              ((1 / α) ^ P_step * (C_step ^ j * (1 / α) ^ (j * P_step) * gradedNorm K m₀ A_K F_minus)) := by ring
        rw [hfact, mul_assoc C_step]
        exact mul_le_mul_of_nonneg_right hcomb
          (mul_nonneg (by positivity) (mul_nonneg (by positivity) (gradedNorm_nonneg _ _ _ _)))
    -- Sum over j : Fin (K + 1)
    unfold gradedNorm
    calc ∑ j : Fin (K + 1), schwartzL2 (m₀ + (K - j.1) * A_K) (reflectProfiles φ p_minus w K F_minus j)
        ≤ ∑ j : Fin (K + 1), (C_step ^ (K + 1) * (1 / α) ^ ((K + 1) * P_step) * gradedNorm K m₀ A_K F_minus) := by
          refine Finset.sum_le_sum fun j _ => (hind j.1 (Nat.lt_succ_iff.mp j.2)).trans ?_
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul (pow_le_pow_right₀ hCstep (by omega))
              (pow_le_pow_right₀ hinv_ge1 (Nat.mul_le_mul_right P_step (by omega)))
              (by positivity) (by positivity))
            (gradedNorm_nonneg _ _ _ _)
      _ = (K + 1 : ℝ) * C_step ^ (K + 1) * (1 / α) ^ ((K + 1) * P_step) * gradedNorm K m₀ A_K F_minus := by
          simp [Finset.sum_const, Finset.card_univ]; ring

/-- **Multi-Hit Exponential Charge Bound (`eq:seminorm`)**:
for any sequence of hits `α_0, ..., α_{N-1} ∈ (0, 1]` with `∑_{i<N} Charge.weight (α_i) ≤ L`,
the product `∏_{i<N} (C * (1 / α_i)^P)` is bounded by `Real.exp (max (Real.log C) P * L)`! -/
theorem prod_hit_factor_le_exp {C L : ℝ} {P N : ℕ} (hC : 1 ≤ C)
    (α : ℕ → ℝ) (hα : ∀ i < N, 0 < α i ∧ α i ≤ 1)
    (hL : ∑ i ∈ Finset.range N, Charge.weight (α i) ≤ L) :
    ∏ i ∈ Finset.range N, (C * (1 / α i) ^ P) ≤ Real.exp (max (Real.log C) (P : ℝ) * L) := by
  let γ : ℝ := max (Real.log C) (P : ℝ)
  have hγ_nn : 0 ≤ γ := (Nat.cast_nonneg P).trans (le_max_right _ _)
  have hterm : ∀ i ∈ Finset.range N, C * (1 / α i) ^ P ≤ Real.exp (γ * Charge.weight (α i)) := fun i hi => by
    have ⟨hpos, hle1⟩ := hα i (Finset.mem_range.mp hi)
    have hinv_ge1 : 1 ≤ 1 / α i := (one_le_div hpos).mpr hle1
    have hlog_nn : 0 ≤ Real.log (1 / α i) := Real.log_nonneg hinv_ge1
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
    have hlogC_nn : 0 ≤ Real.log C := Real.log_nonneg hC
    have hexp_eq : C * (1 / α i) ^ P = Real.exp (Real.log C + (P : ℝ) * Real.log (1 / α i)) := by
      rw [Real.exp_add, Real.exp_log hC_pos, ← Real.log_pow, Real.exp_log (by positivity)]
    rw [hexp_eq]
    refine Real.exp_le_exp.mpr ?_
    unfold Charge.weight
    have h1 : Real.log C ≤ γ := le_max_left _ _
    have h2 : (P : ℝ) ≤ γ := le_max_right _ _
    nlinarith
  have hprod_le : ∏ i ∈ Finset.range N, (C * (1 / α i) ^ P) ≤
      ∏ i ∈ Finset.range N, Real.exp (γ * Charge.weight (α i)) := by
    have hgen : ∀ M ≤ N, ∏ i ∈ Finset.range M, (C * (1 / α i) ^ P) ≤
        ∏ i ∈ Finset.range M, Real.exp (γ * Charge.weight (α i)) := by
      intro M hMN
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        have hM_lt : M < N := by omega
        have hpos_M : 0 < α M := (hα M hM_lt).1
        have h1_nn : 0 ≤ ∏ i ∈ Finset.range M, (C * (1 / α i) ^ P) :=
          Finset.prod_nonneg fun i hi => by
            have := (hα i (lt_trans (Finset.mem_range.mp hi) hM_lt)).1
            have hC_nn : 0 ≤ C := zero_le_one.trans hC
            positivity
        exact mul_le_mul (ih (by omega)) (hterm M (Finset.mem_range.mpr hM_lt))
          (by have hC_nn : 0 ≤ C := zero_le_one.trans hC; positivity)
          (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    exact hgen N le_rfl
  calc ∏ i ∈ Finset.range N, (C * (1 / α i) ^ P)
      ≤ ∏ i ∈ Finset.range N, Real.exp (γ * Charge.weight (α i)) := hprod_le
    _ = Real.exp (∑ i ∈ Finset.range N, γ * Charge.weight (α i)) := (Real.exp_sum _ _).symm
    _ = Real.exp (γ * ∑ i ∈ Finset.range N, Charge.weight (α i)) := by rw [← Finset.mul_sum]
    _ ≤ Real.exp (γ * L) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hL hγ_nn)

/-! ## Section 5: 1D Taylor integral remainder and `C^1_t C^2_v` local reflection mismatch bound -/

/-- Exact 1D Taylor formula with integral remainder for smooth complex-valued functions on `ℝ`. -/
theorem taylor_integral_remainder {f : ℝ → ℂ} (K : ℕ)
    (hf : ∀ k ≤ K + 1, ∀ r : ℝ, HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f r) r)
    (hcont : ∀ k ≤ K + 1, Continuous (iteratedDeriv k f)) (δ : ℝ) :
    f δ - ∑ k ∈ Finset.range (K + 1),
        ((δ ^ k / (Nat.factorial k : ℝ) : ℝ) : ℂ) * iteratedDeriv k f 0 =
      ((δ ^ (K + 1) / (Nat.factorial K : ℝ) : ℝ) : ℂ) *
        ∫ s in (0 : ℝ)..1, (((1 - s) ^ K : ℝ) : ℂ) * iteratedDeriv (K + 1) f (s * δ) := by
  induction K with
  | zero =>
    simp only [Nat.factorial_zero, Nat.cast_one, div_one, Complex.ofReal_one, one_mul, pow_zero, zero_add, pow_one]
    rw [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      Complex.ofReal_one, one_mul, iteratedDeriv_zero]
    have hftc : (∫ s in (0 : ℝ)..1, (δ : ℂ) * iteratedDeriv 1 f (s * δ)) = f δ - f 0 := by
      have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun r => f (r * δ)) ((δ : ℂ) * iteratedDeriv 1 f (s * δ)) s := fun s _ => by
        have h1 : HasDerivAt f (iteratedDeriv 1 f (s * δ)) (s * δ) := by
          simpa [iteratedDeriv_zero] using hf 0 (by omega) (s * δ)
        have h2 := h1.scomp s ((hasDerivAt_id' s).mul_const δ)
        refine h2.congr_deriv ?_
        rw [one_mul, Complex.real_smul]
      have hc : Continuous (fun s : ℝ => (δ : ℂ) * iteratedDeriv 1 f (s * δ)) :=
        continuous_const.mul ((hcont 1 le_rfl).comp (continuous_id.mul continuous_const))
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)
    rw [← intervalIntegral.integral_const_mul, hftc]
  | succ K ih =>
    have hprev := ih (fun k hk => hf k (by omega)) (fun k hk => hcont k (by omega))
    -- Integrate by parts on ∫_0^1 (1 - s)^K * f^{(K+1)}(s δ) ds
    let U : ℝ → ℂ := fun s => iteratedDeriv (K + 1) f (s * δ)
    let U' : ℝ → ℂ := fun s => (δ : ℂ) * iteratedDeriv (K + 2) f (s * δ)
    let V : ℝ → ℂ := fun s => ((-(1 - s) ^ (K + 1) / ((K : ℝ) + 1) : ℝ) : ℂ)
    let V' : ℝ → ℂ := fun s => (((1 - s) ^ K : ℝ) : ℂ)
    have hU_d : ∀ s : ℝ, HasDerivAt U (U' s) s := fun s => by
      have h1 := (hf (K + 1) (by omega) (s * δ)).scomp s ((hasDerivAt_id' s).mul_const δ)
      refine h1.congr_deriv ?_
      dsimp only [U']; rw [one_mul, Complex.real_smul]
    have hV_d : ∀ s : ℝ, HasDerivAt V (V' s) s := fun s => by
      have h1 : HasDerivAt (fun r : ℝ => -(1 - r) ^ (K + 1) / ((K : ℝ) + 1)) ((1 - s) ^ K) s := by
        have hp : HasDerivAt (fun r : ℝ => (1 - r) ^ (K + 1))
            (-(((K : ℝ) + 1) * (1 - s) ^ K)) s := by
          have := ((hasDerivAt_id' s).const_sub 1).pow (K + 1)
          refine this.congr_deriv ?_; push_cast; ring
        have h2 := hp.neg.div_const ((K : ℝ) + 1)
        refine h2.congr_deriv ?_
        have hk : (K : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hk]
      simpa [V, V'] using h1.ofReal_comp
    have hUV_d : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun r => U r * V r) (U' s * V s + U s * V' s) s :=
      fun s _ => (hU_d s).mul (hV_d s)
    have hU'_cont : Continuous U' :=
      continuous_const.mul ((hcont (K + 2) le_rfl).comp (continuous_id.mul continuous_const))
    have hU_cont : Continuous U :=
      (hcont (K + 1) (by omega)).comp (continuous_id.mul continuous_const)
    have hV_cont : Continuous V := by unfold V; fun_prop
    have hV'_cont : Continuous V' := by unfold V'; fun_prop
    have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt hUV_d
      (((hU'_cont.mul hV_cont).add (hU_cont.mul hV'_cont)).intervalIntegrable 0 1)
    rw [intervalIntegral.integral_add (f := fun y => U' y * V y) (g := fun y => U y * V' y)
      ((hU'_cont.mul hV_cont).intervalIntegrable 0 1)
      ((hU_cont.mul hV'_cont).intervalIntegrable 0 1)] at hibp
    have hU1V1 : U 1 * V 1 = 0 := by simp [V, zero_pow (Nat.succ_ne_zero K)]
    have hU0V0 : U 0 * V 0 = ((-(1 / ((K : ℝ) + 1)) : ℝ) : ℂ) * iteratedDeriv (K + 1) f 0 := by
      simp only [U, V, zero_mul, sub_zero, one_pow]; push_cast; ring
    have hI2 : (∫ s in (0 : ℝ)..1, U' s * V s) =
        ((-(δ / ((K : ℝ) + 1)) : ℝ) : ℂ) *
          ∫ s in (0 : ℝ)..1, (((1 - s) ^ (K + 1) : ℝ) : ℂ) * iteratedDeriv (K + 2) f (s * δ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ => ?_
      dsimp only [U', V]; push_cast; ring
    have hI1 : (∫ s in (0 : ℝ)..1, U s * V' s) =
        ∫ s in (0 : ℝ)..1, (((1 - s) ^ K : ℝ) : ℂ) * iteratedDeriv (K + 1) f (s * δ) := by
      refine intervalIntegral.integral_congr fun s _ => ?_
      dsimp only [U, V']; ring
    have hstep : (∫ s in (0 : ℝ)..1, (((1 - s) ^ K : ℝ) : ℂ) * iteratedDeriv (K + 1) f (s * δ)) =
        ((1 / ((K : ℝ) + 1) : ℝ) : ℂ) * iteratedDeriv (K + 1) f 0 +
          ((δ / ((K : ℝ) + 1) : ℝ) : ℂ) *
            ∫ s in (0 : ℝ)..1, (((1 - s) ^ (K + 1) : ℝ) : ℂ) * iteratedDeriv (K + 2) f (s * δ) := by
      rw [← hI1]
      have hsub_eq : U 1 * V 1 - U 0 * V 0 = ((1 / ((K : ℝ) + 1) : ℝ) : ℂ) * iteratedDeriv (K + 1) f 0 := by
        rw [hU1V1, hU0V0]; push_cast; ring
      have hneg_eq : (( -(δ / ((K : ℝ) + 1)) : ℝ) : ℂ) = -((δ / ((K : ℝ) + 1) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hsub_eq, hI2, hneg_eq] at hibp
      linear_combination hibp
    rw [Finset.sum_range_succ, sub_add_eq_sub_sub, hprev, hstep]
    have hfac1 : ((δ ^ (K + 1) / (Nat.factorial K : ℝ) : ℝ) : ℂ) * ((1 / ((K : ℝ) + 1) : ℝ) : ℂ) =
        ((δ ^ (K + 1) / (Nat.factorial (K + 1) : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]; congr 1
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hK1 : (K : ℝ) + 1 ≠ 0 := by positivity
      have hKf : (Nat.factorial K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero K)
      field_simp [hK1, hKf]
    have hfac2 : ((δ ^ (K + 1) / (Nat.factorial K : ℝ) : ℝ) : ℂ) * ((δ / ((K : ℝ) + 1) : ℝ) : ℂ) =
        ((δ ^ (K + 2) / (Nat.factorial (K + 1) : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]; congr 1
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hK1 : (K : ℝ) + 1 ≠ 0 := by positivity
      have hKf : (Nat.factorial K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero K)
      field_simp [hK1, hKf]
      ring
    calc ((δ ^ (K + 1) / (Nat.factorial K : ℝ) : ℝ) : ℂ) *
            (((1 / ((K : ℝ) + 1) : ℝ) : ℂ) * iteratedDeriv (K + 1) f 0 +
              ((δ / ((K : ℝ) + 1) : ℝ) : ℂ) *
                ∫ s in (0 : ℝ)..1, (((1 - s) ^ (K + 1) : ℝ) : ℂ) * iteratedDeriv (K + 2) f (s * δ)) -
          ((δ ^ (K + 1) / (Nat.factorial (K + 1) : ℝ) : ℝ) : ℂ) * iteratedDeriv (K + 1) f 0
        = (((δ ^ (K + 1) / (Nat.factorial K : ℝ) : ℝ) : ℂ) * ((1 / ((K : ℝ) + 1) : ℝ) : ℂ)) *
            iteratedDeriv (K + 1) f 0 +
          (((δ ^ (K + 1) / (Nat.factorial K : ℝ) : ℝ) : ℂ) * ((δ / ((K : ℝ) + 1) : ℝ) : ℂ)) *
            (∫ s in (0 : ℝ)..1, (((1 - s) ^ (K + 1) : ℝ) : ℂ) * iteratedDeriv (K + 2) f (s * δ)) -
          ((δ ^ (K + 1) / (Nat.factorial (K + 1) : ℝ) : ℝ) : ℂ) * iteratedDeriv (K + 1) f 0 := by ring
      _ = ((δ ^ (K + 2) / (Nat.factorial (K + 1) : ℝ) : ℝ) : ℂ) *
            ∫ s in (0 : ℝ)..1, (((1 - s) ^ (K + 1) : ℝ) : ℂ) * iteratedDeriv (K + 2) f (s * δ) := by
          rw [hfac1, hfac2]; ring

/-- Symbolic `w` (scaled time) derivative on `SymCoeff` and `SymExpr`! -/
def SymCoeff.diffW : SymCoeff n → SymCoeff n
  | .const _ => .const 0
  | .varU => .const 0
  | .varW => .const 1
  | .phiD _ => .const 0
  | .gradPhiD _ _ => .const 0
  | .add a b => .add a.diffW b.diffW
  | .mul a b => .add (.mul a.diffW b) (.mul a b.diffW)

theorem hasDerivAt_w_evalCoeff (φ : V n → ℝ) (g : SymCoeff n) (u : ℝ) (v : V n) (w : ℝ) :
    HasDerivAt (fun t : ℝ => evalCoeff φ g u v t) (evalCoeff φ g.diffW u v w) w := by
  induction g with
  | const c => exact hasDerivAt_const w c
  | varU => exact hasDerivAt_const w (u : ℂ)
  | varW =>
    simpa [evalCoeff, SymCoeff.diffW] using (hasDerivAt_id' w).ofReal_comp
  | phiD _ => exact hasDerivAt_const w _
  | gradPhiD _ _ => exact hasDerivAt_const w _
  | add _ _ iha ihb => exact iha.add ihb
  | mul _ _ iha ihb => exact iha.mul ihb

/-- Exact `w`-derivative of `t ↦ freeEvol (u * t) H (Zpu φ p u v t)` via Fourier inversion! -/
theorem hasDerivAt_w_freeEvol_Zpu (φ : V n → ℝ) (p : V (n + 1)) (H : 𝓢(V (n + 1), ℂ))
    (u : ℝ) (v : V n) (w : ℝ) :
    HasDerivAt (fun t : ℝ => freeEvol (u * t) H (Zpu φ p u v t))
      ((u : ℂ) * freeEvol (u * w) (evalDiffOp (.lapI .id) H) (Zpu φ p u v w) +
        ∑ k : Fin (n + 1), ((-2 * p k : ℝ) : ℂ) * freeEvol (u * w) (coordDeriv k H) (Zpu φ p u v w)) w := by
  have hval : ∀ t : ℝ, freeEvol (u * t) H (Zpu φ p u v t) =
      ∫ ξ : V (n + 1), Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ (Zpu φ p u v t) : ℝ) : ℂ)) *
        (freePhase (u * t) ξ * 𝓕 H ξ) := fun t => by
    rw [freeEvol_apply, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [SchwartzMap.smulLeftCLM_apply_apply (freePhase_hasTemperateGrowth (u * t)), smul_eq_mul,
      Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    congr 2; push_cast; rw [real_inner_comm]; ring
  have hZ_d : ∀ t : ℝ, HasDerivAt (fun s => Zpu φ p u v s) ((-2 : ℝ) • p) t := fun t => by
    unfold Zpu
    have h1 : HasDerivAt (fun s : ℝ => (2 * s) • p) ((2 : ℝ) • p) t := by
      have := ((hasDerivAt_id' t).const_mul (2 : ℝ)).smul_const p
      refine this.congr_deriv ?_; simp
    have h2 := h1.const_sub (insertV (Fin.last n) v (u * phiScaled φ u v))
    refine h2.congr_deriv ?_; simp
  let K : ℝ → V (n + 1) → ℂ := fun t ξ =>
    Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ (Zpu φ p u v t) : ℝ) : ℂ)) *
      (freePhase (u * t) ξ * 𝓕 H ξ)
  let K' : ℝ → V (n + 1) → ℂ := fun t ξ =>
    Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ (Zpu φ p u v t) : ℝ) : ℂ)) *
      ((((-4 * Real.pi * Complex.I * ((inner ℝ ξ p : ℝ) : ℂ)) +
        (-4 * Real.pi ^ 2 * Complex.I * (u : ℂ) * (‖ξ‖ ^ 2 : ℂ))) * freePhase (u * t) ξ) * 𝓕 H ξ)
  have hK_d : ∀ ξ : V (n + 1), ∀ t : ℝ, HasDerivAt (fun s => K s ξ) (K' t ξ) t := fun ξ t => by
    have harg1 : HasDerivAt (fun s => Complex.I * ((2 * Real.pi * inner ℝ ξ (Zpu φ p u v s) : ℝ) : ℂ))
        (-4 * Real.pi * Complex.I * ((inner ℝ ξ p : ℝ) : ℂ)) t := by
      have hin : HasDerivAt (fun s => 2 * Real.pi * inner ℝ ξ (Zpu φ p u v s))
          (2 * Real.pi * inner ℝ ξ ((-2 : ℝ) • p)) t :=
        ((innerSL ℝ ξ).hasFDerivAt.comp_hasDerivAt t (hZ_d t)).const_mul (2 * Real.pi)
      have h1 := hin.ofReal_comp.const_mul Complex.I
      refine h1.congr_deriv ?_
      simp only [inner_smul_right]
      push_cast; ring
    have harg2 : HasDerivAt (fun s => freePhase (u * s) ξ)
        ((-4 * Real.pi ^ 2 * Complex.I * (u : ℂ) * (‖ξ‖ ^ 2 : ℂ)) * freePhase (u * t) ξ) t := by
      unfold freePhase
      have h1 : HasDerivAt (fun s : ℝ => -(4 * Real.pi ^ 2 * (u * s) * ‖ξ‖ ^ 2))
          (-(4 * Real.pi ^ 2 * u * ‖ξ‖ ^ 2)) t := by
        have := ((((hasDerivAt_id' t).const_mul u).const_mul (4 * Real.pi ^ 2)).mul_const (‖ξ‖ ^ 2)).neg
        refine this.congr_deriv ?_; ring
      have h2 := h1.ofReal_comp.const_mul Complex.I
      refine h2.cexp.congr_deriv ?_
      push_cast; ring
    have hprod := harg1.cexp.mul (harg2.mul_const (𝓕 H ξ))
    refine hprod.congr_deriv ?_
    dsimp only [K']; ring
  have hdom_int : Integrable (fun ξ : V (n + 1) =>
      (4 * Real.pi * ‖p‖) * (‖ξ‖ ^ 1 * ‖𝓕 H ξ‖) + (4 * Real.pi ^ 2 * |u|) * (‖ξ‖ ^ 2 * ‖𝓕 H ξ‖)) volume :=
    (((𝓕 H).integrable_pow_mul volume 1).const_mul _).add
      (((𝓕 H).integrable_pow_mul volume 2).const_mul _)
  have hK_cont : ∀ t, Continuous (K t) := fun t => by unfold K freePhase Zpu; fun_prop
  have hleib := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Ioo (w - 1) (w + 1)) (F := K) (F' := K') (x₀ := w)
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun t => (hK_cont t).aestronglyMeasurable)
    (by
      refine (𝓕 H).integrable.norm.mono' (hK_cont w).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
      simp only [K, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, norm_freePhase, one_mul]
      exact le_rfl)
    (by unfold K' freePhase Zpu; fun_prop : Continuous (K' w)).aestronglyMeasurable
    (Eventually.of_forall fun ξ t _ => by
      dsimp only [K']
      rw [norm_mul, norm_mul, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
        norm_freePhase, mul_one]
      have h1 : ‖-4 * (Real.pi : ℂ) * Complex.I * ((inner ℝ ξ p : ℝ) : ℂ)‖ ≤ (4 * Real.pi * ‖p‖) * ‖ξ‖ ^ 1 := by
        rw [norm_mul, norm_mul, norm_mul, norm_neg, show ‖(4 : ℂ)‖ = 4 by norm_num, Complex.norm_real,
          Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
          Real.norm_eq_abs, pow_one]
        have hcs := abs_real_inner_le_norm ξ p
        nlinarith [Real.pi_pos]
      have h2 : ‖-4 * (Real.pi : ℂ) ^ 2 * Complex.I * (u : ℂ) * (‖ξ‖ ^ 2 : ℂ)‖ ≤
          (4 * Real.pi ^ 2 * |u|) * ‖ξ‖ ^ 2 := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, show ‖(4 : ℂ)‖ = 4 by norm_num,
          norm_pow, Complex.norm_real, Complex.norm_I, Complex.norm_real, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs, Real.norm_of_nonneg (norm_nonneg ξ)]
        ring_nf; exact le_rfl
      calc _ ≤ ((4 * Real.pi * ‖p‖) * ‖ξ‖ ^ 1 + (4 * Real.pi ^ 2 * |u|) * ‖ξ‖ ^ 2) * ‖𝓕 H ξ‖ :=
            mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (add_le_add h1 h2)) (norm_nonneg _)
        _ = _ := by ring)
    hdom_int
    (Eventually.of_forall fun ξ t _ => hK_d ξ t)
  rw [funext hval]
  let Z₀ : V (n + 1) := Zpu φ p u v w
  let τ₀ : ℝ := u * w
  -- Split K' w into lapI term + sum over k of coordDeriv k terms
  let Tlap : V (n + 1) → ℂ := fun ξ =>
    Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ Z₀ : ℝ) : ℂ)) *
      ((-4 * Real.pi ^ 2 * Complex.I * (u : ℂ) * (‖ξ‖ ^ 2 : ℂ)) * freePhase τ₀ ξ * 𝓕 H ξ)
  let Tdir : Fin (n + 1) → V (n + 1) → ℂ := fun k ξ =>
    ((-2 * p k : ℝ) : ℂ) *
      (Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ Z₀ : ℝ) : ℂ)) *
        (Complex.I * ((2 * Real.pi * ξ k : ℝ) : ℂ) * (freePhase τ₀ ξ * 𝓕 H ξ)))
  have hK'_split : ∀ ξ, K' w ξ = Tlap ξ + ∑ k : Fin (n + 1), Tdir k ξ := fun ξ => by
    dsimp only [K', Tlap, Tdir, Z₀, τ₀]
    have hin : inner ℝ ξ p = ∑ k : Fin (n + 1), p k * ξ k := by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun k _ => by simp
    rw [hin, Complex.ofReal_sum, Finset.mul_sum, add_mul, add_mul, mul_add,
      Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => by push_cast; ring
  have hTlap_int : Integrable Tlap volume := by
    refine (((𝓕 H).integrable_pow_mul volume 2).const_mul (4 * Real.pi ^ 2 * |u|)).mono'
      (by unfold Tlap freePhase; fun_prop : Continuous Tlap).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
    dsimp only [Tlap]
    rw [norm_mul, norm_mul, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
      norm_freePhase, mul_one, norm_mul, norm_mul, norm_mul, norm_mul, norm_neg,
      show ‖(4 : ℂ)‖ = 4 by norm_num, norm_pow, Complex.norm_real, Complex.norm_I, Complex.norm_real,
      norm_pow, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs,
      Real.norm_of_nonneg (norm_nonneg ξ)]
    ring_nf; exact le_rfl
  have hTdir_int : ∀ k : Fin (n + 1), Integrable (Tdir k) volume := fun k => by
    refine (((𝓕 H).integrable_pow_mul volume 1).const_mul (4 * Real.pi * |p k|)).mono'
      (by unfold Tdir freePhase; fun_prop : Continuous (Tdir k)).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
    dsimp only [Tdir]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, one_mul, norm_freePhase, one_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), pow_one]
    have hξk : |ξ k| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ k
    have h1 := mul_le_mul_of_nonneg_left hξk (mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * Real.pi) (abs_nonneg (p k)))
    have h2 : 2 * |p k| * (2 * Real.pi * |ξ k| * ‖𝓕 H ξ‖) = (4 * Real.pi * |p k| * |ξ k|) * ‖𝓕 H ξ‖ := by ring
    rw [h2]; exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans_eq (by ring)
  have hTdir_eq : ∀ k : Fin (n + 1), (∫ ξ, Tdir k ξ) =
      ((-2 * p k : ℝ) : ℂ) * freeEvol τ₀ (coordDeriv k H) Z₀ := fun k => by
    rw [← coordDeriv_freeEvol τ₀ k H]
    have hF_deriv : ∀ ξ : V (n + 1), 𝓕 (coordDeriv k (freeEvol τ₀ H)) ξ =
        Complex.I * ((2 * Real.pi * ξ k : ℝ) : ℂ) * (freePhase τ₀ ξ * 𝓕 H ξ) :=
      fourier_coordDeriv_freeEvol_apply τ₀ k H
    have hinv_d : coordDeriv k (freeEvol τ₀ H) Z₀ =
        ∫ ξ : V (n + 1), Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ Z₀ : ℝ) : ℂ)) *
          (Complex.I * ((2 * Real.pi * ξ k : ℝ) : ℂ) * (freePhase τ₀ ξ * 𝓕 H ξ)) := by
      have hfi : 𝓕⁻ (𝓕 (coordDeriv k (freeEvol τ₀ H))) Z₀ = coordDeriv k (freeEvol τ₀ H) Z₀ := by
        rw [FourierTransform.fourierInv_fourier_eq]
      rw [← hfi, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [hF_deriv ξ, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
      congr 2; push_cast; rw [real_inner_comm]; ring
    rw [hinv_d, ← integral_const_mul]
  have hTlap_eq : (∫ ξ, Tlap ξ) = (u : ℂ) * freeEvol τ₀ (evalDiffOp (.lapI .id) H) Z₀ := by
    rw [← evalDiffOp_freeEvol τ₀ (.lapI .id) H, evalDiffOp_lapI_apply, evalDiffOp_id]
    have hd_ev := hasDerivAt_freeEvol H Z₀ τ₀
    let J : ℝ → V (n + 1) → ℂ := fun s ξ =>
      Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ Z₀ : ℝ) : ℂ)) * (freePhase s ξ * 𝓕 H ξ)
    let J' : ℝ → V (n + 1) → ℂ := fun s ξ =>
      Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ Z₀ : ℝ) : ℂ)) *
        ((-4 * Real.pi ^ 2 * Complex.I * (‖ξ‖ ^ 2 : ℂ)) * freePhase s ξ * 𝓕 H ξ)
    have hJ_val : ∀ s : ℝ, freeEvol s H Z₀ = ∫ ξ, J s ξ := fun s => by
      rw [freeEvol_apply, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only [J]
      rw [SchwartzMap.smulLeftCLM_apply_apply (freePhase_hasTemperateGrowth s), smul_eq_mul,
        Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
      congr 2; push_cast; rw [real_inner_comm]; ring
    have hJ_d : ∀ ξ s, HasDerivAt (fun r => J r ξ) (J' s ξ) s := fun ξ s => by
      have h1 : HasDerivAt (fun r : ℝ => -(4 * Real.pi ^ 2 * r * ‖ξ‖ ^ 2)) (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)) s := by
        have := (((hasDerivAt_id' s).const_mul (4 * Real.pi ^ 2)).mul_const (‖ξ‖ ^ 2)).neg
        refine this.congr_deriv ?_; ring
      have h2 := h1.ofReal_comp.const_mul Complex.I
      have hph : HasDerivAt (fun r => freePhase r ξ) ((-4 * Real.pi ^ 2 * Complex.I * (‖ξ‖ ^ 2 : ℂ)) * freePhase s ξ) s := by
        unfold freePhase
        refine h2.cexp.congr_deriv ?_
        push_cast; ring
      exact ((hph.mul_const (𝓕 H ξ)).const_mul _)
    have hleib2 := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := Ioo (τ₀ - 1) (τ₀ + 1)) (F := J) (F' := J') (x₀ := τ₀)
      (Ioo_mem_nhds (by linarith) (by linarith))
      (Eventually.of_forall fun s => (by unfold J freePhase; fun_prop : Continuous (J s)).aestronglyMeasurable)
      (by
        refine (𝓕 H).integrable.norm.mono' (by unfold J freePhase; fun_prop : Continuous (J τ₀)).aestronglyMeasurable
          (Eventually.of_forall fun ξ => ?_)
        simp only [J, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, norm_freePhase, one_mul]
        exact le_rfl)
      (by unfold J' freePhase; fun_prop : Continuous (J' τ₀)).aestronglyMeasurable
      (Eventually.of_forall fun ξ s _ => by
        dsimp only [J']
        rw [norm_mul, norm_mul, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
          norm_freePhase, mul_one, norm_mul, norm_mul, norm_mul, norm_neg,
          show ‖(4 : ℂ)‖ = 4 by norm_num, norm_pow, Complex.norm_real, Complex.norm_I,
          norm_pow, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
          Real.norm_of_nonneg (norm_nonneg ξ)]
        ring_nf; exact le_rfl)
      (((𝓕 H).integrable_pow_mul volume 2).const_mul (4 * Real.pi ^ 2))
      (Eventually.of_forall fun ξ s _ => hJ_d ξ s)
    have hlap_int : Complex.I * lap (fun x => freeEvol τ₀ H x) Z₀ = ∫ ξ, J' τ₀ ξ :=
      hd_ev.unique ((funext hJ_val).symm ▸ hleib2.2)
    rw [hlap_int, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only [Tlap, J']; ring
  refine hleib.2.congr_deriv ?_
  rw [show (fun ξ => K' w ξ) = fun ξ => Tlap ξ + ∑ k : Fin (n + 1), Tdir k ξ from funext hK'_split,
    integral_add hTlap_int (integrable_finset_sum' fun k _ => hTdir_int k),
    integral_finsetSum Finset.univ fun k _ => hTdir_int k, hTlap_eq]
  simp_rw [hTdir_eq]
  rfl

/-- Symbolic `w`-derivative on a single term and on `SymExpr`. -/
def diffW_term (p : V (n + 1)) (t : SymCoeff n × DiffOp n) : SymExpr n :=
  [ (t.1.diffW, t.2), (.mul .varU t.1, .lapI t.2) ] ++
    (List.finRange (n + 1)).map fun k => (.mul (.const ((-2 * p k : ℝ) : ℂ)) t.1, .deriv k t.2)

def diffW_expr (p : V (n + 1)) (E : SymExpr n) : SymExpr n :=
  E.flatMap (diffW_term p)

theorem hasDerivAt_w_evalExpr (φ : V n → ℝ) (p : V (n + 1)) (E : SymExpr n)
    (F : 𝓢(V (n + 1), ℂ)) (u : ℝ) (v : V n) (w : ℝ) :
    HasDerivAt (fun t : ℝ => evalExpr φ p E F u v t)
      (evalExpr φ p (diffW_expr p E) F u v w) w := by
  let Φ : ℂ := Complex.exp (Complex.I * ((p (Fin.last n) * phiScaled φ u v : ℝ) : ℂ))
  induction E with
  | nil =>
    simp only [evalExpr, diffW_expr, List.flatMap_nil, List.map_nil, List.sum_nil, mul_zero]
    exact hasDerivAt_const w (0 : ℂ)
  | cons t ts ih =>
    have hhead : (fun s => evalExpr φ p (t :: ts) F u v s) =
        fun s => Φ * (evalCoeff φ t.1 u v s * freeEvol (u * s) (evalDiffOp t.2 F) (Zpu φ p u v s)) +
          evalExpr φ p ts F u v s := by
      ext s; simp [evalExpr, Φ, mul_add]
    have hterm_d : HasDerivAt
        (fun s => Φ * (evalCoeff φ t.1 u v s * freeEvol (u * s) (evalDiffOp t.2 F) (Zpu φ p u v s)))
        (evalExpr φ p (diffW_term p t) F u v w) w := by
      have hc := hasDerivAt_w_evalCoeff φ t.1 u v w
      have hf := hasDerivAt_w_freeEvol_Zpu φ p (evalDiffOp t.2 F) u v w
      have hprod := (hc.mul hf).const_mul Φ
      refine hprod.congr_deriv ?_
      have hlap_eq : evalDiffOp (.lapI .id) (evalDiffOp t.2 F) = evalDiffOp (.lapI t.2) F := by
        ext Z; rw [evalDiffOp_lapI_apply, evalDiffOp_lapI_apply, evalDiffOp_id]
      rw [hlap_eq]
      simp only [evalExpr, diffW_term, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, evalCoeff, Φ]
      have hlist_sum : (((List.finRange (n + 1)).map fun k =>
          ((-2 * p k : ℝ) : ℂ) * evalCoeff φ t.1 u v w *
            freeEvol (u * w) (coordDeriv k (evalDiffOp t.2 F)) (Zpu φ p u v w)).sum) =
          evalCoeff φ t.1 u v w *
            ∑ k : Fin (n + 1), ((-2 * p k : ℝ) : ℂ) *
              freeEvol (u * w) (coordDeriv k (evalDiffOp t.2 F)) (Zpu φ p u v w) := by
        rw [← Fin.sum_univ_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hmap_comp : ((List.finRange (n + 1)).map fun k =>
            (SymCoeff.mul (SymCoeff.const ((-2 * p k : ℝ) : ℂ)) t.1, DiffOp.deriv k t.2)).map
          (fun x => evalCoeff φ x.1 u v w * freeEvol (u * w) (evalDiffOp x.2 F) (Zpu φ p u v w)) =
          (List.finRange (n + 1)).map fun k =>
            ((-2 * p k : ℝ) : ℂ) * evalCoeff φ t.1 u v w *
              freeEvol (u * w) (coordDeriv k (evalDiffOp t.2 F)) (Zpu φ p u v w) := by
        rw [List.map_map]; rfl
      rw [hmap_comp, hlist_sum]; ring
    rw [hhead]
    have hsum := hterm_d.add ih
    refine hsum.congr_deriv ?_
    simp only [evalExpr, diffW_expr, List.flatMap_cons, List.map_append, List.sum_append, mul_add]

/-- Polymorphic helper: Fréchet differentiation under the `[0, 1]` integral sign for `v ↦ ∫_0^1 w(θ) • H((θ u) • v)`. -/
private theorem hasFDerivAt_intervalIntegral_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {H : V n → E} (hH : ContDiff ℝ ∞ H) (w : ℝ → ℝ) (hw : Continuous w)
    (u : ℝ) (v : V n) :
    HasFDerivAt (fun x : V n => ∫ θ in (0 : ℝ)..1, w θ • H ((θ * u) • x))
      (∫ θ in (0 : ℝ)..1, (w θ * (θ * u)) • fderiv ℝ H ((θ * u) • v)) v := by
  -- Express intervalIntegral 0..1 as Bochner integral over volume.restrict (Ioc 0 1)
  have heq : (fun x : V n => ∫ θ in (0 : ℝ)..1, w θ • H ((θ * u) • x)) =
      fun x => ∫ θ in Ioc (0 : ℝ) 1, w θ • H ((θ * u) • x) :=
    funext fun x => intervalIntegral.integral_of_le zero_le_one
  have heq' : (∫ θ in (0 : ℝ)..1, (w θ * (θ * u)) • fderiv ℝ H ((θ * u) • v)) =
      ∫ θ in Ioc (0 : ℝ) 1, (w θ * (θ * u)) • fderiv ℝ H ((θ * u) • v) :=
    intervalIntegral.integral_of_le zero_le_one
  rw [heq, heq']
  let F : V n → ℝ → E := fun x θ => w θ • H ((θ * u) • x)
  let F' : V n → ℝ → (V n →L[ℝ] E) := fun x θ => (w θ * (θ * u)) • fderiv ℝ H ((θ * u) • x)
  have hF_d : ∀ θ : ℝ, ∀ x : V n, HasFDerivAt (fun z => F z θ) (F' x θ) x := fun θ x => by
    have hlin : HasFDerivAt (fun z : V n => (θ * u) • z) ((θ * u) • ContinuousLinearMap.id ℝ (V n)) x :=
      (hasFDerivAt_id x).const_smul (θ * u)
    have hcomp := ((hH.differentiable (by simp) _).hasFDerivAt.comp x hlin).const_smul (w θ)
    refine hcomp.congr_fderiv ?_
    ext z; simp [F', smul_smul]
  have hF'_cont : Continuous (fun p : V n × ℝ => F' p.1 p.2) := by
    have h1 : Continuous (fun p : V n × ℝ => fderiv ℝ H ((p.2 * u) • p.1)) :=
      (hH.continuous_fderiv (by simp)).comp ((continuous_snd.mul continuous_const).smul continuous_fst)
    exact ((hw.comp continuous_snd).mul (continuous_snd.mul continuous_const)).smul h1
  obtain ⟨M, hM⟩ := ((isCompact_closedBall v 1).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
    hF'_cont.continuousOn
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume.restrict (Ioc (0 : ℝ) 1)) (s := ball v 1) (F := F) (F' := F') (x₀ := v)
    (bound := fun _ => max M 0)
    (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    (Eventually.of_forall fun x => (by
      have hc : Continuous (F x) := hw.smul (hH.continuous.comp ((continuous_id.mul continuous_const).smul continuous_const))
      exact hc.aestronglyMeasurable))
    (by
      have hc : Continuous (F v) := hw.smul (hH.continuous.comp ((continuous_id.mul continuous_const).smul continuous_const))
      exact hc.integrableOn_Ioc)
    (by
      have hc : Continuous (F' v) := hF'_cont.comp (continuous_const.prodMk continuous_id)
      exact hc.aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ x hx
      exact (hM (x, θ) ⟨ball_subset_closedBall hx, ⟨hθ.1.le, hθ.2⟩⟩).trans (le_max_left _ _))
    (integrableOn_const (by simp))
    (Eventually.of_forall fun θ x _ => hF_d θ x)

/-- Smoothness (`C^2` in `v`) and uniform polynomial `C^2_v` bound for `v ↦ ∫_0^1 w(θ) D^m g((θ u) v)[v,...,v] dθ`. -/
private theorem iteratedFDeriv_v_scaled_integral_bound {g : V n → ℝ} (hg : ContDiff ℝ ∞ g)
    {Bg : ℕ → ℝ} (hBg_nn : ∀ k, 0 ≤ Bg k) (hBg : ∀ k x, ‖iteratedFDeriv ℝ k g x‖ ≤ Bg k)
    (w : ℝ → ℝ) (hw : Continuous w) (hw_le : ∀ θ ∈ Icc (0 : ℝ) 1, |w θ| ≤ 1)
    (m : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    let J : V n → ℝ := fun v => ∫ θ in (0 : ℝ)..1, w θ * iteratedFDeriv ℝ m g ((θ * u) • v) (fun _ => v)
    ContDiff ℝ 2 J ∧
    ∀ r ≤ 2, ∀ v : V n,
      ‖iteratedFDeriv ℝ r J v‖ ≤
        ((n : ℝ) ^ m * (2 * (m + 1 : ℝ)) ^ 2 * (Bg m + Bg (m + 1) + Bg (m + 2))) * (1 + ‖v‖) ^ m := by
  intro J
  -- Expand via multilinear_apply_const_eq_sum: J v = ∑ α, (∏ r, v (α r)) * I_α v
  let Iα : (Fin m → Fin n) → V n → ℝ := fun α v =>
    ∫ θ in (0 : ℝ)..1, w θ * iteratedFDeriv ℝ m g ((θ * u) • v) (fun r => axis (α r))
  have hJ_eq : J = fun v => ∑ α : Fin m → Fin n, (∏ r : Fin m, v (α r)) * Iα α v := by
    ext v
    dsimp only [J, Iα]
    have hpoint : ∀ θ : ℝ, w θ * iteratedFDeriv ℝ m g ((θ * u) • v) (fun _ => v) =
        ∑ α : Fin m → Fin n, (∏ r : Fin m, v (α r)) *
          (w θ * iteratedFDeriv ℝ m g ((θ * u) • v) (fun r => axis (α r))) := fun θ => by
      rw [multilinear_apply_const_eq_sum (iteratedFDeriv ℝ m g ((θ * u) • v)) v, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => by ring
    simp_rw [hpoint]
    rw [intervalIntegral.integral_finsetSum fun α _ => by
      have hc : Continuous (fun θ : ℝ => (∏ r : Fin m, v (α r)) *
          (w θ * iteratedFDeriv ℝ m g ((θ * u) • v) (fun r => axis (α r)))) :=
        continuous_const.mul (hw.mul ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => V n) ℝ (fun r => axis (α r))).continuous.comp
          ((hg.continuous_iteratedFDeriv (m := m) (by simp)).comp
            ((continuous_id.mul continuous_const).smul continuous_const))))
      exact hc.intervalIntegrable 0 1]
    refine Finset.sum_congr rfl fun α _ => intervalIntegral.integral_const_mul _ _
  -- Step A: C^2 smoothness and uniform derivative bounds on Iα α (bounded by Bg (m + r) for r ≤ 2!)
  have hIα_all : ∀ α : Fin m → Fin n,
      ContDiff ℝ 2 (Iα α) ∧
      ∀ r ≤ 2, ∀ v : V n, ‖iteratedFDeriv ℝ r (Iα α) v‖ ≤ Bg (m + r) := by
    intro α
    let H : V n → ℝ := fun x => iteratedFDeriv ℝ m g x (fun r => axis (α r))
    have hH_cd : ContDiff ℝ ∞ H := by
      let ev : ContinuousMultilinearMap ℝ (fun _ : Fin m => V n) ℝ →L[ℝ] ℝ :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => V n) ℝ (fun r => axis (α r))
      exact ev.contDiff.comp (hg.iteratedFDeriv_right (by simp))
    have hH_b : ∀ k ≤ 2, ∀ x : V n, ‖iteratedFDeriv ℝ k H x‖ ≤ Bg (m + k) := fun k hk x => by
      -- Express H = ev ∘ iteratedFDeriv m g with ‖ev‖ ≤ 1
      let ev : ContinuousMultilinearMap ℝ (fun _ : Fin m => V n) ℝ →L[ℝ] ℝ :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => V n) ℝ (fun r => axis (α r))
      have hev_norm : ‖ev‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun M => ?_
        rw [one_mul]
        refine (M.le_opNorm _).trans_eq ?_
        simp [axis]
      have hcomp := ev.iteratedFDeriv_comp_left ((hg.iteratedFDeriv_right (m := ∞) (i := m) (by simp)).contDiffAt (x := x)) (i := k) (by simp)
      have h1 : ‖iteratedFDeriv ℝ k H x‖ ≤ ‖ev‖ * ‖iteratedFDeriv ℝ k (iteratedFDeriv ℝ m g) x‖ := by
        change ‖iteratedFDeriv ℝ k (ev ∘ iteratedFDeriv ℝ m g) x‖ ≤ _
        rw [hcomp]
        exact ev.norm_compContinuousMultilinearMap_le _
      calc ‖iteratedFDeriv ℝ k H x‖ ≤ 1 * ‖iteratedFDeriv ℝ k (iteratedFDeriv ℝ m g) x‖ :=
            h1.trans (mul_le_mul_of_nonneg_right hev_norm (norm_nonneg _))
        _ ≤ ‖iteratedFDeriv ℝ (m + k) g x‖ := by
            rw [one_mul]; exact norm_iteratedFDeriv_iteratedFDeriv_le hg hk m x
        _ ≤ Bg (m + k) := hBg (m + k) x
    have hfd1 : ∀ v : V n, HasFDerivAt (Iα α)
        (∫ θ in (0 : ℝ)..1, (w θ * (θ * u)) • fderiv ℝ H ((θ * u) • v)) v := fun v =>
      hasFDerivAt_intervalIntegral_scale hH_cd w hw u v
    have hfd2 : ∀ v : V n, HasFDerivAt (fderiv ℝ (Iα α))
        (∫ θ in (0 : ℝ)..1, (w θ * (θ * u) * (θ * u)) • fderiv ℝ (fderiv ℝ H) ((θ * u) • v)) v := fun v => by
      have hfun : fderiv ℝ (Iα α) = fun x => ∫ θ in (0 : ℝ)..1, (w θ * (θ * u)) • fderiv ℝ H ((θ * u) • x) :=
        funext fun x => (hfd1 x).fderiv
      rw [hfun]
      exact hasFDerivAt_intervalIntegral_scale (hH_cd.fderiv_right (m := ∞) (by simp))
        (fun θ => w θ * (θ * u)) (hw.mul (continuous_id.mul continuous_const)) u v
    have hcd2 : ContDiff ℝ 2 (Iα α) := by
      rw [contDiff_two_iff_fderiv]
      refine ⟨fun v => (hfd1 v).differentiableAt, fun v => (hfd2 v).differentiableAt, ?_⟩
      have hfun2 : fderiv ℝ (fderiv ℝ (Iα α)) =
          fun x => ∫ θ in (0 : ℝ)..1, (w θ * (θ * u) * (θ * u)) • fderiv ℝ (fderiv ℝ H) ((θ * u) • x) :=
        funext fun x => (hfd2 x).fderiv
      rw [hfun2]
      exact continuous_iff_continuousAt.mpr fun v => by
        exact (hasFDerivAt_intervalIntegral_scale ((hH_cd.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp))
          (fun θ => w θ * (θ * u) * (θ * u))
          ((hw.mul (continuous_id.mul continuous_const)).mul (continuous_id.mul continuous_const)) u v).continuousAt
    refine ⟨hcd2, fun r hr v => ?_⟩
    interval_cases r
    · rw [norm_iteratedFDeriv_zero]
      have h0 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (f := fun θ => w θ * H ((θ * u) • v)) (C := Bg m) (fun θ hθ => by
          rw [uIoc_of_le zero_le_one] at hθ
          rw [norm_mul, Real.norm_eq_abs]
          have h1 : |w θ| ≤ 1 := hw_le θ ⟨hθ.1.le, hθ.2⟩
          have h2 : ‖H ((θ * u) • v)‖ ≤ Bg m := by
            have := hH_b 0 (by omega) ((θ * u) • v); simpa [norm_iteratedFDeriv_zero] using this
          calc |w θ| * ‖H ((θ * u) • v)‖ ≤ 1 * Bg m := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
            _ = Bg m := one_mul _)
      simpa [Iα, H] using h0
    · rw [norm_iteratedFDeriv_one, (hfd1 v).fderiv]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (f := fun θ => (w θ * (θ * u)) • fderiv ℝ H ((θ * u) • v)) (C := Bg (m + 1)) (fun θ hθ => by
          rw [uIoc_of_le zero_le_one] at hθ
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hθ.1.le, abs_of_nonneg hu0]
          have h1 : |w θ| * (θ * u) ≤ 1 := by
            have hw1 : |w θ| ≤ 1 := hw_le θ ⟨hθ.1.le, hθ.2⟩
            have htu : θ * u ≤ 1 := (mul_le_mul_of_nonneg_right hθ.2 hu0).trans (by rw [one_mul]; exact hu1)
            nlinarith [abs_nonneg (w θ), mul_nonneg hθ.1.le hu0]
          have h2 : ‖fderiv ℝ H ((θ * u) • v)‖ ≤ Bg (m + 1) := by
            have := hH_b 1 (by omega) ((θ * u) • v); rwa [norm_iteratedFDeriv_one] at this
          calc |w θ| * (θ * u) * ‖fderiv ℝ H ((θ * u) • v)‖ ≤ 1 * Bg (m + 1) :=
                mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
            _ = Bg (m + 1) := one_mul _)
      simpa using h1
    · rw [show ‖iteratedFDeriv ℝ 2 (Iα α) v‖ = ‖fderiv ℝ (fderiv ℝ (Iα α)) v‖ by
        rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one],
        (hfd2 v).fderiv]
      have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (f := fun θ => (w θ * (θ * u) * (θ * u)) • fderiv ℝ (fderiv ℝ H) ((θ * u) • v))
        (C := Bg (m + 2)) (fun θ hθ => by
          rw [uIoc_of_le zero_le_one] at hθ
          have hsm : ‖(w θ * (θ * u) * (θ * u)) • fderiv ℝ (fderiv ℝ H) ((θ * u) • v)‖ ≤
              |w θ * (θ * u) * (θ * u)| * ‖fderiv ℝ (fderiv ℝ H) ((θ * u) • v)‖ := by
            simpa [Real.norm_eq_abs] using
              ContinuousLinearMap.opNorm_smul_le (w θ * (θ * u) * (θ * u))
                (fderiv ℝ (fderiv ℝ H) ((θ * u) • v))
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hθ.1.le, abs_of_nonneg hu0] at hsm
          have h1 : |w θ| * (θ * u) * (θ * u) ≤ 1 := by
            have hw1 : |w θ| ≤ 1 := hw_le θ ⟨hθ.1.le, hθ.2⟩
            have htu : θ * u ≤ 1 := (mul_le_mul_of_nonneg_right hθ.2 hu0).trans (by rw [one_mul]; exact hu1)
            have htu2 : (θ * u) * (θ * u) ≤ 1 :=
              (mul_le_mul_of_nonneg_right htu (mul_nonneg hθ.1.le hu0)).trans (by rw [one_mul]; exact htu)
            nlinarith [abs_nonneg (w θ), mul_nonneg (mul_nonneg hθ.1.le hu0) (mul_nonneg hθ.1.le hu0)]
          have hD : ‖fderiv ℝ (fderiv ℝ H) ((θ * u) • v)‖ ≤ Bg (m + 2) := by
            have := hH_b 2 le_rfl ((θ * u) • v)
            rwa [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at this
          exact hsm.trans <| (mul_le_mul h1 hD (ContinuousLinearMap.opNorm_nonneg _) zero_le_one).trans_eq (one_mul _))
      simpa using h2
  -- Step B: C^∞ smoothness and derivative bound on monomial v ↦ ∏ r, v (α r)
  have hmono_all : ∀ {k : ℕ} (β : Fin k → Fin n),
      ContDiff ℝ ∞ (fun v : V n => ∏ r : Fin k, v (β r)) ∧
      ∀ a ≤ 2, ∀ v : V n, ‖iteratedFDeriv ℝ a (fun x : V n => ∏ r : Fin k, x (β r)) v‖ ≤
        ((k + 1 : ℝ) ^ a) * (1 + ‖v‖) ^ k := by
    intro k
    induction k with
    | zero =>
      intro β
      refine ⟨by simpa using (contDiff_const : ContDiff ℝ ∞ fun _ : V n => (1 : ℝ)), fun a _ v => ?_⟩
      simp only [Finset.univ_eq_empty, Finset.prod_empty, Nat.cast_zero, zero_add, one_pow, pow_zero, mul_one]
      cases a with
      | zero => simp [norm_iteratedFDeriv_zero]
      | succ a' => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero a')]; simp
    | succ k ih =>
      intro β
      have hprod_eq : (fun v : V n => ∏ r : Fin (k + 1), v (β r)) =
          fun v => v (β 0) * ∏ r : Fin k, v (β r.succ) := funext fun v => Fin.prod_univ_succ _
      have hlin_cd : ContDiff ℝ ∞ (fun v : V n => v (β 0)) := (EuclideanSpace.proj (β 0) : V n →L[ℝ] ℝ).contDiff
      obtain ⟨htail_cd, htail_b⟩ := ih (fun r => β r.succ)
      refine ⟨hprod_eq ▸ hlin_cd.mul htail_cd, fun a ha v => ?_⟩
      rw [hprod_eq]
      refine (norm_iteratedFDeriv_mul_le hlin_cd htail_cd v (by simp)).trans ?_
      -- Each term i ≤ a ≤ 2 has ‖D^i (proj (β 0)) v‖ ≤ (1 + ‖v‖) for i = 0, 1 for i = 1, 0 for i ≥ 2
      have hproj_b : ∀ i : ℕ, ‖iteratedFDeriv ℝ i (fun x : V n => x (β 0)) v‖ ≤ 1 + ‖v‖ := fun i => by
        cases i with
        | zero =>
          rw [norm_iteratedFDeriv_zero]
          have : ‖v (β 0)‖ ≤ ‖v‖ := PiLp.norm_apply_le v (β 0)
          linarith
        | succ i' =>
          cases i' with
          | zero =>
            rw [norm_iteratedFDeriv_one]
            have hf : fderiv ℝ (fun x : V n => x (β 0)) v = (EuclideanSpace.proj (β 0) : V n →L[ℝ] ℝ) :=
              (EuclideanSpace.proj (β 0) : V n →L[ℝ] ℝ).hasFDerivAt.fderiv
            rw [hf]
            have h1 : ‖(EuclideanSpace.proj (β 0) : V n →L[ℝ] ℝ)‖ ≤ 1 :=
              ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
                rw [one_mul]; exact PiLp.norm_apply_le x (β 0)
            linarith [norm_nonneg v]
          | succ i'' =>
            have h2 : ‖iteratedFDeriv ℝ (i'' + 2) (EuclideanSpace.proj (β 0) : V n →L[ℝ] ℝ) v‖ = 0 := by
              rw [show i'' + 2 = (i'' + 1) + 1 from rfl, ← norm_iteratedFDeriv_fderiv]
              have hf : fderiv ℝ (EuclideanSpace.proj (β 0) : V n →L[ℝ] ℝ) =
                  fun _ => (EuclideanSpace.proj (β 0) : V n →L[ℝ] ℝ) :=
                funext fun x => (EuclideanSpace.proj (β 0) : V n →L[ℝ] ℝ).hasFDerivAt.fderiv
              rw [hf, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i''), Pi.zero_apply, norm_zero]
            change ‖iteratedFDeriv ℝ (i'' + 2) (EuclideanSpace.proj (β 0) : V n →L[ℝ] ℝ) v‖ ≤ 1 + ‖v‖
            rw [h2]; positivity
      have hterm_le : ∀ i ∈ Finset.range (a + 1),
          (a.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun x : V n => x (β 0)) v‖ *
            ‖iteratedFDeriv ℝ (a - i) (fun x : V n => ∏ r : Fin k, x (β r.succ)) v‖ ≤
          (a.choose i : ℝ) * ((k + 1 : ℝ) ^ (a - i)) * (1 + ‖v‖) ^ (k + 1) := fun i hi => by
        have hi_le : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have h1 := hproj_b i
        have h2 := htail_b (a - i) (by omega) v
        calc (a.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun x : V n => x (β 0)) v‖ *
                ‖iteratedFDeriv ℝ (a - i) (fun x : V n => ∏ r : Fin k, x (β r.succ)) v‖
            ≤ (a.choose i : ℝ) * (1 + ‖v‖) * ((k + 1 : ℝ) ^ (a - i) * (1 + ‖v‖) ^ k) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2
                (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (by positivity))
          _ = (a.choose i : ℝ) * (k + 1 : ℝ) ^ (a - i) * (1 + ‖v‖) ^ (k + 1) := by rw [pow_succ']; ring
      refine (Finset.sum_le_sum hterm_le).trans ?_
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hbin : ∑ i ∈ Finset.range (a + 1), (a.choose i : ℝ) * (k + 1 : ℝ) ^ (a - i) =
          ((k + 1 : ℝ) + 1) ^ a := by
        rw [add_comm ((k + 1 : ℝ)) 1, add_pow]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [one_pow, one_mul, mul_comm]
      have hcast : ((k + 1 : ℕ) + 1 : ℝ) ^ a = ((k + 1 : ℝ) + 1) ^ a := by push_cast; ring
      rw [hbin, ← hcast]
  -- Combine Step A and Step B via norm_iteratedFDeriv_mul_le and sum over α : Fin m → Fin n
  rw [hJ_eq]
  have hterm_cd : ∀ α : Fin m → Fin n, ContDiff ℝ 2 (fun v : V n => (∏ r : Fin m, v (α r)) * Iα α v) := fun α =>
    ((hmono_all α).1.of_le (by simp)).mul (hIα_all α).1
  refine ⟨ContDiff.sum fun α _ => hterm_cd α, fun r hr v => ?_⟩
  have hsum_eq : iteratedFDeriv ℝ r (fun x : V n => ∑ α : Fin m → Fin n, (∏ j : Fin m, x (α j)) * Iα α x) v =
      ∑ α : Fin m → Fin n, iteratedFDeriv ℝ r (fun x : V n => (∏ j : Fin m, x (α j)) * Iα α x) v := by
    rw [congrFun (iteratedFDeriv_sum (u := Finset.univ) fun α _ => (hterm_cd α).of_le (by exact_mod_cast hr)) v,
      Finset.sum_apply]
  rw [hsum_eq]
  refine (norm_sum_le _ _).trans ?_
  have hα_bound : ∀ α : Fin m → Fin n,
      ‖iteratedFDeriv ℝ r (fun x : V n => (∏ j : Fin m, x (α j)) * Iα α x) v‖ ≤
        ((2 * (m + 1 : ℝ)) ^ 2 * (Bg m + Bg (m + 1) + Bg (m + 2))) * (1 + ‖v‖) ^ m := fun α => by
    refine (norm_iteratedFDeriv_mul_le ((hmono_all α).1.of_le (by simp)) (hIα_all α).1 v (by exact_mod_cast hr)).trans ?_
    have hsum_i : ∀ i ∈ Finset.range (r + 1),
        (r.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun x : V n => ∏ j : Fin m, x (α j)) v‖ *
          ‖iteratedFDeriv ℝ (r - i) (Iα α) v‖ ≤
        (r.choose i : ℝ) * ((m + 1 : ℝ) ^ 2 * (Bg m + Bg (m + 1) + Bg (m + 2))) * (1 + ‖v‖) ^ m := fun i hi => by
      have hi_le : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h1 := (hmono_all α).2 i (by omega) v
      have h2 := (hIα_all α).2 (r - i) (by omega) v
      have hm_pow : (m + 1 : ℝ) ^ i ≤ (m + 1 : ℝ) ^ 2 :=
        pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by omega)
      have hBg_le : Bg (m + (r - i)) ≤ Bg m + Bg (m + 1) + Bg (m + 2) := by
        have hri : r - i ≤ 2 := by omega
        interval_cases (r - i)
        · rw [add_zero]; linarith [hBg_nn m, hBg_nn (m + 1), hBg_nn (m + 2)]
        · linarith [hBg_nn m, hBg_nn (m + 1), hBg_nn (m + 2)]
        · linarith [hBg_nn m, hBg_nn (m + 1), hBg_nn (m + 2)]
      calc (r.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun x : V n => ∏ j : Fin m, x (α j)) v‖ *
              ‖iteratedFDeriv ℝ (r - i) (Iα α) v‖
          ≤ (r.choose i : ℝ) * ((m + 1 : ℝ) ^ i * (1 + ‖v‖) ^ m) * Bg (m + (r - i)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2
              (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (by positivity))
        _ ≤ (r.choose i : ℝ) * ((m + 1 : ℝ) ^ 2 * (1 + ‖v‖) ^ m) * (Bg m + Bg (m + 1) + Bg (m + 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm_pow (by positivity)) (Nat.cast_nonneg _))
              hBg_le (hBg_nn _) (mul_nonneg (Nat.cast_nonneg _) (by positivity))
        _ = (r.choose i : ℝ) * ((m + 1 : ℝ) ^ 2 * (Bg m + Bg (m + 1) + Bg (m + 2))) * (1 + ‖v‖) ^ m := by ring
    refine (Finset.sum_le_sum hsum_i).trans ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    have hch : (∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ)) = (2 : ℝ) ^ r := by
      have := Nat.sum_range_choose r
      exact_mod_cast this
    rw [hch]
    have h2r : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ 2 := pow_le_pow_right₀ (by norm_num) hr
    have hnn : 0 ≤ ((m + 1 : ℝ) ^ 2 * (Bg m + Bg (m + 1) + Bg (m + 2))) * (1 + ‖v‖) ^ m :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith [hBg_nn m, hBg_nn (m + 1), hBg_nn (m + 2)])) (by positivity)
    calc (2 : ℝ) ^ r * ((m + 1 : ℝ) ^ 2 * (Bg m + Bg (m + 1) + Bg (m + 2))) * (1 + ‖v‖) ^ m
        = (2 : ℝ) ^ r * (((m + 1 : ℝ) ^ 2 * (Bg m + Bg (m + 1) + Bg (m + 2))) * (1 + ‖v‖) ^ m) := by ring
      _ ≤ (2 : ℝ) ^ 2 * (((m + 1 : ℝ) ^ 2 * (Bg m + Bg (m + 1) + Bg (m + 2))) * (1 + ‖v‖) ^ m) :=
          mul_le_mul_of_nonneg_right h2r hnn
      _ = (2 * (m + 1 : ℝ)) ^ 2 * (Bg m + Bg (m + 1) + Bg (m + 2)) * (1 + ‖v‖) ^ m := by ring
  calc ∑ α : Fin m → Fin n, ‖iteratedFDeriv ℝ r (fun x : V n => (∏ j : Fin m, x (α j)) * Iα α x) v‖
      ≤ ∑ _α : Fin m → Fin n, (((2 * (m + 1 : ℝ)) ^ 2 * (Bg m + Bg (m + 1) + Bg (m + 2))) * (1 + ‖v‖) ^ m) :=
        Finset.sum_le_sum fun α _ => hα_bound α
    _ = ((n : ℝ) ^ m * (2 * (m + 1 : ℝ)) ^ 2 * (Bg m + Bg (m + 1) + Bg (m + 2))) * (1 + ‖v‖) ^ m := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_pi]; ring

/-- Uniform `C^2_v` polynomial bound on `evalCoeff φ g u · w` for ALL `u ∈ [0, 1]` and `g.AllConstLe M_c`! -/
private theorem exists_evalCoeff_C2v_bound (B : ℕ → ℝ) (hB_nn : ∀ m, 0 ≤ B m)
    (M_c : ℝ) (hMc : 0 ≤ M_c) (g : SymCoeff n) :
    ∃ C_g : ℝ, 0 ≤ C_g ∧
      ∀ {φ : V n → ℝ}, ContDiff ℝ ∞ φ → (∀ m x, ‖iteratedFDeriv ℝ m φ x‖ ≤ B m) →
      g.AllConstLe M_c → ∀ {u : ℝ}, 0 ≤ u → u ≤ 1 → ∀ (w : ℝ),
        ContDiff ℝ 2 (fun v : V n => evalCoeff φ g u v w) ∧
        ∀ r ≤ 2, ∀ v : V n,
          ‖iteratedFDeriv ℝ r (fun x : V n => evalCoeff φ g u x w) v‖ ≤ C_g * (1 + ‖v‖ + |w|) ^ g.deg := by
  induction g with
  | const c =>
    refine ⟨M_c, hMc, fun _ _ hc _ _ _ w => ⟨contDiff_const, fun r _ v => ?_⟩⟩
    simp only [SymCoeff.deg, pow_zero, mul_one]
    cases r with
    | zero => simp only [evalCoeff, norm_iteratedFDeriv_zero]; exact hc
    | succ r' => rw [show (fun _ : V n => evalCoeff _ (.const c) _ _ w) = fun _ => c from rfl,
        iteratedFDeriv_const_of_ne (Nat.succ_ne_zero r')]; simp [hMc]
  | varU =>
    refine ⟨1, zero_le_one, fun _ _ _ u hu0 hu1 w => ⟨contDiff_const, fun r _ v => ?_⟩⟩
    simp only [SymCoeff.deg, pow_zero, mul_one]
    cases r with
    | zero =>
      simp only [evalCoeff, norm_iteratedFDeriv_zero, Complex.norm_real, Real.norm_of_nonneg hu0]; exact hu1
    | succ r' => rw [show (fun _ : V n => evalCoeff _ .varU u _ w) = fun _ => (u : ℂ) from rfl,
        iteratedFDeriv_const_of_ne (Nat.succ_ne_zero r')]; simp
  | varW =>
    refine ⟨1, zero_le_one, fun _ _ _ _ _ _ w => ⟨contDiff_const, fun r _ v => ?_⟩⟩
    simp only [SymCoeff.deg, pow_one, one_mul]
    cases r with
    | zero =>
      simp only [evalCoeff, norm_iteratedFDeriv_zero, Complex.norm_real, Real.norm_eq_abs]
      linarith [norm_nonneg v]
    | succ r' => rw [show (fun _ : V n => evalCoeff _ .varW _ _ w) = fun _ => (w : ℂ) from rfl,
        iteratedFDeriv_const_of_ne (Nat.succ_ne_zero r')]; simp; positivity
  | phiD k =>
    let Ck : ℝ := (n : ℝ) ^ (k + 2) * (2 * (k + 3 : ℝ)) ^ 2 * (B (k + 2) + B (k + 3) + B (k + 4))
    refine ⟨Ck, mul_nonneg (by positivity) (by linarith [hB_nn (k + 2), hB_nn (k + 3), hB_nn (k + 4)]),
      fun {φ} hφ hB _ u hu0 hu1 w => ?_⟩
    have hbase := iteratedFDeriv_v_scaled_integral_bound hφ hB_nn hB (fun θ => (1 - θ) * θ ^ k)
      ((continuous_const.sub continuous_id).mul (continuous_id.pow k))
      (fun θ hθ => by
        rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hθ.2) (pow_nonneg hθ.1 k))]
        have h1 : 1 - θ ≤ 1 := by linarith [hθ.1]
        have h2 : θ ^ k ≤ 1 := pow_le_one₀ hθ.1 hθ.2
        nlinarith [sub_nonneg.mpr hθ.2, pow_nonneg hθ.1 k])
      (k + 2) hu0 hu1
    have hfun : (fun x : V n => evalCoeff φ (.phiD k) u x w) =
        Complex.ofRealCLM ∘ (fun x => phiScaledDeriv φ k u x) := rfl
    refine ⟨hfun ▸ Complex.ofRealCLM.contDiff.comp hbase.1, fun r hr v => ?_⟩
    have hcd_phi : ContDiff ℝ 2 (fun x : V n => phiScaledDeriv φ k u x) := hbase.1
    rw [hfun, Complex.ofRealCLM.iteratedFDeriv_comp_left hcd_phi.contDiffAt (by exact_mod_cast hr)]
    have hnorm : ‖Complex.ofRealCLM.compContinuousMultilinearMap (iteratedFDeriv ℝ r (phiScaledDeriv φ k u) v)‖ ≤
        ‖iteratedFDeriv ℝ r (phiScaledDeriv φ k u) v‖ := by
      refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun z => ?_
      change ‖((iteratedFDeriv ℝ r (phiScaledDeriv φ k u) v z : ℝ) : ℂ)‖ ≤ _
      rw [Complex.norm_real]
      exact (iteratedFDeriv ℝ r (phiScaledDeriv φ k u) v).le_opNorm z
    refine hnorm.trans ((hbase.2 r hr v).trans ?_)
    have hcast : ((k + 2 : ℕ) + 1 : ℝ) = (k + 3 : ℝ) := by push_cast; ring
    rw [hcast]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith [abs_nonneg w]) (k + 2))
      (mul_nonneg (by positivity) (by linarith [hB_nn (k + 2), hB_nn (k + 3), hB_nn (k + 4)]))
  | gradPhiD k j =>
    let Ck : ℝ := (n : ℝ) ^ (k + 1) * (2 * (k + 2 : ℝ)) ^ 2 * (B (k + 2) + B (k + 3) + B (k + 4))
    refine ⟨Ck, mul_nonneg (by positivity) (by linarith [hB_nn (k + 2), hB_nn (k + 3), hB_nn (k + 4)]),
      fun {φ} hφ hB _ u hu0 hu1 w => ?_⟩
    have hbase := iteratedFDeriv_v_scaled_integral_bound (contDiff_gradient_coord hφ j)
      (fun m => hB_nn (m + 1)) (fun m x => (norm_iteratedFDeriv_gradient_coord_le hφ j m x).trans (hB (m + 1) x))
      (fun θ => θ ^ k) (continuous_id.pow k)
      (fun θ hθ => by rw [abs_of_nonneg (pow_nonneg hθ.1 k)]; exact pow_le_one₀ hθ.1 hθ.2)
      (k + 1) hu0 hu1
    have hfun : (fun x : V n => evalCoeff φ (.gradPhiD k j) u x w) =
        Complex.ofRealCLM ∘ (fun x => gradPhiScaledDeriv φ k u x j) := rfl
    refine ⟨hfun ▸ Complex.ofRealCLM.contDiff.comp hbase.1, fun r hr v => ?_⟩
    have hcd_gphi : ContDiff ℝ 2 (fun x : V n => gradPhiScaledDeriv φ k u x j) := hbase.1
    rw [hfun, Complex.ofRealCLM.iteratedFDeriv_comp_left hcd_gphi.contDiffAt (by exact_mod_cast hr)]
    have hnorm : ‖Complex.ofRealCLM.compContinuousMultilinearMap (iteratedFDeriv ℝ r (fun x => gradPhiScaledDeriv φ k u x j) v)‖ ≤
        ‖iteratedFDeriv ℝ r (fun x => gradPhiScaledDeriv φ k u x j) v‖ := by
      refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun z => ?_
      change ‖((iteratedFDeriv ℝ r (fun x => gradPhiScaledDeriv φ k u x j) v z : ℝ) : ℂ)‖ ≤ _
      rw [Complex.norm_real]
      exact (iteratedFDeriv ℝ r (fun x => gradPhiScaledDeriv φ k u x j) v).le_opNorm z
    refine hnorm.trans ((hbase.2 r hr v).trans ?_)
    have hcast : ((k + 1 : ℕ) + 1 : ℝ) = (k + 2 : ℝ) := by push_cast; ring
    rw [hcast]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith [abs_nonneg w]) (k + 1))
      (mul_nonneg (by positivity) (by linarith [hB_nn (k + 2), hB_nn (k + 3), hB_nn (k + 4)]))
  | add a b iha ihb =>
    obtain ⟨Ca, hCa, hba⟩ := iha
    obtain ⟨Cb, hCb, hbb⟩ := ihb
    refine ⟨Ca + Cb, add_nonneg hCa hCb, fun {φ} hφ hB hab u hu0 hu1 w => ?_⟩
    obtain ⟨hda, ha⟩ := hba hφ hB hab.1 hu0 hu1 w
    obtain ⟨hdb, hb⟩ := hbb hφ hB hab.2 hu0 hu1 w
    refine ⟨hda.add hdb, fun r hr v => ?_⟩
    have hsum : iteratedFDeriv ℝ r (fun x : V n => evalCoeff φ a u x w + evalCoeff φ b u x w) v =
        iteratedFDeriv ℝ r (fun x : V n => evalCoeff φ a u x w) v +
        iteratedFDeriv ℝ r (fun x : V n => evalCoeff φ b u x w) v :=
      congrFun (iteratedFDeriv_add (hda.of_le (by exact_mod_cast hr)) (hdb.of_le (by exact_mod_cast hr))) v
    rw [show (fun x : V n => evalCoeff φ (.add a b) u x w) =
      fun x => evalCoeff φ a u x w + evalCoeff φ b u x w from rfl, hsum]
    have hge1 : (1 : ℝ) ≤ 1 + ‖v‖ + |w| := by linarith [norm_nonneg v, abs_nonneg w]
    calc ‖iteratedFDeriv ℝ r (fun x => evalCoeff φ a u x w) v +
            iteratedFDeriv ℝ r (fun x => evalCoeff φ b u x w) v‖
        ≤ ‖iteratedFDeriv ℝ r (fun x => evalCoeff φ a u x w) v‖ +
            ‖iteratedFDeriv ℝ r (fun x => evalCoeff φ b u x w) v‖ := norm_add_le _ _
      _ ≤ Ca * (1 + ‖v‖ + |w|) ^ a.deg + Cb * (1 + ‖v‖ + |w|) ^ b.deg :=
          add_le_add (ha r hr v) (hb r hr v)
      _ ≤ Ca * (1 + ‖v‖ + |w|) ^ max a.deg b.deg + Cb * (1 + ‖v‖ + |w|) ^ max a.deg b.deg :=
          add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hge1 (le_max_left _ _)) hCa)
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hge1 (le_max_right _ _)) hCb)
      _ = (Ca + Cb) * (1 + ‖v‖ + |w|) ^ (SymCoeff.add a b).deg := by simp [SymCoeff.deg]; ring
  | mul a b iha ihb =>
    obtain ⟨Ca, hCa, hba⟩ := iha
    obtain ⟨Cb, hCb, hbb⟩ := ihb
    refine ⟨4 * Ca * Cb, mul_nonneg (mul_nonneg (by norm_num) hCa) hCb, fun {φ} hφ hB hab u hu0 hu1 w => ?_⟩
    obtain ⟨hda, ha⟩ := hba hφ hB hab.1 hu0 hu1 w
    obtain ⟨hdb, hb⟩ := hbb hφ hB hab.2 hu0 hu1 w
    refine ⟨hda.mul hdb, fun r hr v => ?_⟩
    change ‖iteratedFDeriv ℝ r (fun x : V n => evalCoeff φ a u x w * evalCoeff φ b u x w) v‖ ≤ _
    refine (norm_iteratedFDeriv_mul_le hda hdb v (by exact_mod_cast hr)).trans ?_
    have hterm : ∀ i ∈ Finset.range (r + 1),
        (r.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun x => evalCoeff φ a u x w) v‖ *
          ‖iteratedFDeriv ℝ (r - i) (fun x => evalCoeff φ b u x w) v‖ ≤
        (r.choose i : ℝ) * (Ca * Cb) * (1 + ‖v‖ + |w|) ^ (a.deg + b.deg) := fun i hi => by
      have hi_le : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      calc _ ≤ (r.choose i : ℝ) * (Ca * (1 + ‖v‖ + |w|) ^ a.deg) * (Cb * (1 + ‖v‖ + |w|) ^ b.deg) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (ha i (by omega) v) (Nat.cast_nonneg _))
              (hb (r - i) (by omega) v) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (by positivity))
        _ = (r.choose i : ℝ) * (Ca * Cb) * (1 + ‖v‖ + |w|) ^ (a.deg + b.deg) := by rw [pow_add]; ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    have hch : (∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ)) = (2 : ℝ) ^ r := by
      exact_mod_cast Nat.sum_range_choose r
    rw [hch]
    have h2r : (2 : ℝ) ^ r ≤ 4 := by
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hr; norm_num at this ⊢; exact this
    have hnn : 0 ≤ Ca * Cb * (1 + ‖v‖ + |w|) ^ (a.deg + b.deg) :=
      mul_nonneg (mul_nonneg hCa hCb) (by positivity)
    calc (2 : ℝ) ^ r * (Ca * Cb) * (1 + ‖v‖ + |w|) ^ (a.deg + b.deg)
        ≤ 4 * (Ca * Cb * (1 + ‖v‖ + |w|) ^ (a.deg + b.deg)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right h2r hnn
      _ = 4 * Ca * Cb * (1 + ‖v‖ + |w|) ^ (SymCoeff.mul a b).deg := by simp [SymCoeff.deg]; ring

/-- Sharp `C^2_v` bound on phase factor `Φ(v) = exp(i p_last φ_u(v))`. -/
private theorem wavePhase_C2v_bound {φ : V n → ℝ} {C_phi : ℝ} (hCphi_nn : 0 ≤ C_phi)
    {p : V (n + 1)} {u : ℝ} (hplast : |p (Fin.last n)| ≤ 2)
    (hphi_cd : ContDiff ℝ 2 (phiScaled φ u))
    (hphi_b : ∀ r ≤ 2, ∀ v : V n, ‖iteratedFDeriv ℝ r (phiScaled φ u) v‖ ≤ C_phi * (1 + ‖v‖) ^ 2) :
    let Φ : V n → ℂ := fun v => Complex.exp (Complex.I * ((p (Fin.last n) * phiScaled φ u v : ℝ) : ℂ))
    ContDiff ℝ 2 Φ ∧
    ∀ r ≤ 2, ∀ v : V n, ‖iteratedFDeriv ℝ r Φ v‖ ≤ (1 + 2 * C_phi + 4 * C_phi ^ 2) * (1 + ‖v‖) ^ (2 * r) := by
  intro Φ
  let C_exp : ℝ := 1 + 2 * C_phi + 4 * C_phi ^ 2
  let ψ : V n → ℂ := fun x => Complex.I * ((p (Fin.last n) * phiScaled φ u x : ℝ) : ℂ)
  let L : ℝ →L[ℝ] ℂ := (Complex.I * (p (Fin.last n) : ℂ)) • Complex.ofRealCLM
  have hψ_eq : ψ = L ∘ phiScaled φ u := by ext z; simp [ψ, L, Complex.ofRealCLM_apply]; ring
  have hψ_cd : ContDiff ℝ 2 ψ :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hphi_cd))
  have hΦ_cd : ContDiff ℝ 2 Φ := hψ_cd.cexp
  have hΦ_norm : ∀ v : V n, ‖Φ v‖ = 1 := fun v => by
    dsimp only [Φ]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  have hψ_d1 : ∀ x : V n, ‖fderiv ℝ ψ x‖ ≤ 2 * C_phi * (1 + ‖x‖) ^ 2 := fun x => by
    rw [hψ_eq, (L.hasFDerivAt.comp x ((hphi_cd.differentiable (by norm_num) x).hasFDerivAt)).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
    change ‖Complex.I * (p (Fin.last n) : ℂ) * ((fderiv ℝ (phiScaled φ u) x z : ℝ) : ℂ)‖ ≤ _
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs]
    have hfb := hphi_b 1 (by omega) x
    rw [norm_iteratedFDeriv_one] at hfb
    have h1 := ((fderiv ℝ (phiScaled φ u) x).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right hfb (norm_nonneg z))
    exact (mul_le_mul hplast h1 (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  have hψ_d2 : ∀ x : V n, ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ 2 * C_phi * (1 + ‖x‖) ^ 2 := fun x => by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv, hψ_eq,
      L.iteratedFDeriv_comp_left hphi_cd.contDiffAt (i := 2) le_rfl]
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun z => ?_
    change ‖Complex.I * (p (Fin.last n) : ℂ) * ((iteratedFDeriv ℝ 2 (phiScaled φ u) x z : ℝ) : ℂ)‖ ≤ _
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs]
    have h1 := ((iteratedFDeriv ℝ 2 (phiScaled φ u) x).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (hphi_b 2 le_rfl x) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
    exact (mul_le_mul hplast h1 (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  refine ⟨hΦ_cd, fun r hr v => ?_⟩
  interval_cases r
  · rw [norm_iteratedFDeriv_zero, hΦ_norm]
    simp only [mul_zero, pow_zero, mul_one]
    nlinarith [sq_nonneg C_phi]
  · rw [norm_iteratedFDeriv_one]
    have hd : HasFDerivAt Φ (Φ v • fderiv ℝ ψ v) v :=
      (hψ_cd.differentiable (by norm_num) v).hasFDerivAt.cexp
    rw [hd.fderiv, norm_smul, hΦ_norm, one_mul]
    have hC : 2 * C_phi ≤ C_exp := by dsimp only [C_exp]; nlinarith [sq_nonneg C_phi]
    exact (hψ_d1 v).trans (mul_le_mul_of_nonneg_right hC (by positivity))
  · rw [show ‖iteratedFDeriv ℝ 2 Φ v‖ = ‖fderiv ℝ (fderiv ℝ Φ) v‖ by
      rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]]
    have hfd_eq : fderiv ℝ Φ = Φ • fderiv ℝ ψ :=
      funext fun x => ((hψ_cd.differentiable (by norm_num) x).hasFDerivAt.cexp).fderiv
    rw [hfd_eq]
    have hd1 : HasFDerivAt Φ (Φ v • fderiv ℝ ψ v) v :=
      (hψ_cd.differentiable (by norm_num) v).hasFDerivAt.cexp
    have hd2 : HasFDerivAt (fderiv ℝ ψ) (fderiv ℝ (fderiv ℝ ψ) v) v :=
      ((hψ_cd.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) v).hasFDerivAt
    rw [(hd1.smul hd2).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
    simp only [clm_add_apply, clm_smul_apply, ContinuousLinearMap.smulRight_apply]
    refine (norm_add_le _ _).trans ?_
    have hpow : (1 + ‖v‖) ^ 2 ≤ (1 + ‖v‖) ^ 4 :=
      pow_le_pow_right₀ (by linarith [norm_nonneg v]) (by norm_num)
    have ht1 : ‖Φ v • fderiv ℝ (fderiv ℝ ψ) v z‖ ≤ 2 * C_phi * (1 + ‖v‖) ^ 4 * ‖z‖ := by
      rw [norm_smul, hΦ_norm, one_mul]
      exact ((fderiv ℝ (fderiv ℝ ψ) v).le_opNorm z).trans
        (mul_le_mul_of_nonneg_right ((hψ_d2 v).trans (mul_le_mul_of_nonneg_left hpow (by positivity))) (norm_nonneg z))
    have ht2 : ‖(Φ v • fderiv ℝ ψ v) z • fderiv ℝ ψ v‖ ≤ 4 * C_phi ^ 2 * (1 + ‖v‖) ^ 4 * ‖z‖ := by
      rw [norm_smul, clm_smul_apply, norm_smul, hΦ_norm, one_mul]
      have h1 := ((fderiv ℝ ψ v).le_opNorm z).trans (mul_le_mul_of_nonneg_right (hψ_d1 v) (norm_nonneg z))
      exact (mul_le_mul h1 (hψ_d1 v) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hsum := add_le_add ht1 ht2
    have hC : 2 * C_phi + 4 * C_phi ^ 2 ≤ C_exp := by dsimp only [C_exp]; linarith
    refine hsum.trans ?_
    calc 2 * C_phi * (1 + ‖v‖) ^ 4 * ‖z‖ + 4 * C_phi ^ 2 * (1 + ‖v‖) ^ 4 * ‖z‖
        = (2 * C_phi + 4 * C_phi ^ 2) * ((1 + ‖v‖) ^ 4 * ‖z‖) := by ring
      _ ≤ C_exp * ((1 + ‖v‖) ^ 4 * ‖z‖) := mul_le_mul_of_nonneg_right hC (by positivity)
      _ = C_exp * (1 + ‖v‖) ^ (2 * 2) * ‖z‖ := by ring

private theorem norm_iteratedFDeriv_two_comp_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → ℂ} {g : E → F} {v : E} {M1 M2 D1 D2 : ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ 2 g)
    (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (hD1 : 0 ≤ D1) (hD2 : 0 ≤ D2)
    (hf1 : ∀ z : F, ‖fderiv ℝ f (g v) z‖ ≤ M1 * ‖z‖)
    (hf2 : ∀ z₁ z₂ : F, ‖fderiv ℝ (fderiv ℝ f) (g v) z₁ z₂‖ ≤ M2 * ‖z₁‖ * ‖z₂‖)
    (hg1 : ‖fderiv ℝ g v‖ ≤ D1) (hg2 : ‖fderiv ℝ (fderiv ℝ g) v‖ ≤ D2) :
    ‖iteratedFDeriv ℝ 2 (fun x => f (g x)) v‖ ≤ M1 * D2 + M2 * D1 ^ 2 := by
  rw [norm_iteratedFDeriv_two (fun x => f (g x)) v]
  have hfd_eq : fderiv ℝ (fun x => f (g x)) = fun x => (fderiv ℝ f (g x)).comp (fderiv ℝ g x) :=
    funext fun x => ((hf.differentiable (by simp) (g x)).hasFDerivAt.comp x
      (hg.differentiable (by norm_num) x).hasFDerivAt).fderiv
  rw [hfd_eq]
  have h1d : HasFDerivAt (fun x => fderiv ℝ f (g x))
      ((fderiv ℝ (fderiv ℝ f) (g v)).comp (fderiv ℝ g v)) v :=
    hasFDerivAt_fderiv_comp hf hg
  have h2d : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) v) v :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) v).hasFDerivAt
  rw [(h1d.clm_comp h2d).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z₁ => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z₂ => ?_
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
    clm_add_apply, ContinuousLinearMap.compL_apply]
  refine (norm_add_le _ _).trans ?_
  have ht1 : ‖fderiv ℝ f (g v) (fderiv ℝ (fderiv ℝ g) v z₁ z₂)‖ ≤ M1 * D2 * ‖z₁‖ * ‖z₂‖ := by
    have h2 : ‖fderiv ℝ (fderiv ℝ g) v z₁ z₂‖ ≤ D2 * ‖z₁‖ * ‖z₂‖ :=
      ((fderiv ℝ (fderiv ℝ g) v z₁).le_opNorm z₂).trans
        (mul_le_mul_of_nonneg_right (((fderiv ℝ (fderiv ℝ g) v).le_opNorm z₁).trans
          (mul_le_mul_of_nonneg_right hg2 (norm_nonneg z₁))) (norm_nonneg z₂))
    exact ((hf1 _).trans (mul_le_mul_of_nonneg_left h2 hM1)).trans_eq (by ring)
  have ht2 : ‖fderiv ℝ (fderiv ℝ f) (g v) (fderiv ℝ g v z₁) (fderiv ℝ g v z₂)‖ ≤ M2 * D1 ^ 2 * ‖z₁‖ * ‖z₂‖ := by
    have hdz1 := ((fderiv ℝ g v).le_opNorm z₁).trans (mul_le_mul_of_nonneg_right hg1 (norm_nonneg z₁))
    have hdz2 := ((fderiv ℝ g v).le_opNorm z₂).trans (mul_le_mul_of_nonneg_right hg1 (norm_nonneg z₂))
    exact ((hf2 _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left hdz1 hM2) hdz2
      (norm_nonneg _) (by positivity))).trans_eq (by ring)
  exact (add_le_add ht1 ht2).trans_eq (by ring)

private theorem Zpu_C2v_bounds {φ : V n → ℝ} {C_phi : ℝ} (hCphi_nn : 0 ≤ C_phi)
    {p : V (n + 1)} {u w : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hphi_cd : ContDiff ℝ 2 (phiScaled φ u))
    (hphi_b : ∀ r ≤ 2, ∀ v : V n, ‖iteratedFDeriv ℝ r (phiScaled φ u) v‖ ≤ C_phi * (1 + ‖v‖) ^ 2) :
    let Z : V n → V (n + 1) := fun v => Zpu φ p u v w
    ContDiff ℝ 2 Z ∧
    (∀ v : V n, ‖fderiv ℝ Z v‖ ≤ (1 + C_phi) * (1 + ‖v‖) ^ 2) ∧
    (∀ v : V n, ‖fderiv ℝ (fderiv ℝ Z) v‖ ≤ C_phi * (1 + ‖v‖) ^ 2) := by
  intro Z
  have hZ_cd : ContDiff ℝ 2 Z := by
    have heq : Z = fun v => insertLastCLM n (v, u * phiScaled φ u v) - (2 * w) • p := rfl
    rw [heq]
    exact ((insertLastCLM n).contDiff.comp (contDiff_id.prodMk (contDiff_const.mul hphi_cd))).sub contDiff_const
  refine ⟨hZ_cd, fun v => ?_, fun v => ?_⟩
  · have hd : HasFDerivAt Z
        ((insertLastCLM n).comp ((ContinuousLinearMap.id ℝ (V n)).prod (u • fderiv ℝ (phiScaled φ u) v))) v := by
      have h1 := ((hphi_cd.differentiable (by norm_num) v).hasFDerivAt).const_mul u
      simpa [Z, Zpu, insertLastCLM] using
        ((insertLastCLM n).hasFDerivAt.comp v ((hasFDerivAt_id v).prodMk h1)).sub_const ((2 * w) • p)
    rw [hd.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
    change ‖insertV (Fin.last n) z (u * fderiv ℝ (phiScaled φ u) v z)‖ ≤ _
    have hsq : ‖insertV (Fin.last n) z (u * fderiv ℝ (phiScaled φ u) v z)‖ ≤
        ‖z‖ + |u * fderiv ℝ (phiScaled φ u) v z| := by
      have h1 := insertLast_norm_sq z (u * fderiv ℝ (phiScaled φ u) v z)
      have h2 : ‖z‖ ^ 2 + (u * fderiv ℝ (phiScaled φ u) v z) ^ 2 ≤ (‖z‖ + |u * fderiv ℝ (phiScaled φ u) v z|) ^ 2 := by
        rw [add_sq, sq_abs]; nlinarith [norm_nonneg z, abs_nonneg (u * fderiv ℝ (phiScaled φ u) v z)]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (h1.trans_le h2)
    have h2 : |u * fderiv ℝ (phiScaled φ u) v z| ≤ C_phi * (1 + ‖v‖) ^ 2 * ‖z‖ := by
      rw [abs_mul, abs_of_nonneg hu0]
      have hfb := hphi_b 1 (by omega) v
      rw [norm_iteratedFDeriv_one] at hfb
      have h3 : |fderiv ℝ (phiScaled φ u) v z| ≤ C_phi * (1 + ‖v‖) ^ 2 * ‖z‖ := by
        simpa [Real.norm_eq_abs] using ((fderiv ℝ (phiScaled φ u) v).le_opNorm z).trans
          (mul_le_mul_of_nonneg_right hfb (norm_nonneg z))
      exact (mul_le_mul hu1 h3 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h1pow : (1 : ℝ) ≤ (1 + ‖v‖) ^ 2 := one_le_pow₀ (by linarith [norm_nonneg v])
    have hz1 : ‖z‖ ≤ (1 + ‖v‖) ^ 2 * ‖z‖ := by
      calc ‖z‖ = 1 * ‖z‖ := (one_mul _).symm
        _ ≤ (1 + ‖v‖) ^ 2 * ‖z‖ := mul_le_mul_of_nonneg_right h1pow (norm_nonneg z)
    exact hsq.trans <| (add_le_add hz1 h2).trans_eq (by ring)
  · have hZ_split : Z = fun x => insertV (Fin.last n) x 0 - (2 * w) • p + (u * phiScaled φ u x) • axis (Fin.last n) := by
      ext x k
      rcases Fin.eq_self_or_eq_succAbove (Fin.last n) k with rfl | ⟨j, rfl⟩
      · simp [Z, Zpu, axis, insertV_apply_self, EuclideanSpace.single]; ring
      · rw [show Z x = Zpu φ p u x w from rfl, Zpu, PiLp.add_apply, PiLp.sub_apply, PiLp.sub_apply,
          insertV_apply_succAbove, insertV_apply_succAbove]
        simp [axis, EuclideanSpace.single]
    let L0 : V n →L[ℝ] V (n + 1) := (insertLastCLM n).comp ((ContinuousLinearMap.id ℝ (V n)).prod 0)
    let L1 : ℝ →L[ℝ] V (n + 1) := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (u • axis (Fin.last n))
    have hfd_eq : fderiv ℝ Z = fun x => L0 + L1.comp (fderiv ℝ (phiScaled φ u) x) := funext fun x => by
      have h1 : HasFDerivAt (fun z => insertV (Fin.last n) z 0 - (2 * w) • p) L0 x := by
        simpa [L0, insertLastCLM] using L0.hasFDerivAt.sub_const ((2 * w) • p)
      have h2 : HasFDerivAt (fun z => (u * phiScaled φ u z) • axis (Fin.last n))
          (L1.comp (fderiv ℝ (phiScaled φ u) x)) x := by
        have hfun : (fun z => (u * phiScaled φ u z) • axis (Fin.last n)) = L1 ∘ phiScaled φ u := by
          ext z; simp [L1, smul_smul, mul_comm]
        rw [hfun]
        exact L1.hasFDerivAt.comp x (hphi_cd.differentiable (by norm_num) x).hasFDerivAt
      rw [hZ_split]; exact (h1.add h2).fderiv
    have hL1_norm : ‖L1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => by
      change ‖r • (u • axis (Fin.last n))‖ ≤ 1 * ‖r‖
      rw [norm_smul, norm_smul, axis, EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one,
        Real.norm_of_nonneg hu0, one_mul]
      exact (mul_le_mul_of_nonneg_left hu1 (norm_nonneg r)).trans_eq (mul_one _)
    rw [hfd_eq]
    have hd2 : HasFDerivAt (fun x => L0 + L1.comp (fderiv ℝ (phiScaled φ u) x))
        ((ContinuousLinearMap.compL ℝ (V n) ℝ (V (n + 1)) L1).comp (fderiv ℝ (fderiv ℝ (phiScaled φ u)) v)) v :=
      ((ContinuousLinearMap.compL ℝ (V n) ℝ (V (n + 1)) L1).hasFDerivAt.comp v
        ((hphi_cd.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) v).hasFDerivAt).const_add L0
    rw [hd2.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
    change ‖L1.comp (fderiv ℝ (fderiv ℝ (phiScaled φ u)) v z)‖ ≤ _
    have h1 : ‖L1.comp (fderiv ℝ (fderiv ℝ (phiScaled φ u)) v z)‖ ≤ ‖fderiv ℝ (fderiv ℝ (phiScaled φ u)) v z‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
      exact (L1.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hL1_norm (norm_nonneg _)).trans
        (by rw [one_mul]; exact (fderiv ℝ (fderiv ℝ (phiScaled φ u)) v z).le_opNorm y))
    have hfb := hphi_b 2 le_rfl v
    rw [norm_iteratedFDeriv_two] at hfb
    exact h1.trans (((fderiv ℝ (fderiv ℝ (phiScaled φ u)) v).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right hfb (norm_nonneg z)))

private theorem freeEvol_fderiv_C2_bounds (τ : ℝ) (H : 𝓢(V (n + 1), ℂ)) :
    (∀ x z : V (n + 1),
      ‖fderiv ℝ (freeEvol τ H) x z‖ ≤ (∑ i : Fin (n + 1), ‖freeEvol τ (coordDeriv i H) x‖) * ‖z‖) ∧
    (∀ x z₁ z₂ : V (n + 1),
      ‖fderiv ℝ (fderiv ℝ (freeEvol τ H)) x z₁ z₂‖ ≤
        (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ‖freeEvol τ (coordDeriv i (coordDeriv j H)) x‖) *
          ‖z₁‖ * ‖z₂‖) := by
  let Hτ : 𝓢(V (n + 1), ℂ) := freeEvol τ H
  refine ⟨fun x z => ?_, fun x z₁ z₂ => ?_⟩
  · have hz : z = ∑ i : Fin (n + 1), z i • axis i := (axis_expansion z).symm
    conv_lhs => rw [hz, map_sum]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [map_smul, norm_smul]
    have hcd : fderiv ℝ Hτ x (axis i) = freeEvol τ (coordDeriv i H) x := by
      rw [← coordDeriv_freeEvol τ i H]; exact (coordDeriv_apply i Hτ x).symm
    rw [hcd, mul_comm]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le z i) (norm_nonneg _)
  · have hz₁ : z₁ = ∑ i : Fin (n + 1), z₁ i • axis i := (axis_expansion z₁).symm
    have hz₂ : z₂ = ∑ j : Fin (n + 1), z₂ j • axis j := (axis_expansion z₂).symm
    conv_lhs => rw [hz₁, map_sum, clm_sum_apply]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [map_smul, clm_smul_apply, norm_smul]
    conv_lhs => rw [hz₂, map_sum]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [map_smul, norm_smul]
    have hcd2 : fderiv ℝ (fderiv ℝ Hτ) x (axis i) (axis j) =
        freeEvol τ (coordDeriv i (coordDeriv j H)) x := by
      rw [← coordDeriv_freeEvol τ i (coordDeriv j H), ← coordDeriv_freeEvol τ j H]
      have hev : (fun y => fderiv ℝ Hτ y (axis j)) = fun y => coordDeriv j Hτ y :=
        funext fun y => (coordDeriv_apply j Hτ y).symm
      have hd : HasFDerivAt (fun y => fderiv ℝ Hτ y (axis j))
          ((ContinuousLinearMap.apply ℝ ℂ (axis j)).comp (fderiv ℝ (fderiv ℝ Hτ) x)) x :=
        (ContinuousLinearMap.apply ℝ ℂ (axis j)).hasFDerivAt.comp x
          (((Hτ.smooth ⊤).fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
      have h1 := congrArg (fun L => L (axis i)) (hd.fderiv)
      change fderiv ℝ (fun y => fderiv ℝ Hτ y (axis j)) x (axis i) = fderiv ℝ (fderiv ℝ Hτ) x (axis i) (axis j) at h1
      rw [← h1, hev]; exact (coordDeriv_apply i (coordDeriv j Hτ) x).symm
    rw [hcd2]
    exact (mul_le_mul (PiLp.norm_apply_le z₁ i)
      (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le z₂ j) (norm_nonneg _))
      (by positivity) (norm_nonneg _)).trans_eq (by ring)

/-- Sharp `C^2_v` bound on profile factor `G(v) = freeEvol (u w) H (Zpu φ p u v w)`. -/
private theorem waveProfile_C2v_bound {φ : V n → ℝ} {C_phi : ℝ} (hCphi_nn : 0 ≤ C_phi)
    {p : V (n + 1)} {u w : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hphi_cd : ContDiff ℝ 2 (phiScaled φ u))
    (hphi_b : ∀ r ≤ 2, ∀ v : V n, ‖iteratedFDeriv ℝ r (phiScaled φ u) v‖ ≤ C_phi * (1 + ‖v‖) ^ 2)
    (H : 𝓢(V (n + 1), ℂ)) :
    let C_Z : ℝ := 1 + C_phi
    let C_G : ℝ := 1 + (n + 1 : ℝ) * C_Z + (n + 1 : ℝ) ^ 2 * C_Z ^ 2 + C_phi
    ContDiff ℝ 2 (fun v : V n => freeEvol (u * w) H (Zpu φ p u v w)) ∧
    ∀ r ≤ 2, ∀ v : V n,
      ‖iteratedFDeriv ℝ r (fun x : V n => freeEvol (u * w) H (Zpu φ p u x w)) v‖ ≤
        C_G * (1 + ‖v‖) ^ (2 * r) *
          (‖freeEvol (u * w) H (Zpu φ p u v w)‖ +
            ∑ i : Fin (n + 1), ‖freeEvol (u * w) (coordDeriv i H) (Zpu φ p u v w)‖ +
            ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
              ‖freeEvol (u * w) (coordDeriv i (coordDeriv j H)) (Zpu φ p u v w)‖) := by
  intro C_Z C_G
  obtain ⟨hZ_cd, hDZ_le, hD2Z_le⟩ := Zpu_C2v_bounds hCphi_nn (p := p) (w := w) hu0 hu1 hphi_cd hphi_b
  obtain ⟨hfderiv_Hτ, hfderiv2_Hτ⟩ := freeEvol_fderiv_C2_bounds (u * w) H
  let Hτ : 𝓢(V (n + 1), ℂ) := freeEvol (u * w) H
  let Z : V n → V (n + 1) := fun v => Zpu φ p u v w
  have hCZ_nn : 0 ≤ C_Z := by dsimp only [C_Z]; linarith
  have hG_cd : ContDiff ℝ 2 (fun v => Hτ (Z v)) := ((Hτ.smooth ⊤).of_le (by simp)).comp hZ_cd
  let S : V n → ℝ := fun v =>
    ‖Hτ (Z v)‖ + ∑ i : Fin (n + 1), ‖freeEvol (u * w) (coordDeriv i H) (Z v)‖ +
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ‖freeEvol (u * w) (coordDeriv i (coordDeriv j H)) (Z v)‖
  have hS_nn : ∀ v, 0 ≤ S v := fun v =>
    add_nonneg (add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _))
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hsum1 : ∀ v, ∑ i : Fin (n + 1), ‖freeEvol (u * w) (coordDeriv i H) (Z v)‖ ≤ S v := fun v => by
    dsimp only [S]
    have hnn2 : 0 ≤ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ‖freeEvol (u * w) (coordDeriv i (coordDeriv j H)) (Z v)‖ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith [norm_nonneg (Hτ (Z v))]
  have hsum2 : ∀ v, ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      ‖freeEvol (u * w) (coordDeriv i (coordDeriv j H)) (Z v)‖ ≤ S v := fun v => by
    dsimp only [S]
    have hnn1 : 0 ≤ ∑ i : Fin (n + 1), ‖freeEvol (u * w) (coordDeriv i H) (Z v)‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith [norm_nonneg (Hτ (Z v))]
  refine ⟨hG_cd, fun r hr v => ?_⟩
  have h1n : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  interval_cases r
  · rw [norm_iteratedFDeriv_zero]
    simp only [mul_zero, pow_zero, mul_one]
    have h1 : ‖Hτ (Z v)‖ ≤ S v := by
      dsimp only [S]
      have hnn1 : 0 ≤ ∑ i : Fin (n + 1), ‖freeEvol (u * w) (coordDeriv i H) (Z v)‖ :=
        Finset.sum_nonneg fun _ _ => norm_nonneg _
      have hnn2 : 0 ≤ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ‖freeEvol (u * w) (coordDeriv i (coordDeriv j H)) (Z v)‖ :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
      linarith
    have hC1 : (1 : ℝ) ≤ C_G := by
      dsimp only [C_G]
      have : 0 ≤ (n + 1 : ℝ) * C_Z + (n + 1 : ℝ) ^ 2 * C_Z ^ 2 + C_phi := by positivity
      linarith
    exact h1.trans <| (one_mul (S v)).symm ▸ mul_le_mul_of_nonneg_right hC1 (hS_nn v)
  · rw [norm_iteratedFDeriv_one]
    have hd : HasFDerivAt (fun x => Hτ (Z x)) ((fderiv ℝ Hτ (Z v)).comp (fderiv ℝ Z v)) v :=
      ((Hτ.smooth ⊤).differentiable (by simp) (Z v)).hasFDerivAt.comp v (hZ_cd.differentiable (by norm_num) v).hasFDerivAt
    rw [hd.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
    change ‖fderiv ℝ Hτ (Z v) (fderiv ℝ Z v z)‖ ≤ _
    have hdz := ((fderiv ℝ Z v).le_opNorm z).trans (mul_le_mul_of_nonneg_right (hDZ_le v) (norm_nonneg z))
    have hCZ_le : C_Z ≤ C_G := by
      dsimp only [C_G]
      have hle : C_Z ≤ (n + 1 : ℝ) * C_Z := by
        calc C_Z = 1 * C_Z := (one_mul _).symm
          _ ≤ (n + 1 : ℝ) * C_Z := mul_le_mul_of_nonneg_right h1n hCZ_nn
      have hnn : 0 ≤ (n + 1 : ℝ) ^ 2 * C_Z ^ 2 + C_phi := by positivity
      linarith
    calc ‖fderiv ℝ Hτ (Z v) (fderiv ℝ Z v z)‖
        ≤ S v * (C_Z * (1 + ‖v‖) ^ 2 * ‖z‖) :=
          (hfderiv_Hτ (Z v) _).trans (mul_le_mul (hsum1 v) hdz (norm_nonneg _) (hS_nn v))
      _ = C_Z * ((1 + ‖v‖) ^ (2 * 1) * S v * ‖z‖) := by ring
      _ ≤ C_G * ((1 + ‖v‖) ^ (2 * 1) * S v * ‖z‖) :=
          mul_le_mul_of_nonneg_right hCZ_le (mul_nonneg (mul_nonneg (by positivity) (hS_nn v)) (norm_nonneg z))
      _ = C_G * (1 + ‖v‖) ^ (2 * 1) * S v * ‖z‖ := by ring
  · have hstep := norm_iteratedFDeriv_two_comp_le (Hτ.smooth ⊤) hZ_cd
      (hS_nn v) (hS_nn v) (by positivity) (by positivity)
      (fun z => (hfderiv_Hτ (Z v) z).trans (mul_le_mul_of_nonneg_right (hsum1 v) (norm_nonneg z)))
      (fun z₁ z₂ => (hfderiv2_Hτ (Z v) z₁ z₂).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hsum2 v) (norm_nonneg z₁)) (norm_nonneg z₂)))
      (hDZ_le v) (hD2Z_le v)
    have hpow24 : (1 + ‖v‖) ^ 2 ≤ (1 + ‖v‖) ^ 4 := pow_le_pow_right₀ (by linarith [norm_nonneg v]) (by norm_num)
    have hCZ2 : C_Z ^ 2 + C_phi ≤ C_G := by
      dsimp only [C_G]
      have h1sq : (1 : ℝ) ≤ (n + 1 : ℝ) ^ 2 := one_le_pow₀ h1n
      have hle : C_Z ^ 2 ≤ (n + 1 : ℝ) ^ 2 * C_Z ^ 2 := by
        calc C_Z ^ 2 = 1 * C_Z ^ 2 := (one_mul _).symm
          _ ≤ (n + 1 : ℝ) ^ 2 * C_Z ^ 2 := mul_le_mul_of_nonneg_right h1sq (sq_nonneg C_Z)
      have hnn : 0 ≤ (n + 1 : ℝ) * C_Z := by positivity
      linarith
    have h1 : S v * (C_phi * (1 + ‖v‖) ^ 2) ≤ S v * (C_phi * (1 + ‖v‖) ^ 4) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow24 hCphi_nn) (hS_nn v)
    have hnn : 0 ≤ (1 + ‖v‖) ^ 4 * S v := mul_nonneg (by positivity) (hS_nn v)
    calc ‖iteratedFDeriv ℝ 2 (fun x => Hτ (Z x)) v‖
        ≤ S v * (C_phi * (1 + ‖v‖) ^ 2) + S v * (C_Z * (1 + ‖v‖) ^ 2) ^ 2 := hstep
      _ ≤ S v * (C_phi * (1 + ‖v‖) ^ 4) + S v * (C_Z * (1 + ‖v‖) ^ 2) ^ 2 := add_le_add h1 le_rfl
      _ = (C_Z ^ 2 + C_phi) * ((1 + ‖v‖) ^ 4 * S v) := by ring
      _ ≤ C_G * ((1 + ‖v‖) ^ 4 * S v) := mul_le_mul_of_nonneg_right hCZ2 hnn
      _ = C_G * (1 + ‖v‖) ^ (2 * 2) * S v := by ring

/-- Uniform `C^2_v` bound on `v ↦ exp(i p_last φ_u(v)) * freeEvol (u w) H (Zpu φ p u v w)`! -/
private theorem exists_waveFactor_C2v_bound (B : ℕ → ℝ) (hB_nn : ∀ m, 0 ≤ B m) :
    ∃ C_wf : ℝ, 1 ≤ C_wf ∧
      ∀ {φ : V n → ℝ}, ContDiff ℝ ∞ φ → (∀ m x, ‖iteratedFDeriv ℝ m φ x‖ ≤ B m) →
      ∀ {p : V (n + 1)} {u w : ℝ}, ‖p‖ ≤ 2 → 0 ≤ u → u ≤ 1 →
      ∀ (H : 𝓢(V (n + 1), ℂ)),
        let W : V n → ℂ := fun v =>
          Complex.exp (Complex.I * ((p (Fin.last n) * phiScaled φ u v : ℝ) : ℂ)) *
            freeEvol (u * w) H (Zpu φ p u v w)
        ContDiff ℝ 2 W ∧
        ∀ r ≤ 2, ∀ v : V n,
          ‖iteratedFDeriv ℝ r W v‖ ≤
            C_wf * (1 + ‖v‖) ^ 4 *
              (‖freeEvol (u * w) H (Zpu φ p u v w)‖ +
                ∑ i : Fin (n + 1), ‖freeEvol (u * w) (coordDeriv i H) (Zpu φ p u v w)‖ +
                ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
                  ‖freeEvol (u * w) (coordDeriv i (coordDeriv j H)) (Zpu φ p u v w)‖) := by
  let C_phi : ℝ := (n : ℝ) ^ 2 * (2 * (3 : ℝ)) ^ 2 * (B 2 + B 3 + B 4)
  have hCphi_nn : 0 ≤ C_phi :=
    mul_nonneg (by positivity) (by linarith [hB_nn 2, hB_nn 3, hB_nn 4])
  let C_exp : ℝ := 1 + 2 * C_phi + 4 * C_phi ^ 2
  let C_Z : ℝ := 1 + C_phi
  let C_G : ℝ := 1 + (n + 1 : ℝ) * C_Z + (n + 1 : ℝ) ^ 2 * C_Z ^ 2 + C_phi
  let C_wf : ℝ := max 1 (4 * C_exp * C_G)
  refine ⟨C_wf, le_max_left _ _, fun {φ} hφ hB {p u w} hp_le hu0 hu1 H => ?_⟩
  have hphi_base := iteratedFDeriv_v_scaled_integral_bound hφ hB_nn hB (fun θ => (1 - θ) * θ ^ 0)
    ((continuous_const.sub continuous_id).mul (continuous_id.pow 0))
    (fun θ hθ => by
      simp only [pow_zero, mul_one]
      rw [abs_of_nonneg (sub_nonneg.mpr hθ.2)]; linarith [hθ.1])
    2 hu0 hu1
  have hphi_cd : ContDiff ℝ 2 (phiScaled φ u) := hphi_base.1
  have hphi_b : ∀ r ≤ 2, ∀ v : V n, ‖iteratedFDeriv ℝ r (phiScaled φ u) v‖ ≤ C_phi * (1 + ‖v‖) ^ 2 := fun r hr v => by
    have hraw := hphi_base.2 r hr v
    have hCeq : (n : ℝ) ^ 2 * (2 * ((2 : ℕ) + 1 : ℝ)) ^ 2 * (B 2 + B (2 + 1) + B (2 + 2)) = C_phi := by
      dsimp only [C_phi]; norm_num
    rw [hCeq] at hraw
    exact hraw
  have hplast : |p (Fin.last n)| ≤ 2 :=
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p (Fin.last n) : |p (Fin.last n)| ≤ ‖p‖).trans hp_le
  obtain ⟨hΦ_cd, hΦ_sharp⟩ := wavePhase_C2v_bound hCphi_nn hplast hphi_cd hphi_b
  obtain ⟨hG_cd, hG_sharp⟩ := waveProfile_C2v_bound hCphi_nn hu0 hu1 hphi_cd hphi_b H
  let S : V n → ℝ := fun v =>
    ‖freeEvol (u * w) H (Zpu φ p u v w)‖ +
      ∑ i : Fin (n + 1), ‖freeEvol (u * w) (coordDeriv i H) (Zpu φ p u v w)‖ +
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ‖freeEvol (u * w) (coordDeriv i (coordDeriv j H)) (Zpu φ p u v w)‖
  have hS_nn : ∀ v, 0 ≤ S v := fun v =>
    add_nonneg (add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _))
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
  refine ⟨hΦ_cd.mul hG_cd, fun r hr v => ?_⟩
  refine (norm_iteratedFDeriv_mul_le hΦ_cd hG_cd v (by exact_mod_cast hr)).trans ?_
  have hterm : ∀ i ∈ Finset.range (r + 1),
      (r.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (fun x => Complex.exp (Complex.I * ((p (Fin.last n) * phiScaled φ u x : ℝ) : ℂ))) v‖ *
          ‖iteratedFDeriv ℝ (r - i) (fun x => freeEvol (u * w) H (Zpu φ p u x w)) v‖ ≤
        (r.choose i : ℝ) * (C_exp * C_G) * (1 + ‖v‖) ^ 4 * S v := fun i hi => by
    have hi_le : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : (1 + ‖v‖) ^ (2 * i) * (1 + ‖v‖) ^ (2 * (r - i)) ≤ (1 + ‖v‖) ^ 4 := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by linarith [norm_nonneg v]) (by omega)
    calc _ ≤ (r.choose i : ℝ) * (C_exp * (1 + ‖v‖) ^ (2 * i)) * (C_G * (1 + ‖v‖) ^ (2 * (r - i)) * S v) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hΦ_sharp i (by omega) v) (Nat.cast_nonneg _))
            (hG_sharp (r - i) (by omega) v) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (by positivity))
      _ = (r.choose i : ℝ) * (C_exp * C_G) * ((1 + ‖v‖) ^ (2 * i) * (1 + ‖v‖) ^ (2 * (r - i))) * S v := by ring
      _ ≤ (r.choose i : ℝ) * (C_exp * C_G) * (1 + ‖v‖) ^ 4 * S v :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) (hS_nn v)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
  have hch : (∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ)) = (2 : ℝ) ^ r := by
    exact_mod_cast Nat.sum_range_choose r
  rw [hch]
  have h2r : (2 : ℝ) ^ r ≤ 4 := by
    have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hr; norm_num at this ⊢; exact this
  have hCwf : 4 * (C_exp * C_G) ≤ C_wf := by
    rw [← mul_assoc]; exact le_max_right (1 : ℝ) (4 * C_exp * C_G)
  calc (2 : ℝ) ^ r * (C_exp * C_G) * (1 + ‖v‖) ^ 4 * S v
      ≤ 4 * (C_exp * C_G) * (1 + ‖v‖) ^ 4 * S v :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h2r (by positivity)) (by positivity)) (hS_nn v)
    _ ≤ C_wf * (1 + ‖v‖) ^ 4 * S v :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCwf (by positivity)) (hS_nn v)

/-- Uniform `C^2_v` bound for all `SymCoeff` sharing a shape `g₀` with constants `≤ M_c`. -/
private theorem exists_evalCoeff_C2v_bound_sameShape (B : ℕ → ℝ) (hB_nn : ∀ m, 0 ≤ B m)
    (M_c : ℝ) (hMc : 0 ≤ M_c) (g₀ : SymCoeff n) :
    ∃ C_g : ℝ, 0 ≤ C_g ∧
      ∀ {g : SymCoeff n}, g.SameShape g₀ → g.AllConstLe M_c →
      ∀ {φ : V n → ℝ}, ContDiff ℝ ∞ φ → (∀ m x, ‖iteratedFDeriv ℝ m φ x‖ ≤ B m) →
      ∀ {u : ℝ}, 0 ≤ u → u ≤ 1 → ∀ (w : ℝ),
        ContDiff ℝ 2 (fun v : V n => evalCoeff φ g u v w) ∧
        ∀ r ≤ 2, ∀ v : V n,
          ‖iteratedFDeriv ℝ r (fun x : V n => evalCoeff φ g u x w) v‖ ≤ C_g * (1 + ‖v‖ + |w|) ^ g.deg := by
  induction g₀ with
  | const _ =>
    refine ⟨M_c, hMc, fun {g} hsh hc {φ} _ _ {u} _ _ w => ?_⟩
    cases g with
    | const c =>
      refine ⟨contDiff_const, fun r _ v => ?_⟩
      simp only [SymCoeff.deg, pow_zero, mul_one]
      cases r with
      | zero => simp only [evalCoeff, norm_iteratedFDeriv_zero]; exact hc
      | succ r' =>
        rw [show (fun _ : V n => evalCoeff φ (.const c) u _ w) = fun _ => c from rfl,
          iteratedFDeriv_const_of_ne (Nat.succ_ne_zero r')]; simp [hMc]
    | _ => contradiction
  | varU =>
    refine ⟨1, zero_le_one, fun {g} hsh _ {φ} _ _ {u} hu0 hu1 w => ?_⟩
    cases g <;> try contradiction
    refine ⟨contDiff_const, fun r _ v => ?_⟩
    simp only [SymCoeff.deg, pow_zero, mul_one]
    cases r with
    | zero => simp only [evalCoeff, norm_iteratedFDeriv_zero, Complex.norm_real, Real.norm_of_nonneg hu0]; exact hu1
    | succ r' =>
      rw [show (fun _ : V n => evalCoeff φ .varU u _ w) = fun _ => (u : ℂ) from rfl,
        iteratedFDeriv_const_of_ne (Nat.succ_ne_zero r')]; simp
  | varW =>
    refine ⟨1, zero_le_one, fun {g} hsh _ {φ} _ _ {u} _ _ w => ?_⟩
    cases g <;> try contradiction
    refine ⟨contDiff_const, fun r _ v => ?_⟩
    simp only [SymCoeff.deg, pow_one, one_mul]
    cases r with
    | zero => simp only [evalCoeff, norm_iteratedFDeriv_zero, Complex.norm_real, Real.norm_eq_abs]; linarith [norm_nonneg v]
    | succ r' =>
      rw [show (fun _ : V n => evalCoeff φ .varW u _ w) = fun _ => (w : ℂ) from rfl,
        iteratedFDeriv_const_of_ne (Nat.succ_ne_zero r')]; simp; positivity
  | phiD k =>
    obtain ⟨Ck, hCk, hbk⟩ := exists_evalCoeff_C2v_bound B hB_nn M_c hMc (.phiD k)
    refine ⟨Ck, hCk, fun {g} hsh hc {φ} hφ hB {u} hu0 hu1 w => ?_⟩
    cases g with
    | phiD k' =>
      have : k' = k := hsh; subst this
      exact hbk hφ hB hc hu0 hu1 w
    | _ => contradiction
  | gradPhiD k j =>
    obtain ⟨Ck, hCk, hbk⟩ := exists_evalCoeff_C2v_bound B hB_nn M_c hMc (.gradPhiD k j)
    refine ⟨Ck, hCk, fun {g} hsh hc {φ} hφ hB {u} hu0 hu1 w => ?_⟩
    cases g with
    | gradPhiD k' j' =>
      obtain ⟨rfl, rfl⟩ := hsh
      exact hbk hφ hB hc hu0 hu1 w
    | _ => contradiction
  | add a₀ b₀ iha ihb =>
    obtain ⟨Ca, hCa, hba⟩ := iha
    obtain ⟨Cb, hCb, hbb⟩ := ihb
    refine ⟨Ca + Cb, add_nonneg hCa hCb, fun {g} hsh hc {φ} hφ hB {u} hu0 hu1 w => ?_⟩
    cases g with
    | add a b =>
      obtain ⟨hda, ha⟩ := hba hsh.1 hc.1 hφ hB hu0 hu1 w
      obtain ⟨hdb, hb⟩ := hbb hsh.2 hc.2 hφ hB hu0 hu1 w
      refine ⟨hda.add hdb, fun r hr v => ?_⟩
      have hsum := congrFun (iteratedFDeriv_add (hda.of_le (by exact_mod_cast hr))
        (hdb.of_le (by exact_mod_cast hr))) v
      change ‖iteratedFDeriv ℝ r ((fun x => evalCoeff φ a u x w) + fun x => evalCoeff φ b u x w) v‖ ≤ _
      rw [hsum]
      have hge1 : (1 : ℝ) ≤ 1 + ‖v‖ + |w| := by linarith [norm_nonneg v, abs_nonneg w]
      calc _ ≤ ‖iteratedFDeriv ℝ r (fun x => evalCoeff φ a u x w) v‖ +
            ‖iteratedFDeriv ℝ r (fun x => evalCoeff φ b u x w) v‖ := norm_add_le _ _
        _ ≤ Ca * (1 + ‖v‖ + |w|) ^ a.deg + Cb * (1 + ‖v‖ + |w|) ^ b.deg := add_le_add (ha r hr v) (hb r hr v)
        _ ≤ Ca * (1 + ‖v‖ + |w|) ^ max a.deg b.deg + Cb * (1 + ‖v‖ + |w|) ^ max a.deg b.deg :=
            add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hge1 (le_max_left _ _)) hCa)
              (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hge1 (le_max_right _ _)) hCb)
        _ = (Ca + Cb) * (1 + ‖v‖ + |w|) ^ (SymCoeff.add a b).deg := by simp [SymCoeff.deg]; ring
    | _ => contradiction
  | mul a₀ b₀ iha ihb =>
    obtain ⟨Ca, hCa, hba⟩ := iha
    obtain ⟨Cb, hCb, hbb⟩ := ihb
    refine ⟨4 * Ca * Cb, mul_nonneg (mul_nonneg (by norm_num) hCa) hCb, fun {g} hsh hc {φ} hφ hB {u} hu0 hu1 w => ?_⟩
    cases g with
    | mul a b =>
      obtain ⟨hda, ha⟩ := hba hsh.1 hc.1 hφ hB hu0 hu1 w
      obtain ⟨hdb, hb⟩ := hbb hsh.2 hc.2 hφ hB hu0 hu1 w
      refine ⟨hda.mul hdb, fun r hr v => ?_⟩
      change ‖iteratedFDeriv ℝ r (fun x => evalCoeff φ a u x w * evalCoeff φ b u x w) v‖ ≤ _
      refine (norm_iteratedFDeriv_mul_le hda hdb v (by exact_mod_cast hr)).trans ?_
      have hterm : ∀ i ∈ Finset.range (r + 1),
          (r.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun x => evalCoeff φ a u x w) v‖ *
            ‖iteratedFDeriv ℝ (r - i) (fun x => evalCoeff φ b u x w) v‖ ≤
          (r.choose i : ℝ) * (Ca * Cb) * (1 + ‖v‖ + |w|) ^ (a.deg + b.deg) := fun i hi => by
        have hi_le : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        calc _ ≤ (r.choose i : ℝ) * (Ca * (1 + ‖v‖ + |w|) ^ a.deg) * (Cb * (1 + ‖v‖ + |w|) ^ b.deg) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (ha i (by omega) v) (Nat.cast_nonneg _))
                (hb (r - i) (by omega) v) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (by positivity))
          _ = (r.choose i : ℝ) * (Ca * Cb) * (1 + ‖v‖ + |w|) ^ (a.deg + b.deg) := by rw [pow_add]; ring
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      have hch : (∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ)) = (2 : ℝ) ^ r := by
        exact_mod_cast Nat.sum_range_choose r
      rw [hch]
      have h2r : (2 : ℝ) ^ r ≤ 4 := by
        have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hr; norm_num at this ⊢; exact this
      have hnn : 0 ≤ Ca * Cb * (1 + ‖v‖ + |w|) ^ (a.deg + b.deg) :=
        mul_nonneg (mul_nonneg hCa hCb) (by positivity)
      calc _ ≤ 4 * (Ca * Cb * (1 + ‖v‖ + |w|) ^ (a.deg + b.deg)) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_right h2r hnn
        _ = 4 * Ca * Cb * (1 + ‖v‖ + |w|) ^ (SymCoeff.mul a b).deg := by simp [SymCoeff.deg]; ring
    | _ => contradiction

/-- Uniform `C^2_v` bound on `evalExpr φ p E F u · w` for ANY `E : SymExpr n` (absorbing `(1 + ‖v‖ + |w|)^N`
into `weighted_sup_le_schwartzL2` via `norm_Zpu_ge`)! -/
private theorem exists_evalExpr_C2v_bound (B : ℕ → ℝ) (hB_nn : ∀ m, 0 ≤ B m)
    (M_c : ℝ) (hMc : 0 ≤ M_c) (E_shape : SymExpr n) :
    ∃ (C_E : ℝ) (P_E M_E : ℕ), 0 ≤ C_E ∧
      ∀ {E : SymExpr n}, SymExpr.SameShape E E_shape → (∀ t ∈ E, t.1.AllConstLe M_c) →
      ∀ {φ : V n → ℝ}, ContDiff ℝ ∞ φ → (∀ m x, ‖iteratedFDeriv ℝ m φ x‖ ≤ B m) →
      ∀ {p : V (n + 1)} {α u w b_star : ℝ},
        ‖p‖ ≤ 2 → 0 < α → α ≤ 1 → α / 2 ≤ |p (Fin.last n)| →
        0 ≤ u → u ≤ 1 → u * |w| ≤ b_star → b_star ≤ 1 → 100 * B 2 * b_star ≤ α / 4 →
      ∀ (F : 𝓢(V (n + 1), ℂ)),
        ContDiff ℝ 2 (fun v : V n => evalExpr φ p E F u v w) ∧
        ∀ r ≤ 2, ∀ v : V n,
          ‖iteratedFDeriv ℝ r (fun x : V n => evalExpr φ p E F u x w) v‖ ≤
            C_E * (1 / α) ^ P_E * schwartzL2 M_E F := by
  obtain ⟨C_wf, hCwf, hwf⟩ := exists_waveFactor_C2v_bound (n := n) B hB_nn
  -- Induct on E_shape
  induction E_shape with
  | nil =>
    refine ⟨0, 0, 0, le_rfl, fun {E} hsh _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F => ?_⟩
    cases hsh
    refine ⟨by simpa [evalExpr] using (contDiff_const : ContDiff ℝ 2 fun _ : V n => (0 : ℂ)), fun r _ v => ?_⟩
    simp only [evalExpr, List.map_nil, List.sum_nil, mul_zero, zero_mul]
    cases r with
    | zero => simp
    | succ r' => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero r')]; simp
  | cons t₀ ts₀ ih =>
    obtain ⟨C_ts, P_ts, M_ts, hCts, hts⟩ := ih
    obtain ⟨C_g, hCg, hgb⟩ := exists_evalCoeff_C2v_bound_sameShape B hB_nn M_c hMc t₀.1
    -- Total polynomial power N_head = t₀.1.deg + 4; absorbed by weighted_sup_le_schwartzL2 N_head!
    let N_h : ℕ := t₀.1.deg + 4
    let M_h : ℕ := N_h + (n + 1) + 2 + t₀.2.deg
    let C_sup : ℝ := (1 + (n + 1 : ℝ)) ^ N_h * Real.pi ^ ((n + 1 : ℝ) / 2) *
      (1 + 4 * Real.pi) ^ (N_h + (n + 1))
    let C_head : ℝ := 4 * C_g * C_wf * (20 : ℝ) ^ N_h * C_sup *
      (1 + (n + 1 : ℝ) + (n + 1 : ℝ) ^ 2) * ((n + 1 : ℝ)) ^ t₀.2.deg
    refine ⟨C_head + C_ts, max N_h P_ts, max M_h M_ts, add_nonneg (by positivity) hCts,
      fun {E} hsh hE φ hφ hB p α u w b_star hp_le hα_pos hα_le hp_last hu0 hu1 huw hb1 hbs F => ?_⟩
    cases hsh with
    | cons hhd htl =>
      rename_i t ts
      have hts_res := hts htl (fun s hs => hE s (List.mem_cons_of_mem _ hs))
        hφ hB hp_le hα_pos hα_le hp_last hu0 hu1 huw hb1 hbs F
      obtain ⟨hg_cd, hg_b⟩ := hgb hhd.1 (hE t List.mem_cons_self) hφ hB hu0 hu1 w
      obtain ⟨hwf_cd, hwf_b⟩ := hwf hφ hB hp_le hu0 hu1 (evalDiffOp t.2 F)
      have hhead_fun : (fun x : V n => evalExpr φ p (t :: ts) F u x w) =
          (fun x => evalCoeff φ t.1 u x w *
            (Complex.exp (Complex.I * ((p (Fin.last n) * phiScaled φ u x : ℝ) : ℂ)) *
              freeEvol (u * w) (evalDiffOp t.2 F) (Zpu φ p u x w))) +
          (fun x => evalExpr φ p ts F u x w) := by
        ext x; simp [evalExpr, mul_add]; ring
      refine ⟨hhead_fun ▸ (hg_cd.mul hwf_cd).add hts_res.1, fun r hr v => ?_⟩
      rw [hhead_fun]
      have hsum_d := congrFun (iteratedFDeriv_add
        ((hg_cd.mul hwf_cd).of_le (by exact_mod_cast hr))
        (hts_res.1.of_le (by exact_mod_cast hr))) v
      rw [hsum_d]
      refine (norm_add_le _ _).trans ?_
      have hinv_ge1 : (1 : ℝ) ≤ 1 / α := (one_le_div hα_pos).mpr hα_le
      -- Bound head term via norm_iteratedFDeriv_mul_le + norm_Zpu_ge + weighted_sup_le_schwartzL2
      have hhead_le : ‖iteratedFDeriv ℝ r (fun x : V n => evalCoeff φ t.1 u x w *
          (Complex.exp (Complex.I * ((p (Fin.last n) * phiScaled φ u x : ℝ) : ℂ)) *
            freeEvol (u * w) (evalDiffOp t.2 F) (Zpu φ p u x w))) v‖ ≤
          C_head * (1 / α) ^ N_h * schwartzL2 M_h F := by
        have hZ_ge := norm_Zpu_ge hB_nn hB hp_le hα_pos hα_le hp_last hu0 v w huw hbs
        have h1vw : 1 + ‖v‖ + |w| ≤ (20 / α) * (1 + ‖Zpu φ p u v w‖) := by
          have h20 : (1 : ℝ) ≤ 20 / α := by
            rw [show (20 / α : ℝ) = 20 * (1 / α) by ring]; linarith
          have h2 : ‖v‖ + |w| ≤ (20 / α) * ‖Zpu φ p u v w‖ := by
            have := mul_le_mul_of_nonneg_left hZ_ge (by positivity : (0 : ℝ) ≤ 20 / α)
            have hcancel : (20 / α) * (α / 20) = 1 := by field_simp [hα_pos.ne']
            rw [← mul_assoc, hcancel, one_mul] at this
            exact this
          linarith
        -- Bound each weighted wave factor (1 + ‖Z‖)^N_h * ‖freeEvol (u*w) G Z‖
        have hsup_G : ∀ G : 𝓢(V (n + 1), ℂ),
            (1 + ‖Zpu φ p u v w‖) ^ N_h * ‖freeEvol (u * w) G (Zpu φ p u v w)‖ ≤
              C_sup * schwartzL2 (N_h + (n + 1)) G := fun G => by
          have h1 := weighted_sup_le_schwartzL2 N_h (freeEvol (u * w) G) (Zpu φ p u v w)
          have h2 := schwartzL2_freeEvol (N_h + (n + 1)) (u * w) G
          have huw_abs : |u * w| ≤ 1 := by rw [abs_mul, abs_of_nonneg hu0]; exact huw.trans hb1
          have hpow : (1 + 2 * |u * w|) ^ (N_h + (n + 1)) ≤ (1 + 4 * Real.pi) ^ (N_h + (n + 1)) :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.pi_gt_three]) _
          refine h1.trans ?_
          have h3 : schwartzL2 (N_h + (n + 1)) (freeEvol (u * w) G) ≤
              (1 + 4 * Real.pi) ^ (N_h + (n + 1)) * schwartzL2 (N_h + (n + 1)) G :=
            h2.trans (mul_le_mul_of_nonneg_right hpow (schwartzL2_nonneg _ _))
          push_cast
          calc _ ≤ (1 + (n + 1 : ℝ)) ^ N_h * Real.pi ^ ((n + 1 : ℝ) / 2) *
                ((1 + 4 * Real.pi) ^ (N_h + (n + 1)) * schwartzL2 (N_h + (n + 1)) G) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
            _ = C_sup * schwartzL2 (N_h + (n + 1)) G := by dsimp only [C_sup]; ring
        -- Bound (1 + ‖Z‖)^N_h * S(v) ≤ C_sup * (1 + (n+1) + (n+1)^2) * (n+1)^t.2.deg * schwartzL2 M_h F
        let H0 := evalDiffOp t.2 F
        have hS_bound : (1 + ‖Zpu φ p u v w‖) ^ N_h *
            (‖freeEvol (u * w) H0 (Zpu φ p u v w)‖ +
              ∑ i : Fin (n + 1), ‖freeEvol (u * w) (coordDeriv i H0) (Zpu φ p u v w)‖ +
              ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ‖freeEvol (u * w) (coordDeriv i (coordDeriv j H0)) (Zpu φ p u v w)‖) ≤
            C_sup * (1 + (n + 1 : ℝ) + (n + 1 : ℝ) ^ 2) * ((n + 1 : ℝ)) ^ t₀.2.deg * schwartzL2 M_h F := by
          have ht0_deg : t.2 = t₀.2 := hhd.2
          have hH0_le : schwartzL2 (N_h + (n + 1) + 2) H0 ≤ ((n + 1 : ℝ)) ^ t₀.2.deg * schwartzL2 M_h F := by
            dsimp only [H0, M_h]; rw [ht0_deg]
            exact schwartzL2_evalDiffOp t₀.2 (N_h + (n + 1) + 2) F
          have h0 : (1 + ‖Zpu φ p u v w‖) ^ N_h * ‖freeEvol (u * w) H0 (Zpu φ p u v w)‖ ≤
              C_sup * schwartzL2 (N_h + (n + 1) + 2) H0 :=
            (hsup_G H0).trans (mul_le_mul_of_nonneg_left (schwartzL2_mono (by omega) H0) (by positivity))
          have h1 : (1 + ‖Zpu φ p u v w‖) ^ N_h * ∑ i : Fin (n + 1), ‖freeEvol (u * w) (coordDeriv i H0) (Zpu φ p u v w)‖ ≤
              (n + 1 : ℝ) * (C_sup * schwartzL2 (N_h + (n + 1) + 2) H0) := by
            rw [Finset.mul_sum]
            calc _ ≤ ∑ _i : Fin (n + 1), (C_sup * schwartzL2 (N_h + (n + 1) + 2) H0) :=
                  Finset.sum_le_sum fun i _ => (hsup_G (coordDeriv i H0)).trans
                    (mul_le_mul_of_nonneg_left ((schwartzL2_coordDeriv_le _ i H0).trans (schwartzL2_mono (by omega) H0))
                      (by positivity))
              _ = (n + 1 : ℝ) * (C_sup * schwartzL2 (N_h + (n + 1) + 2) H0) := by
                  simp [Finset.sum_const, Finset.card_univ]
          have h2 : (1 + ‖Zpu φ p u v w‖) ^ N_h * ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
                ‖freeEvol (u * w) (coordDeriv i (coordDeriv j H0)) (Zpu φ p u v w)‖ ≤
              (n + 1 : ℝ) ^ 2 * (C_sup * schwartzL2 (N_h + (n + 1) + 2) H0) := by
            rw [Finset.mul_sum]
            calc _ ≤ ∑ _i : Fin (n + 1), ∑ _j : Fin (n + 1), (C_sup * schwartzL2 (N_h + (n + 1) + 2) H0) :=
                  Finset.sum_le_sum fun i _ => by
                    rw [Finset.mul_sum]
                    exact Finset.sum_le_sum fun j _ => (hsup_G (coordDeriv i (coordDeriv j H0))).trans
                      (mul_le_mul_of_nonneg_left ((schwartzL2_coordDeriv_le _ i _).trans
                        (schwartzL2_coordDeriv_le _ j H0)) (by positivity))
              _ = (n + 1 : ℝ) ^ 2 * (C_sup * schwartzL2 (N_h + (n + 1) + 2) H0) := by
                  simp [Finset.sum_const, Finset.card_univ]; ring
          rw [mul_add, mul_add]
          calc _ ≤ (1 + (n + 1 : ℝ) + (n + 1 : ℝ) ^ 2) * (C_sup * schwartzL2 (N_h + (n + 1) + 2) H0) := by linarith
            _ ≤ (1 + (n + 1 : ℝ) + (n + 1 : ℝ) ^ 2) * (C_sup * (((n + 1 : ℝ)) ^ t₀.2.deg * schwartzL2 M_h F)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH0_le (by positivity)) (by positivity)
            _ = C_sup * (1 + (n + 1 : ℝ) + (n + 1 : ℝ) ^ 2) * ((n + 1 : ℝ)) ^ t₀.2.deg * schwartzL2 M_h F := by ring
        refine (norm_iteratedFDeriv_mul_le hg_cd hwf_cd v (by exact_mod_cast hr)).trans ?_
        have hterm : ∀ i ∈ Finset.range (r + 1),
            (r.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun x => evalCoeff φ t.1 u x w) v‖ *
              ‖iteratedFDeriv ℝ (r - i) (fun x => Complex.exp (Complex.I * ((p (Fin.last n) * phiScaled φ u x : ℝ) : ℂ)) *
                freeEvol (u * w) H0 (Zpu φ p u x w)) v‖ ≤
            (r.choose i : ℝ) * (C_g * C_wf * (20 : ℝ) ^ N_h * C_sup * (1 + (n + 1 : ℝ) + (n + 1 : ℝ) ^ 2) *
              ((n + 1 : ℝ)) ^ t₀.2.deg * (1 / α) ^ N_h * schwartzL2 M_h F) := fun i hi => by
          have hi_le : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have h1 := hg_b i (by omega) v
          have h2 := hwf_b (r - i) (by omega) v
          have hdeg_eq : t.1.deg = t₀.1.deg := hhd.1.deg_eq
          have hv_le : (1 + ‖v‖ + |w|) ^ t.1.deg * (1 + ‖v‖) ^ 4 ≤ (20 / α) ^ N_h * (1 + ‖Zpu φ p u v w‖) ^ N_h := by
            have h4 : (1 + ‖v‖) ^ 4 ≤ (1 + ‖v‖ + |w|) ^ 4 :=
              pow_le_pow_left₀ (by positivity) (by linarith [abs_nonneg w]) 4
            calc (1 + ‖v‖ + |w|) ^ t.1.deg * (1 + ‖v‖) ^ 4
                ≤ (1 + ‖v‖ + |w|) ^ t.1.deg * (1 + ‖v‖ + |w|) ^ 4 :=
                  mul_le_mul_of_nonneg_left h4 (by positivity)
              _ = (1 + ‖v‖ + |w|) ^ N_h := by rw [← pow_add, hdeg_eq]
              _ ≤ ((20 / α) * (1 + ‖Zpu φ p u v w‖)) ^ N_h := pow_le_pow_left₀ (by positivity) h1vw N_h
              _ = (20 / α) ^ N_h * (1 + ‖Zpu φ p u v w‖) ^ N_h := mul_pow _ _ _
          have h20 : (20 / α) ^ N_h = (20 : ℝ) ^ N_h * (1 / α) ^ N_h := by
            rw [show (20 / α : ℝ) = 20 * (1 / α) by ring, mul_pow]
          calc _ ≤ (r.choose i : ℝ) * (C_g * (1 + ‖v‖ + |w|) ^ t.1.deg) *
                (C_wf * (1 + ‖v‖) ^ 4 * (‖freeEvol (u * w) H0 (Zpu φ p u v w)‖ +
                  ∑ k : Fin (n + 1), ‖freeEvol (u * w) (coordDeriv k H0) (Zpu φ p u v w)‖ +
                  ∑ k : Fin (n + 1), ∑ j : Fin (n + 1), ‖freeEvol (u * w) (coordDeriv k (coordDeriv j H0)) (Zpu φ p u v w)‖)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2
                  (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (by positivity))
            _ = (r.choose i : ℝ) * C_g * C_wf * ((1 + ‖v‖ + |w|) ^ t.1.deg * (1 + ‖v‖) ^ 4) *
                (‖freeEvol (u * w) H0 (Zpu φ p u v w)‖ +
                  ∑ k : Fin (n + 1), ‖freeEvol (u * w) (coordDeriv k H0) (Zpu φ p u v w)‖ +
                  ∑ k : Fin (n + 1), ∑ j : Fin (n + 1), ‖freeEvol (u * w) (coordDeriv k (coordDeriv j H0)) (Zpu φ p u v w)‖) := by ring
            _ ≤ (r.choose i : ℝ) * C_g * C_wf * ((20 / α) ^ N_h * (1 + ‖Zpu φ p u v w‖) ^ N_h) *
                (‖freeEvol (u * w) H0 (Zpu φ p u v w)‖ +
                  ∑ k : Fin (n + 1), ‖freeEvol (u * w) (coordDeriv k H0) (Zpu φ p u v w)‖ +
                  ∑ k : Fin (n + 1), ∑ j : Fin (n + 1), ‖freeEvol (u * w) (coordDeriv k (coordDeriv j H0)) (Zpu φ p u v w)‖) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv_le (by positivity)) (by positivity)
            _ = (r.choose i : ℝ) * C_g * C_wf * (20 / α) ^ N_h *
                ((1 + ‖Zpu φ p u v w‖) ^ N_h * (‖freeEvol (u * w) H0 (Zpu φ p u v w)‖ +
                  ∑ k : Fin (n + 1), ‖freeEvol (u * w) (coordDeriv k H0) (Zpu φ p u v w)‖ +
                  ∑ k : Fin (n + 1), ∑ j : Fin (n + 1), ‖freeEvol (u * w) (coordDeriv k (coordDeriv j H0)) (Zpu φ p u v w)‖)) := by ring
            _ ≤ (r.choose i : ℝ) * C_g * C_wf * (20 / α) ^ N_h *
                (C_sup * (1 + (n + 1 : ℝ) + (n + 1 : ℝ) ^ 2) * ((n + 1 : ℝ)) ^ t₀.2.deg * schwartzL2 M_h F) :=
                mul_le_mul_of_nonneg_left hS_bound (by positivity)
            _ = _ := by rw [h20]; ring
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [← Finset.sum_mul]
        have hch : (∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ)) = (2 : ℝ) ^ r := by
          exact_mod_cast Nat.sum_range_choose r
        rw [hch]
        have h2r : (2 : ℝ) ^ r ≤ 4 := by
          have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hr; norm_num at this ⊢; exact this
        have hnn : 0 ≤ C_g * C_wf * (20 : ℝ) ^ N_h * C_sup * (1 + (n + 1 : ℝ) + (n + 1 : ℝ) ^ 2) *
            ((n + 1 : ℝ)) ^ t₀.2.deg * (1 / α) ^ N_h * schwartzL2 M_h F :=
          mul_nonneg (by positivity) (schwartzL2_nonneg _ _)
        calc _ ≤ 4 * (C_g * C_wf * (20 : ℝ) ^ N_h * C_sup * (1 + (n + 1 : ℝ) + (n + 1 : ℝ) ^ 2) *
                ((n + 1 : ℝ)) ^ t₀.2.deg * (1 / α) ^ N_h * schwartzL2 M_h F) :=
              mul_le_mul_of_nonneg_right h2r hnn
          _ = C_head * (1 / α) ^ N_h * schwartzL2 M_h F := by dsimp only [C_head]; ring
      -- Combine head and tail
      have h1 : C_head * (1 / α) ^ N_h * schwartzL2 M_h F ≤
          C_head * (1 / α) ^ max N_h P_ts * schwartzL2 (max M_h M_ts) F :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hinv_ge1 (le_max_left _ _)) (by positivity))
          (schwartzL2_mono (le_max_left _ _) F) (schwartzL2_nonneg _ _) (by positivity)
      have h2 : C_ts * (1 / α) ^ P_ts * schwartzL2 M_ts F ≤
          C_ts * (1 / α) ^ max N_h P_ts * schwartzL2 (max M_h M_ts) F :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hinv_ge1 (le_max_right _ _)) hCts)
          (schwartzL2_mono (le_max_right _ _) F) (schwartzL2_nonneg _ _) (by positivity)
      have htail_le := hts_res.2 r hr v
      linarith

/-- Total local boundary mismatch at scaled coordinates `(v, t)` for incoming profiles `F_minus`
and recursively matched outgoing profiles `F_plus = reflectProfiles φ p_minus w K F_minus`. -/
def localMismatch (φ : V n → ℝ) (p_minus : V (n + 1)) (w : Wall) (K : ℕ)
    (F_minus : Fin (K + 1) → 𝓢(V (n + 1), ℂ)) (δ : ℝ) (v : V n) (t : ℝ) : ℂ :=
  let p_plus := reflectLast n p_minus
  let F_plus := reflectProfiles φ p_minus w K F_minus
  ∑ j : Fin (K + 1), (δ : ℂ) ^ j.1 *
    (evalExpr φ p_minus (initExpr w p_minus) (F_minus j) δ v t +
      evalExpr φ p_plus (initExpr w p_plus) (F_plus j) δ v t)

/-- Exact integral remainder identity for `localMismatch` and its `t`-derivative! -/
theorem localMismatch_eq_integral_remainder {φ : V n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {p_minus : V (n + 1)} (hp : p_minus (Fin.last n) ≠ 0) (w : Wall) (K : ℕ)
    (F_minus : Fin (K + 1) → 𝓢(V (n + 1), ℂ)) (δ : ℝ) (v : V n) (t : ℝ) :
    let p_plus := reflectLast n p_minus
    let F_plus := reflectProfiles φ p_minus w K F_minus
    localMismatch φ p_minus w K F_minus δ v t =
      (δ : ℂ) ^ (K + 1) * ∑ j : Fin (K + 1),
        ((1 / (Nat.factorial (K - j.1) : ℝ) : ℝ) : ℂ) *
          ∫ s in (0 : ℝ)..1, (((1 - s) ^ (K - j.1) : ℝ) : ℂ) *
            (evalExpr φ p_minus ((diffU_expr (p_minus (Fin.last n)))^[K - j.1 + 1] (initExpr w p_minus))
                (F_minus j) (s * δ) v t +
              evalExpr φ p_plus ((diffU_expr (p_plus (Fin.last n)))^[K - j.1 + 1] (initExpr w p_plus))
                (F_plus j) (s * δ) v t) := by
  intro p_plus F_plus
  -- For each j, expand g_j(u) = evalExpr p_minus (F_minus j) u + evalExpr p_plus (F_plus j) u to order K - j.1
  have hterm_tay : ∀ j : Fin (K + 1),
      (δ : ℂ) ^ j.1 * (evalExpr φ p_minus (initExpr w p_minus) (F_minus j) δ v t +
        evalExpr φ p_plus (initExpr w p_plus) (F_plus j) δ v t) =
      (∑ k ∈ Finset.range (K - j.1 + 1),
        (δ : ℂ) ^ (j.1 + k) * (((1 / (Nat.factorial k : ℝ) : ℝ) : ℂ) *
          (iteratedDeriv k (fun u => evalExpr φ p_minus (initExpr w p_minus) (F_minus j) u v t) 0 +
            iteratedDeriv k (fun u => evalExpr φ p_plus (initExpr w p_plus) (F_plus j) u v t) 0))) +
      (δ : ℂ) ^ (K + 1) * (((1 / (Nat.factorial (K - j.1) : ℝ) : ℝ) : ℂ) *
        ∫ s in (0 : ℝ)..1, (((1 - s) ^ (K - j.1) : ℝ) : ℂ) *
          (evalExpr φ p_minus ((diffU_expr (p_minus (Fin.last n)))^[K - j.1 + 1] (initExpr w p_minus))
              (F_minus j) (s * δ) v t +
            evalExpr φ p_plus ((diffU_expr (p_plus (Fin.last n)))^[K - j.1 + 1] (initExpr w p_plus))
              (F_plus j) (s * δ) v t)) := fun j => by
    let gm : ℝ → ℂ := fun u => evalExpr φ p_minus (initExpr w p_minus) (F_minus j) u v t
    let gp : ℝ → ℂ := fun u => evalExpr φ p_plus (initExpr w p_plus) (F_plus j) u v t
    have hgm_d : ∀ k : ℕ, ∀ r : ℝ, HasDerivAt (iteratedDeriv k gm) (iteratedDeriv (k + 1) gm r) r := fun k r => by
      have h1 : iteratedDeriv k gm = fun u => evalExpr φ p_minus ((diffU_expr (p_minus (Fin.last n)))^[k] (initExpr w p_minus)) (F_minus j) u v t :=
        funext fun u => iteratedDeriv_evalExpr hφ p_minus _ (F_minus j) k u v t
      have h2 : iteratedDeriv (k + 1) gm r = evalExpr φ p_minus (diffU_expr (p_minus (Fin.last n)) ((diffU_expr (p_minus (Fin.last n)))^[k] (initExpr w p_minus))) (F_minus j) r v t := by
        rw [iteratedDeriv_evalExpr hφ, Function.iterate_succ_apply']
      rw [h1, h2]; exact hasDerivAt_evalExpr hφ p_minus _ (F_minus j) r v t
    have hgp_d : ∀ k : ℕ, ∀ r : ℝ, HasDerivAt (iteratedDeriv k gp) (iteratedDeriv (k + 1) gp r) r := fun k r => by
      have h1 : iteratedDeriv k gp = fun u => evalExpr φ p_plus ((diffU_expr (p_plus (Fin.last n)))^[k] (initExpr w p_plus)) (F_plus j) u v t :=
        funext fun u => iteratedDeriv_evalExpr hφ p_plus _ (F_plus j) k u v t
      have h2 : iteratedDeriv (k + 1) gp r = evalExpr φ p_plus (diffU_expr (p_plus (Fin.last n)) ((diffU_expr (p_plus (Fin.last n)))^[k] (initExpr w p_plus))) (F_plus j) r v t := by
        rw [iteratedDeriv_evalExpr hφ, Function.iterate_succ_apply']
      rw [h1, h2]; exact hasDerivAt_evalExpr hφ p_plus _ (F_plus j) r v t
    have htm := taylor_integral_remainder (f := gm) (K - j.1)
      (fun k _ r => hgm_d k r) (fun k _ => continuous_iff_continuousAt.mpr fun r => (hgm_d k r).continuousAt) δ
    have htp := taylor_integral_remainder (f := gp) (K - j.1)
      (fun k _ r => hgp_d k r) (fun k _ => continuous_iff_continuousAt.mpr fun r => (hgp_d k r).continuousAt) δ
    have hcomb : gm δ + gp δ =
        (∑ k ∈ Finset.range (K - j.1 + 1), ((δ ^ k / (Nat.factorial k : ℝ) : ℝ) : ℂ) *
          (iteratedDeriv k gm 0 + iteratedDeriv k gp 0)) +
        ((δ ^ (K - j.1 + 1) / (Nat.factorial (K - j.1) : ℝ) : ℝ) : ℂ) *
          ∫ s in (0 : ℝ)..1, (((1 - s) ^ (K - j.1) : ℝ) : ℂ) *
            (iteratedDeriv (K - j.1 + 1) gm (s * δ) + iteratedDeriv (K - j.1 + 1) gp (s * δ)) := by
      have hadd_int : (∫ s in (0 : ℝ)..1, (((1 - s) ^ (K - j.1) : ℝ) : ℂ) * iteratedDeriv (K - j.1 + 1) gm (s * δ)) +
          (∫ s in (0 : ℝ)..1, (((1 - s) ^ (K - j.1) : ℝ) : ℂ) * iteratedDeriv (K - j.1 + 1) gp (s * δ)) =
          ∫ s in (0 : ℝ)..1, (((1 - s) ^ (K - j.1) : ℝ) : ℂ) *
            (iteratedDeriv (K - j.1 + 1) gm (s * δ) + iteratedDeriv (K - j.1 + 1) gp (s * δ)) := by
        rw [← intervalIntegral.integral_add
          ((by have hc := continuous_iff_continuousAt.mpr fun r => (hgm_d (K - j.1 + 1) r).continuousAt; fun_prop : Continuous _).intervalIntegrable 0 1)
          ((by have hc := continuous_iff_continuousAt.mpr fun r => (hgp_d (K - j.1 + 1) r).continuousAt; fun_prop : Continuous _).intervalIntegrable 0 1)]
        refine intervalIntegral.integral_congr fun s _ => by ring
      have hadd_sum : (∑ k ∈ Finset.range (K - j.1 + 1), ((δ ^ k / (Nat.factorial k : ℝ) : ℝ) : ℂ) * iteratedDeriv k gm 0) +
          (∑ k ∈ Finset.range (K - j.1 + 1), ((δ ^ k / (Nat.factorial k : ℝ) : ℝ) : ℂ) * iteratedDeriv k gp 0) =
          ∑ k ∈ Finset.range (K - j.1 + 1), ((δ ^ k / (Nat.factorial k : ℝ) : ℝ) : ℂ) *
            (iteratedDeriv k gm 0 + iteratedDeriv k gp 0) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => by ring
      linear_combination htm + htp + hadd_sum +
        ((δ ^ (K - j.1 + 1) / (Nat.factorial (K - j.1) : ℝ) : ℝ) : ℂ) * hadd_int
    change (δ : ℂ) ^ j.1 * (gm δ + gp δ) = _
    rw [hcomb, mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_add]; push_cast; ring
    · have hexp_j : j.1 + (K - j.1 + 1) = K + 1 := by omega
      have hpow_j : (δ : ℂ) ^ j.1 * ((δ ^ (K - j.1 + 1) / (Nat.factorial (K - j.1) : ℝ) : ℝ) : ℂ) =
          (δ : ℂ) ^ (K + 1) * ((1 / (Nat.factorial (K - j.1) : ℝ) : ℝ) : ℂ) := by
        push_cast; rw [← mul_div_assoc, ← pow_add, hexp_j]; ring
      rw [← mul_assoc, hpow_j, mul_assoc]
      congr 2
      refine intervalIntegral.integral_congr fun s _ => ?_
      rw [iteratedDeriv_evalExpr hφ, iteratedDeriv_evalExpr hφ]
  change ∑ j : Fin (K + 1), (δ : ℂ) ^ j.1 *
      (evalExpr φ p_minus (initExpr w p_minus) (F_minus j) δ v t +
        evalExpr φ p_plus (initExpr w p_plus) (F_plus j) δ v t) = _
  simp_rw [hterm_tay]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  -- Show the double sum of Taylor terms equals 0 by reindexing m = j + k and applying reflectProfiles_cancel!
  have hpoly_zero : ∑ j : Fin (K + 1), ∑ k ∈ Finset.range (K - j.1 + 1),
      (δ : ℂ) ^ (j.1 + k) * (((1 / (Nat.factorial k : ℝ) : ℝ) : ℂ) *
        (iteratedDeriv k (fun u => evalExpr φ p_minus (initExpr w p_minus) (F_minus j) u v t) 0 +
          iteratedDeriv k (fun u => evalExpr φ p_plus (initExpr w p_plus) (F_plus j) u v t) 0)) = 0 := by
    let term : ℕ → ℕ → ℂ := fun r m =>
      if hr : r ≤ K then
        ((1 / (Nat.factorial (m - r) : ℝ) : ℝ) : ℂ) *
          (iteratedDeriv (m - r) (fun u => evalExpr φ p_minus (initExpr w p_minus) (F_minus ⟨r, by omega⟩) u v t) 0 +
            iteratedDeriv (m - r) (fun u => evalExpr φ p_plus (initExpr w p_plus) (F_plus ⟨r, by omega⟩) u v t) 0)
      else 0
    have hreidx : (∑ j : Fin (K + 1), ∑ k ∈ Finset.range (K - j.1 + 1),
        (δ : ℂ) ^ (j.1 + k) * (((1 / (Nat.factorial k : ℝ) : ℝ) : ℂ) *
          (iteratedDeriv k (fun u => evalExpr φ p_minus (initExpr w p_minus) (F_minus j) u v t) 0 +
            iteratedDeriv k (fun u => evalExpr φ p_plus (initExpr w p_plus) (F_plus j) u v t) 0))) =
        ∑ m : Fin (K + 1), (δ : ℂ) ^ m.1 * ∑ r : Fin (m.1 + 1), term r.1 m.1 := by
      -- Express both sides as sums over {(r, m) : Fin (K+1) × Fin (K+1) | r ≤ m}
      have hlhs : (∑ j : Fin (K + 1), ∑ k ∈ Finset.range (K - j.1 + 1),
          (δ : ℂ) ^ (j.1 + k) * (((1 / (Nat.factorial k : ℝ) : ℝ) : ℂ) *
            (iteratedDeriv k (fun u => evalExpr φ p_minus (initExpr w p_minus) (F_minus j) u v t) 0 +
              iteratedDeriv k (fun u => evalExpr φ p_plus (initExpr w p_plus) (F_plus j) u v t) 0))) =
          ∑ j : Fin (K + 1), ∑ m : Fin (K + 1), if j.1 ≤ m.1 then (δ : ℂ) ^ m.1 * term j.1 m.1 else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        refine Finset.sum_bij (fun k hk => ⟨j.1 + k, by have := Finset.mem_range.mp hk; omega⟩) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · intro k₁ _ k₂ _ h; have := congrArg Fin.val h; dsimp at this; omega
        · intro m hm
          have hjm : j.1 ≤ m.1 := (Finset.mem_filter.mp hm).2
          exact ⟨m.1 - j.1, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp; omega)⟩
        · intro k hk
          have hjK : j.1 ≤ K := by omega
          simp only [term, hjK, ↓reduceDIte, Nat.add_sub_cancel_left]
      rw [hlhs, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.mul_sum]
      refine Finset.sum_bij (fun j hj => ⟨j.1, by have := (Finset.mem_filter.mp hj).2; omega⟩) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_univ _
      · intro j₁ _ j₂ _ h; exact Fin.ext (congrArg (Fin.val (n := m.1 + 1)) h)
      · intro r _
        exact ⟨⟨r.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext rfl⟩
      · intro j _; rfl
    rw [hreidx]
    refine Finset.sum_eq_zero fun m _ => ?_
    have hcan := reflectProfiles_cancel hφ hp w K F_minus m v t
    have hsum_eq : ∑ r : Fin (m.1 + 1), term r.1 m.1 = 0 := by
      rw [← hcan]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [term, show r.1 ≤ K by omega, p_plus, F_plus]
    rw [hsum_eq, mul_zero]
  rw [hpoly_zero, zero_add]

private theorem allConstLe_iterate_diffU (w : Wall) {p : V (n + 1)} (hp : ‖p‖ ≤ 2) (k : ℕ) :
    ∀ s ∈ (diffU_expr (p (Fin.last n)))^[k] (initExpr w p), s.1.AllConstLe 2 := by
  have hpl : |p (Fin.last n)| ≤ 2 :=
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p (Fin.last n) : |p (Fin.last n)| ≤ ‖p‖).trans hp
  induction k with
  | zero => exact allConstLe_initExpr w hp
  | succ k ih => rw [Function.iterate_succ_apply']; exact allConstLe_diffU_expr hpl ih

private theorem sameShape_iterate_diffU (w : Wall) (p : V (n + 1)) (k : ℕ) :
    SymExpr.SameShape ((diffU_expr (p (Fin.last n)))^[k] (initExpr w p))
      ((diffU_expr (n := n) 0)^[k] (initExpr w 0)) := by
  induction k with
  | zero => exact initExpr_sameShape w p
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact ih.diffU

private theorem SymCoeff.SameShape.diffW :
    ∀ {a b : SymCoeff n}, a.SameShape b → a.diffW.SameShape b.diffW
  | .const _, .const _, _ => trivial
  | .varU, .varU, _ => trivial
  | .varW, .varW, _ => trivial
  | .phiD _, .phiD _, _ => trivial
  | .gradPhiD _ _, .gradPhiD _ _, _ => trivial
  | .add _ _, .add _ _, h => ⟨h.1.diffW, h.2.diffW⟩
  | .mul _ _, .mul _ _, h => ⟨⟨h.1.diffW, h.2⟩, ⟨h.1, h.2.diffW⟩⟩

private theorem SymExpr.SameShape.diffW {p : V (n + 1)} {E₁ E₂ : SymExpr n}
    (h : SymExpr.SameShape E₁ E₂) :
    SymExpr.SameShape (diffW_expr p E₁) (diffW_expr 0 E₂) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hhd _ ih =>
    unfold diffW_expr at ih ⊢
    rw [List.flatMap_cons, List.flatMap_cons]
    refine forall₂_append ?_ ih
    rcases hhd with ⟨h1, h2⟩
    unfold diffW_term
    refine forall₂_append ?_ ?_
    · exact List.Forall₂.cons ⟨h1.diffW, h2⟩
        (List.Forall₂.cons ⟨⟨trivial, h1⟩, congrArg DiffOp.lapI h2⟩ List.Forall₂.nil)
    · refine List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr ?_)
      exact List.forall₂_same.mpr fun _ _ => ⟨⟨trivial, h1⟩, congrArg (DiffOp.deriv _) h2⟩

private theorem allConstLe_diffW_expr {p : V (n + 1)} (hp : ‖p‖ ≤ 2) {E : SymExpr n}
    (hE : ∀ s ∈ E, s.1.AllConstLe 2) : ∀ s ∈ diffW_expr p E, s.1.AllConstLe 4 := by
  have hmono : ∀ g : SymCoeff n, g.AllConstLe 2 → g.AllConstLe 4 := by
    intro g hg
    induction g with
    | const _ => exact hg.trans (by norm_num)
    | varU => trivial
    | varW => trivial
    | phiD _ => trivial
    | gradPhiD _ _ => trivial
    | add _ _ iha ihb => exact ⟨iha hg.1, ihb hg.2⟩
    | mul _ _ iha ihb => exact ⟨iha hg.1, ihb hg.2⟩
  have hdw_c : ∀ g : SymCoeff n, g.AllConstLe 4 → g.diffW.AllConstLe 4 := by
    intro g hg
    induction g with
    | const _ => simp [SymCoeff.diffW, SymCoeff.AllConstLe]
    | varU => simp [SymCoeff.diffW, SymCoeff.AllConstLe]
    | varW => simp [SymCoeff.diffW, SymCoeff.AllConstLe]
    | phiD _ => simp [SymCoeff.diffW, SymCoeff.AllConstLe]
    | gradPhiD _ _ => simp [SymCoeff.diffW, SymCoeff.AllConstLe]
    | add _ _ iha ihb => exact ⟨iha hg.1, ihb hg.2⟩
    | mul _ _ iha ihb => exact ⟨⟨iha hg.1, hg.2⟩, ⟨hg.1, ihb hg.2⟩⟩
  intro s hs
  rcases List.mem_flatMap.mp hs with ⟨e, he, hse⟩
  have he4 := hmono e.1 (hE e he)
  simp only [diffW_term, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hse
  rcases hse with (rfl | rfl) | ⟨k, _, rfl⟩
  · exact hdw_c e.1 he4
  · exact ⟨trivial, he4⟩
  · refine ⟨?_, he4⟩
    change ‖((-2 * p k : ℝ) : ℂ)‖ ≤ 4
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hpk : |p k| ≤ 2 := (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p k : |p k| ≤ ‖p‖).trans hp
    linarith

private theorem clm_dist_eq_norm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (a b : E →L[ℝ] F) :
    @dist (E →L[ℝ] F) ContinuousLinearMap.toPseudoMetricSpace.toDist a b = ‖a - b‖ :=
  @dist_eq_norm (E →L[ℝ] F) ContinuousLinearMap.toSeminormedAddCommGroup a b

private theorem continuous_clm_add {X E F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : X → (E →L[ℝ] F)} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => f x + g x) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, @Metric.tendsto_nhds (E →L[ℝ] F) X ContinuousLinearMap.toPseudoMetricSpace]
  intro ε hε
  have h1 := (@Metric.tendsto_nhds (E →L[ℝ] F) X ContinuousLinearMap.toPseudoMetricSpace).mp
    (hf.continuousAt (x := x₀)) (ε / 2) (half_pos hε)
  have h2 := (@Metric.tendsto_nhds (E →L[ℝ] F) X ContinuousLinearMap.toPseudoMetricSpace).mp
    (hg.continuousAt (x := x₀)) (ε / 2) (half_pos hε)
  filter_upwards [h1, h2] with x hx1 hx2
  rw [clm_dist_eq_norm] at hx1 hx2 ⊢
  have hsplit : (f x + g x) - (f x₀ + g x₀) = (f x - f x₀) + (g x - g x₀) := by abel
  rw [hsplit]
  exact (norm_add_le _ _).trans_lt (by linarith)

private theorem continuous_clm_norm {X E F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X → (E →L[ℝ] F)} (hf : Continuous f) :
    Continuous (fun x => ‖f x‖) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have h1 := (@Metric.tendsto_nhds (E →L[ℝ] F) X ContinuousLinearMap.toPseudoMetricSpace).mp
    (hf.continuousAt (x := x₀)) ε hε
  filter_upwards [h1] with x hx
  rw [clm_dist_eq_norm] at hx
  rw [Real.dist_eq]
  exact (abs_norm_sub_norm_le (f x) (f x₀)).trans_lt hx

private theorem continuous_clm_comp₂ {X E F G : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : X → (F →L[ℝ] G)} {g : X → (E →L[ℝ] F)}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => (f x).comp (g x)) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let Mf : ℝ := ‖f x₀‖ + 1
  let Mg : ℝ := ‖g x₀‖ + 1
  have hMf : 0 < Mf := by dsimp only [Mf]; linarith [ContinuousLinearMap.opNorm_nonneg (f x₀)]
  have hMg : 0 < Mg := by dsimp only [Mg]; linarith [ContinuousLinearMap.opNorm_nonneg (g x₀)]
  have h1 : ∀ᶠ x in nhds x₀, dist (f x) (f x₀) < min 1 (ε / (2 * Mg)) :=
    Metric.tendsto_nhds.mp hf.continuousAt _ (lt_min zero_lt_one (div_pos hε (by positivity)))
  have h2 : ∀ᶠ x in nhds x₀, dist (g x) (g x₀) < min 1 (ε / (2 * Mf)) :=
    Metric.tendsto_nhds.mp hg.continuousAt _ (lt_min zero_lt_one (div_pos hε (by positivity)))
  filter_upwards [h1, h2] with x hx1 hx2
  rw [dist_eq_norm] at hx1 hx2 ⊢
  have hsplit : (f x).comp (g x) - (f x₀).comp (g x₀) =
      (f x - f x₀).comp (g x) + (f x₀).comp (g x - g x₀) := by
    apply ContinuousLinearMap.ext; intro v
    simp [sub_add_sub_cancel]
  have hgx_le : ‖g x‖ ≤ Mg := by
    have htr : ‖g x‖ ≤ ‖g x - g x₀‖ + ‖g x₀‖ := by
      have := norm_add_le (g x - g x₀) (g x₀)
      simpa using this
    have : ‖g x - g x₀‖ < 1 := lt_of_lt_of_le hx2 (min_le_left _ _)
    dsimp only [Mg]; linarith
  have ha : ‖(f x - f x₀).comp (g x)‖ < ε / 2 := by
    have hle := ContinuousLinearMap.opNorm_comp_le (f x - f x₀) (g x)
    have hf_lt : ‖f x - f x₀‖ < ε / (2 * Mg) := lt_of_lt_of_le hx1 (min_le_right _ _)
    have hmul : ‖f x - f x₀‖ * ‖g x‖ < (ε / (2 * Mg)) * Mg :=
      (mul_le_mul_of_nonneg_left hgx_le (ContinuousLinearMap.opNorm_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_right hf_lt hMg)
    have heq : (ε / (2 * Mg)) * Mg = ε / 2 := by field_simp [hMg.ne']
    linarith
  have hb : ‖(f x₀).comp (g x - g x₀)‖ < ε / 2 := by
    have hle := ContinuousLinearMap.opNorm_comp_le (f x₀) (g x - g x₀)
    have hg_lt : ‖g x - g x₀‖ < ε / (2 * Mf) := lt_of_lt_of_le hx2 (min_le_right _ _)
    have hfx_le : ‖f x₀‖ ≤ Mf := by dsimp only [Mf]; linarith
    have hmul : ‖f x₀‖ * ‖g x - g x₀‖ < Mf * (ε / (2 * Mf)) :=
      (mul_le_mul_of_nonneg_right hfx_le (ContinuousLinearMap.opNorm_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_left hg_lt hMf)
    have heq : Mf * (ε / (2 * Mf)) = ε / 2 := by field_simp [hMf.ne']
    linarith
  rw [hsplit]
  exact (norm_add_le ((f x - f x₀).comp (g x)) ((f x₀).comp (g x - g x₀))).trans_lt (by linarith)

private theorem continuous_clm_compL_left {X E F G : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : X → (F →L[ℝ] G)} (hf : Continuous f) :
    Continuous (fun x => ContinuousLinearMap.compL ℝ E F G (f x)) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, @Metric.tendsto_nhds ((E →L[ℝ] F) →L[ℝ] E →L[ℝ] G) X ContinuousLinearMap.toPseudoMetricSpace]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hf.continuousAt ε hε] with x hx
  rw [dist_eq_norm] at hx
  rw [clm_dist_eq_norm]
  have hle : ‖ContinuousLinearMap.compL ℝ E F G (f x) - ContinuousLinearMap.compL ℝ E F G (f x₀)‖ ≤
      ‖f x - f x₀‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg _) fun g => ?_
    have hsub : (ContinuousLinearMap.compL ℝ E F G (f x) - ContinuousLinearMap.compL ℝ E F G (f x₀)) g =
        (f x - f x₀).comp g := by
      apply ContinuousLinearMap.ext; intro v; simp
    rw [hsub]
    exact ContinuousLinearMap.opNorm_comp_le (f x - f x₀) g
  exact hle.trans_lt hx

private theorem continuous_clm_compL_flip {X E F G : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : X → (E →L[ℝ] F)} (hg : Continuous g) :
    Continuous (fun x => (ContinuousLinearMap.compL ℝ E F G).flip (g x)) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, @Metric.tendsto_nhds ((F →L[ℝ] G) →L[ℝ] E →L[ℝ] G) X ContinuousLinearMap.toPseudoMetricSpace]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hg.continuousAt ε hε] with x hx
  rw [dist_eq_norm] at hx
  rw [clm_dist_eq_norm]
  have hle : ‖(ContinuousLinearMap.compL ℝ E F G).flip (g x) - (ContinuousLinearMap.compL ℝ E F G).flip (g x₀)‖ ≤
      ‖g x - g x₀‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg _) fun f => ?_
    have hsub : ((ContinuousLinearMap.compL ℝ E F G).flip (g x) -
        (ContinuousLinearMap.compL ℝ E F G).flip (g x₀)) f = f.comp (g x - g x₀) := by
      apply ContinuousLinearMap.ext; intro v; simp
    rw [hsub, mul_comm]
    exact ContinuousLinearMap.opNorm_comp_le f (g x - g x₀)
  exact hle.trans_lt hx

private theorem continuous_clm_smul_R {X E F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : X → ℝ} {f : X → (E →L[ℝ] F)} (hc : Continuous c) (hf : Continuous f) :
    Continuous (fun x => c x • f x) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let Mc : ℝ := |c x₀| + 1
  let Mf : ℝ := ‖f x₀‖ + 1
  have hMc : 0 < Mc := by dsimp only [Mc]; linarith [abs_nonneg (c x₀)]
  have hMf : 0 < Mf := by dsimp only [Mf]; linarith [ContinuousLinearMap.opNorm_nonneg (f x₀)]
  have h1 : ∀ᶠ x in nhds x₀, dist (c x) (c x₀) < min 1 (ε / (2 * Mf)) :=
    Metric.tendsto_nhds.mp hc.continuousAt _ (lt_min zero_lt_one (div_pos hε (by positivity)))
  have h2 : ∀ᶠ x in nhds x₀, dist (f x) (f x₀) < min 1 (ε / (2 * Mc)) :=
    Metric.tendsto_nhds.mp hf.continuousAt _ (lt_min zero_lt_one (div_pos hε (by positivity)))
  filter_upwards [h1, h2] with x hx1 hx2
  rw [dist_eq_norm] at hx1 hx2 ⊢
  rw [Real.norm_eq_abs] at hx1
  have hsplit : c x • f x - c x₀ • f x₀ = (c x - c x₀) • f x + c x₀ • (f x - f x₀) := by
    apply ContinuousLinearMap.ext; intro v; simp [sub_smul, smul_sub]
  have hfx_le : ‖f x‖ ≤ Mf := by
    have htr : ‖f x‖ ≤ ‖f x - f x₀‖ + ‖f x₀‖ := by simpa using norm_add_le (f x - f x₀) (f x₀)
    have : ‖f x - f x₀‖ < 1 := lt_of_lt_of_le hx2 (min_le_left _ _)
    dsimp only [Mf]; linarith
  have ha : ‖(c x - c x₀) • f x‖ < ε / 2 := by
    have hle : ‖(c x - c x₀) • f x‖ ≤ |c x - c x₀| * ‖f x‖ := by
      simpa [Real.norm_eq_abs] using ContinuousLinearMap.opNorm_smul_le (c x - c x₀) (f x)
    have hc_lt : |c x - c x₀| < ε / (2 * Mf) := lt_of_lt_of_le hx1 (min_le_right _ _)
    have hmul : |c x - c x₀| * ‖f x‖ < (ε / (2 * Mf)) * Mf :=
      (mul_le_mul_of_nonneg_left hfx_le (abs_nonneg _)).trans_lt (mul_lt_mul_of_pos_right hc_lt hMf)
    have heq : (ε / (2 * Mf)) * Mf = ε / 2 := by field_simp [hMf.ne']
    linarith
  have hb : ‖c x₀ • (f x - f x₀)‖ < ε / 2 := by
    have hle : ‖c x₀ • (f x - f x₀)‖ ≤ |c x₀| * ‖f x - f x₀‖ := by
      simpa [Real.norm_eq_abs] using ContinuousLinearMap.opNorm_smul_le (c x₀) (f x - f x₀)
    have hf_lt : ‖f x - f x₀‖ < ε / (2 * Mc) := lt_of_lt_of_le hx2 (min_le_right _ _)
    have hc_le : |c x₀| ≤ Mc := by dsimp only [Mc]; linarith
    have hmul : |c x₀| * ‖f x - f x₀‖ < Mc * (ε / (2 * Mc)) :=
      (mul_le_mul_of_nonneg_right hc_le (ContinuousLinearMap.opNorm_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_left hf_lt hMc)
    have heq : Mc * (ε / (2 * Mc)) = ε / 2 := by field_simp [hMc.ne']
    linarith
  rw [hsplit]
  exact (norm_add_le ((c x - c x₀) • f x) (c x₀ • (f x - f x₀))).trans_lt (by linarith)

private theorem continuous_clm_smul_C {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : X → ℂ} {f : X → (E →L[ℝ] ℂ)} (hc : Continuous c) (hf : Continuous f) :
    Continuous (fun x => c x • f x) := by
  have hsm_le : ∀ (z : ℂ) (L : E →L[ℝ] ℂ), ‖z • L‖ ≤ ‖z‖ * ‖L‖ := fun z L => by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg z) (ContinuousLinearMap.opNorm_nonneg L)) fun v => ?_
    change ‖z * L v‖ ≤ _
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (L.le_opNorm v) (norm_nonneg z)).trans_eq (by ring)
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let Mc : ℝ := ‖c x₀‖ + 1
  let Mf : ℝ := ‖f x₀‖ + 1
  have hMc : 0 < Mc := by dsimp only [Mc]; linarith [norm_nonneg (c x₀)]
  have hMf : 0 < Mf := by dsimp only [Mf]; linarith [ContinuousLinearMap.opNorm_nonneg (f x₀)]
  have h1 : ∀ᶠ x in nhds x₀, dist (c x) (c x₀) < min 1 (ε / (2 * Mf)) :=
    Metric.tendsto_nhds.mp hc.continuousAt _ (lt_min zero_lt_one (div_pos hε (by positivity)))
  have h2 : ∀ᶠ x in nhds x₀, dist (f x) (f x₀) < min 1 (ε / (2 * Mc)) :=
    Metric.tendsto_nhds.mp hf.continuousAt _ (lt_min zero_lt_one (div_pos hε (by positivity)))
  filter_upwards [h1, h2] with x hx1 hx2
  rw [dist_eq_norm] at hx1 hx2 ⊢
  have hsplit : c x • f x - c x₀ • f x₀ = (c x - c x₀) • f x + c x₀ • (f x - f x₀) := by
    apply ContinuousLinearMap.ext; intro v
    change c x * f x v - c x₀ * f x₀ v = (c x - c x₀) * f x v + c x₀ * (f x v - f x₀ v)
    ring
  have hfx_le : ‖f x‖ ≤ Mf := by
    have htr : ‖f x‖ ≤ ‖f x - f x₀‖ + ‖f x₀‖ := by simpa using norm_add_le (f x - f x₀) (f x₀)
    have : ‖f x - f x₀‖ < 1 := lt_of_lt_of_le hx2 (min_le_left _ _)
    dsimp only [Mf]; linarith
  have ha : ‖(c x - c x₀) • f x‖ < ε / 2 := by
    have hc_lt : ‖c x - c x₀‖ < ε / (2 * Mf) := lt_of_lt_of_le hx1 (min_le_right _ _)
    have hmul : ‖c x - c x₀‖ * ‖f x‖ < (ε / (2 * Mf)) * Mf :=
      (mul_le_mul_of_nonneg_left hfx_le (norm_nonneg _)).trans_lt (mul_lt_mul_of_pos_right hc_lt hMf)
    have heq : (ε / (2 * Mf)) * Mf = ε / 2 := by field_simp [hMf.ne']
    linarith [hsm_le (c x - c x₀) (f x)]
  have hb : ‖c x₀ • (f x - f x₀)‖ < ε / 2 := by
    have hf_lt : ‖f x - f x₀‖ < ε / (2 * Mc) := lt_of_lt_of_le hx2 (min_le_right _ _)
    have hc_le : ‖c x₀‖ ≤ Mc := by dsimp only [Mc]; linarith
    have hmul : ‖c x₀‖ * ‖f x - f x₀‖ < Mc * (ε / (2 * Mc)) :=
      (mul_le_mul_of_nonneg_right hc_le (ContinuousLinearMap.opNorm_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_left hf_lt hMc)
    have heq : Mc * (ε / (2 * Mc)) = ε / 2 := by field_simp [hMc.ne']
    linarith [hsm_le (c x₀) (f x - f x₀)]
  rw [hsplit]
  exact (norm_add_le ((c x - c x₀) • f x) (c x₀ • (f x - f x₀))).trans_lt (by linarith)

private theorem continuous_clm_smulRight_C {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : X → (E →L[ℝ] ℂ)} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => (f x).smulRight (g x)) := by
  have hsmR : ∀ a b : E →L[ℝ] ℂ, ‖a.smulRight b‖ ≤ ‖a‖ * ‖b‖ := fun a b => by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (ContinuousLinearMap.opNorm_nonneg a)
      (ContinuousLinearMap.opNorm_nonneg b)) fun v => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    change ‖a v * b w‖ ≤ _
    rw [norm_mul]
    exact (mul_le_mul (a.le_opNorm v) (b.le_opNorm w) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, @Metric.tendsto_nhds (E →L[ℝ] E →L[ℝ] ℂ) X ContinuousLinearMap.toPseudoMetricSpace]
  intro ε hε
  let Mf : ℝ := ‖f x₀‖ + 1
  let Mg : ℝ := ‖g x₀‖ + 1
  have hMf : 0 < Mf := by dsimp only [Mf]; linarith [ContinuousLinearMap.opNorm_nonneg (f x₀)]
  have hMg : 0 < Mg := by dsimp only [Mg]; linarith [ContinuousLinearMap.opNorm_nonneg (g x₀)]
  have h1 : ∀ᶠ x in nhds x₀, dist (f x) (f x₀) < min 1 (ε / (2 * Mg)) :=
    Metric.tendsto_nhds.mp hf.continuousAt _ (lt_min zero_lt_one (div_pos hε (by positivity)))
  have h2 : ∀ᶠ x in nhds x₀, dist (g x) (g x₀) < min 1 (ε / (2 * Mf)) :=
    Metric.tendsto_nhds.mp hg.continuousAt _ (lt_min zero_lt_one (div_pos hε (by positivity)))
  filter_upwards [h1, h2] with x hx1 hx2
  rw [dist_eq_norm] at hx1 hx2
  rw [clm_dist_eq_norm]
  have hsplit : (f x).smulRight (g x) - (f x₀).smulRight (g x₀) =
      (f x - f x₀).smulRight (g x) + (f x₀).smulRight (g x - g x₀) := by
    apply ContinuousLinearMap.ext; intro v; apply ContinuousLinearMap.ext; intro w
    change f x v * g x w - f x₀ v * g x₀ w = (f x v - f x₀ v) * g x w + f x₀ v * (g x w - g x₀ w)
    ring
  have hgx_le : ‖g x‖ ≤ Mg := by
    have htr : ‖g x‖ ≤ ‖g x - g x₀‖ + ‖g x₀‖ := by simpa using norm_add_le (g x - g x₀) (g x₀)
    have : ‖g x - g x₀‖ < 1 := lt_of_lt_of_le hx2 (min_le_left _ _)
    dsimp only [Mg]; linarith
  have ha : ‖(f x - f x₀).smulRight (g x)‖ < ε / 2 := by
    have hf_lt : ‖f x - f x₀‖ < ε / (2 * Mg) := lt_of_lt_of_le hx1 (min_le_right _ _)
    have hmul : ‖f x - f x₀‖ * ‖g x‖ < (ε / (2 * Mg)) * Mg :=
      (mul_le_mul_of_nonneg_left hgx_le (ContinuousLinearMap.opNorm_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_right hf_lt hMg)
    have heq : (ε / (2 * Mg)) * Mg = ε / 2 := by field_simp [hMg.ne']
    linarith [hsmR (f x - f x₀) (g x)]
  have hb : ‖(f x₀).smulRight (g x - g x₀)‖ < ε / 2 := by
    have hg_lt : ‖g x - g x₀‖ < ε / (2 * Mf) := lt_of_lt_of_le hx2 (min_le_right _ _)
    have hfx_le : ‖f x₀‖ ≤ Mf := by dsimp only [Mf]; linarith
    have hmul : ‖f x₀‖ * ‖g x - g x₀‖ < Mf * (ε / (2 * Mf)) :=
      (mul_le_mul_of_nonneg_right hfx_le (ContinuousLinearMap.opNorm_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_left hg_lt hMf)
    have heq : Mf * (ε / (2 * Mf)) = ε / 2 := by field_simp [hMf.ne']
    linarith [hsmR (f x₀) (g x - g x₀)]
  rw [hsplit]
  exact (norm_add_le ((f x - f x₀).smulRight (g x)) ((f x₀).smulRight (g x - g x₀))).trans_lt (by linarith)

private theorem contDiff_two_unit_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E → ℝ → ℂ) (M_int : ℝ)
    (hG_cd : ∀ s ∈ Icc (0 : ℝ) 1, ContDiff ℝ 2 (fun x => G x s))
    (hG0_cont : Continuous (fun p : E × ℝ => G p.1 p.2))
    (hG1_cont : Continuous (fun p : E × ℝ => fderiv ℝ (fun x => G x p.2) p.1))
    (hG2_cont : Continuous (fun p : E × ℝ => fderiv ℝ (fderiv ℝ (fun x => G x p.2)) p.1))
    (hG_b : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ≤ 2, ∀ x : E, ‖iteratedFDeriv ℝ r (fun z => G z s) x‖ ≤ M_int) :
    ContDiff ℝ 2 (fun x : E => ∫ s in (0 : ℝ)..1, G x s) ∧
    ∀ r ≤ 2, ∀ x : E, ‖iteratedFDeriv ℝ r (fun z : E => ∫ s in (0 : ℝ)..1, G z s) x‖ ≤ M_int := by
  have : PseudoMetrizableSpace (E →L[ℝ] E →L[ℝ] ℂ) :=
    @PseudoEMetricSpace.pseudoMetrizableSpace (E →L[ℝ] E →L[ℝ] ℂ)
      ContinuousLinearMap.toPseudoMetricSpace.toPseudoEMetricSpace
  have hfd1 : ∀ x : E, HasFDerivAt (fun z => ∫ s in (0 : ℝ)..1, G z s)
      (∫ s in (0 : ℝ)..1, fderiv ℝ (fun z => G z s) x) x := fun x => by
    have heq1 : (fun z => ∫ s in (0 : ℝ)..1, G z s) = fun z => ∫ s in Ioc (0 : ℝ) 1, G z s :=
      funext fun z => intervalIntegral.integral_of_le zero_le_one
    have heq2 : (∫ s in (0 : ℝ)..1, fderiv ℝ (fun z => G z s) x) =
        ∫ s in Ioc (0 : ℝ) 1, fderiv ℝ (fun z => G z s) x :=
      intervalIntegral.integral_of_le zero_le_one
    rw [heq1, heq2]
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le
      (μ := volume.restrict (Ioc (0 : ℝ) 1)) (s := ball x 1)
      (F := G) (F' := fun z s => fderiv ℝ (fun y => G y s) z) (x₀ := x)
      (bound := fun _ => M_int)
      (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
      (Eventually.of_forall fun z => (hG0_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ((hG0_cont.comp (continuous_const.prodMk continuous_id)).integrableOn_Ioc)
      ((hG1_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs z _
        have := hG_b s ⟨hs.1.le, hs.2⟩ 1 (by omega) z
        rwa [norm_iteratedFDeriv_one] at this)
      (integrableOn_const (by simp))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs z _
        exact ((hG_cd s ⟨hs.1.le, hs.2⟩).differentiable (by norm_num) z).hasFDerivAt)
  have hfd2 : ∀ x : E, HasFDerivAt (fderiv ℝ (fun z => ∫ s in (0 : ℝ)..1, G z s))
      (∫ s in (0 : ℝ)..1, fderiv ℝ (fderiv ℝ (fun z => G z s)) x) x := fun x => by
    have hfun : fderiv ℝ (fun z => ∫ s in (0 : ℝ)..1, G z s) =
        fun z => ∫ s in Ioc (0 : ℝ) 1, fderiv ℝ (fun y => G y s) z :=
      funext fun z => (hfd1 z).fderiv.trans (intervalIntegral.integral_of_le zero_le_one)
    have heq2 : (∫ s in (0 : ℝ)..1, fderiv ℝ (fderiv ℝ (fun z => G z s)) x) =
        ∫ s in Ioc (0 : ℝ) 1, fderiv ℝ (fderiv ℝ (fun z => G z s)) x :=
      intervalIntegral.integral_of_le zero_le_one
    rw [hfun, heq2]
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le
      (μ := volume.restrict (Ioc (0 : ℝ) 1)) (s := ball x 1)
      (F := fun z s => fderiv ℝ (fun y => G y s) z)
      (F' := fun z s => fderiv ℝ (fderiv ℝ (fun y => G y s)) z) (x₀ := x)
      (bound := fun _ => M_int)
      (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
      (Eventually.of_forall fun z => (hG1_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ((hG1_cont.comp (continuous_const.prodMk continuous_id)).integrableOn_Ioc)
      ((hG2_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs z _
        have := hG_b s ⟨hs.1.le, hs.2⟩ 2 le_rfl z
        rwa [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at this)
      (integrableOn_const (by simp))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs z _
        exact (((hG_cd s ⟨hs.1.le, hs.2⟩).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) z).hasFDerivAt)
  have hcd2 : ContDiff ℝ 2 (fun x => ∫ s in (0 : ℝ)..1, G x s) := by
    rw [contDiff_two_iff_fderiv]
    refine ⟨fun x => (hfd1 x).differentiableAt, fun x => (hfd2 x).differentiableAt, ?_⟩
    have hfun2 : fderiv ℝ (fderiv ℝ (fun z => ∫ s in (0 : ℝ)..1, G z s)) =
        fun x => ∫ s in Ioc (0 : ℝ) 1, fderiv ℝ (fderiv ℝ (fun z => G z s)) x :=
      funext fun x => (hfd2 x).fderiv.trans (intervalIntegral.integral_of_le zero_le_one)
    rw [hfun2]
    exact continuous_iff_continuousAt.mpr fun x =>
      continuousAt_of_dominated
        (Eventually.of_forall fun z => (hG2_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (Eventually.of_forall fun z => by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          have := hG_b s ⟨hs.1.le, hs.2⟩ 2 le_rfl z
          rwa [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at this)
        (integrableOn_const (by simp))
        (Eventually.of_forall fun s => hG2_cont.continuousAt.comp (continuousAt_id.prodMk continuousAt_const))
  refine ⟨hcd2, fun r hr x => ?_⟩
  interval_cases r
  · rw [norm_iteratedFDeriv_zero]
    have h0 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun s => G x s) (C := M_int) fun s hs => by
        rw [uIoc_of_le zero_le_one] at hs
        simpa [norm_iteratedFDeriv_zero] using hG_b s ⟨hs.1.le, hs.2⟩ 0 (by omega) x
    simpa using h0
  · rw [norm_iteratedFDeriv_one, (hfd1 x).fderiv]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun s => fderiv ℝ (fun z => G z s) x) (C := M_int) fun s hs => by
        rw [uIoc_of_le zero_le_one] at hs
        have := hG_b s ⟨hs.1.le, hs.2⟩ 1 (by omega) x
        rwa [norm_iteratedFDeriv_one] at this
    simpa using h1
  · rw [show ‖iteratedFDeriv ℝ 2 (fun z => ∫ s in (0 : ℝ)..1, G z s) x‖ =
      ‖fderiv ℝ (fderiv ℝ (fun z => ∫ s in (0 : ℝ)..1, G z s)) x‖ by
        rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one],
      (hfd2 x).fderiv]
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun s => fderiv ℝ (fderiv ℝ (fun z => G z s)) x) (C := M_int) fun s hs => by
        rw [uIoc_of_le zero_le_one] at hs
        have := hG_b s ⟨hs.1.le, hs.2⟩ 2 le_rfl x
        rwa [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at this
    simpa using h2

private theorem contDiff_two_slice_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E × ℝ → ℂ} (hG : ContDiff ℝ 2 G) :
    Continuous G ∧
    Continuous (fun q : E × ℝ => fderiv ℝ (fun x => G (x, q.2)) q.1) ∧
    Continuous (fun q : E × ℝ => fderiv ℝ (fderiv ℝ (fun x => G (x, q.2))) q.1) := by
  let inl := ContinuousLinearMap.inl ℝ E ℝ
  have hinl : inl = (ContinuousLinearMap.id ℝ E).prod 0 := by
    apply ContinuousLinearMap.ext; intro x; simp [inl]
  have h1 : ∀ q : E × ℝ, fderiv ℝ (fun x => G (x, q.2)) q.1 = (fderiv ℝ G q).comp inl := fun q => by
    have hd : HasFDerivAt (fun x : E => (x, q.2)) inl q.1 := by
      rw [hinl]; exact (hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1)
    exact ((hG.differentiable (by norm_num) q).hasFDerivAt.comp q.1 hd).fderiv
  have h2 : ∀ q : E × ℝ, fderiv ℝ (fderiv ℝ (fun x => G (x, q.2))) q.1 =
      ((ContinuousLinearMap.compL ℝ E (E × ℝ) ℂ).flip inl).comp ((fderiv ℝ (fderiv ℝ G) q).comp inl) := fun q => by
    have hfun : fderiv ℝ (fun x => G (x, q.2)) =
        fun x => ((ContinuousLinearMap.compL ℝ E (E × ℝ) ℂ).flip inl) (fderiv ℝ G (x, q.2)) :=
      funext fun x => h1 (x, q.2)
    rw [hfun]
    have hd : HasFDerivAt (fun x : E => (x, q.2)) inl q.1 := by
      rw [hinl]; exact (hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1)
    exact (((ContinuousLinearMap.compL ℝ E (E × ℝ) ℂ).flip inl).hasFDerivAt.comp _
      (((hG.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) q).hasFDerivAt.comp q.1 hd)).fderiv
  refine ⟨hG.continuous, ?_, ?_⟩
  · simp_rw [h1]
    exact continuous_clm_comp₂ (hG.continuous_fderiv (by norm_num)) continuous_const
  · simp_rw [h2]
    exact continuous_clm_comp₂ continuous_const
      (continuous_clm_comp₂ ((hG.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)) continuous_const)

private theorem contDiff_two_scale_integral_joint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {H : E → ℝ} (hH_cd : ContDiff ℝ ∞ H) (w_θ : ℝ → ℝ) (hw : Continuous w_θ) :
    ContDiff ℝ 2 (fun q : E × ℝ => ∫ θ in (0 : ℝ)..1, w_θ θ * H ((θ * q.2) • q.1)) := by
  have : PseudoMetrizableSpace ((E × ℝ) →L[ℝ] ((E × ℝ) →L[ℝ] ℝ)) :=
    @PseudoEMetricSpace.pseudoMetrizableSpace ((E × ℝ) →L[ℝ] ((E × ℝ) →L[ℝ] ℝ))
      ContinuousLinearMap.toPseudoMetricSpace.toPseudoEMetricSpace
  let ψ_map : ℝ → (E × ℝ) → E := fun θ q => (θ * q.2) • q.1
  let Dψ : ℝ → (E × ℝ) → ((E × ℝ) →L[ℝ] E) := fun θ p =>
    (θ * p.2) • ContinuousLinearMap.fst ℝ E ℝ +
      (ContinuousLinearMap.snd ℝ E ℝ).smulRight (θ • p.1)
  let D2ψ_unit : (E × ℝ) →L[ℝ] ((E × ℝ) →L[ℝ] E) :=
    (ContinuousLinearMap.snd ℝ E ℝ).smulRight (ContinuousLinearMap.fst ℝ E ℝ) +
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (E × ℝ) E (ContinuousLinearMap.snd ℝ E ℝ)).comp
        (ContinuousLinearMap.fst ℝ E ℝ)
  have hψ_fd : ∀ θ (p : E × ℝ), HasFDerivAt (ψ_map θ) (Dψ θ p) p := fun θ p => by
    have hd1 : HasFDerivAt (fun x : E × ℝ => θ * x.2) (θ • ContinuousLinearMap.snd ℝ E ℝ) p :=
      hasFDerivAt_snd.const_mul θ
    refine (hd1.smul hasFDerivAt_fst).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro z; simp [Dψ, smul_smul, mul_comm]
  have hDψ_fd : ∀ θ (p : E × ℝ), HasFDerivAt (Dψ θ) (θ • D2ψ_unit) p := fun θ p => by
    have hd1 : HasFDerivAt (fun x : E × ℝ => (θ * x.2) • ContinuousLinearMap.fst ℝ E ℝ)
        ((θ • ContinuousLinearMap.snd ℝ E ℝ).smulRight (ContinuousLinearMap.fst ℝ E ℝ)) p :=
      (hasFDerivAt_snd.const_mul θ).smul_const (ContinuousLinearMap.fst ℝ E ℝ)
    have hd2 : HasFDerivAt (fun x : E × ℝ => (ContinuousLinearMap.snd ℝ E ℝ).smulRight (θ • x.1))
        ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (E × ℝ) E (ContinuousLinearMap.snd ℝ E ℝ)).comp
          (θ • ContinuousLinearMap.fst ℝ E ℝ)) p :=
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (E × ℝ) E (ContinuousLinearMap.snd ℝ E ℝ)).hasFDerivAt.comp p
        (hasFDerivAt_fst.const_smul θ)
    refine (hd1.add hd2).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro z; apply ContinuousLinearMap.ext; intro w
    change (θ * z.2) • w.1 + w.2 • (θ • z.1) = θ • (z.2 • w.1 + w.2 • z.1)
    rw [smul_add, smul_smul, smul_smul, smul_smul, mul_comm w.2 θ]
  let G1 : (E × ℝ) → ℝ → ((E × ℝ) →L[ℝ] ℝ) := fun p θ =>
    w_θ θ • (fderiv ℝ H (ψ_map θ p)).comp (Dψ θ p)
  let G2 : (E × ℝ) → ℝ → ((E × ℝ) →L[ℝ] ((E × ℝ) →L[ℝ] ℝ)) := fun p θ =>
    w_θ θ • ((ContinuousLinearMap.compL ℝ (E × ℝ) E ℝ (fderiv ℝ H (ψ_map θ p))).comp (θ • D2ψ_unit) +
      ((ContinuousLinearMap.compL ℝ (E × ℝ) E ℝ).flip (Dψ θ p)).comp
        ((fderiv ℝ (fderiv ℝ H) (ψ_map θ p)).comp (Dψ θ p)))
  have hG1_fd : ∀ θ (p : E × ℝ), HasFDerivAt (fun x => G1 x θ) (G2 p θ) p := fun θ p => by
    have h1 : HasFDerivAt (fun x => fderiv ℝ H (ψ_map θ x))
        ((fderiv ℝ (fderiv ℝ H) (ψ_map θ p)).comp (Dψ θ p)) p :=
      ((hH_cd.fderiv_right (m := ∞) (by simp)).differentiable (by simp) _).hasFDerivAt.comp p (hψ_fd θ p)
    exact (h1.clm_comp (hDψ_fd θ p)).const_smul (w_θ θ)
  have hc_ψ : Continuous (fun r : (E × ℝ) × ℝ => ψ_map r.2 r.1) :=
    (continuous_snd.mul (continuous_snd.comp continuous_fst)).smul (continuous_fst.comp continuous_fst)
  have hc_Dψ : Continuous (fun r : (E × ℝ) × ℝ => Dψ r.2 r.1) :=
    (continuous_clm_smul_R (continuous_snd.mul (continuous_snd.comp continuous_fst)) continuous_const).add
      ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (E × ℝ) E (ContinuousLinearMap.snd ℝ E ℝ)).continuous.comp
        (continuous_snd.smul (continuous_fst.comp continuous_fst)))
  have hc_D1H : Continuous (fun r : (E × ℝ) × ℝ => fderiv ℝ H (ψ_map r.2 r.1)) :=
    (hH_cd.continuous_fderiv (by simp)).comp hc_ψ
  have hc_D2H : Continuous (fun r : (E × ℝ) × ℝ => fderiv ℝ (fderiv ℝ H) (ψ_map r.2 r.1)) :=
    ((hH_cd.fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp)).comp hc_ψ
  have hG1_cont : Continuous (fun r : (E × ℝ) × ℝ => G1 r.1 r.2) :=
    continuous_clm_smul_R (hw.comp continuous_snd) (continuous_clm_comp₂ hc_D1H hc_Dψ)
  have hG2_cont : Continuous (fun r : (E × ℝ) × ℝ => G2 r.1 r.2) := by
    have hc_t1 : Continuous (fun r : (E × ℝ) × ℝ =>
        (ContinuousLinearMap.compL ℝ (E × ℝ) E ℝ (fderiv ℝ H (ψ_map r.2 r.1))).comp (r.2 • D2ψ_unit)) :=
      continuous_clm_comp₂ (continuous_clm_compL_left hc_D1H)
        (continuous_clm_smul_R continuous_snd continuous_const)
    have hc_t2 : Continuous (fun r : (E × ℝ) × ℝ =>
        ((ContinuousLinearMap.compL ℝ (E × ℝ) E ℝ).flip (Dψ r.2 r.1)).comp
          ((fderiv ℝ (fderiv ℝ H) (ψ_map r.2 r.1)).comp (Dψ r.2 r.1))) :=
      continuous_clm_comp₂ (continuous_clm_compL_flip hc_Dψ) (continuous_clm_comp₂ hc_D2H hc_Dψ)
    exact continuous_clm_smul_R (hw.comp continuous_snd) (continuous_clm_add hc_t1 hc_t2)
  have hF1 : ∀ q : E × ℝ, HasFDerivAt (fun p : E × ℝ => ∫ θ in (0 : ℝ)..1, w_θ θ * H (ψ_map θ p))
      (∫ θ in (0 : ℝ)..1, G1 q θ) q := fun q => by
    have heq1 : (fun p : E × ℝ => ∫ θ in (0 : ℝ)..1, w_θ θ * H (ψ_map θ p)) =
        fun p => ∫ θ in Ioc (0 : ℝ) 1, w_θ θ * H (ψ_map θ p) :=
      funext fun p => intervalIntegral.integral_of_le zero_le_one
    have heq2 : (∫ θ in (0 : ℝ)..1, G1 q θ) = ∫ θ in Ioc (0 : ℝ) 1, G1 q θ :=
      intervalIntegral.integral_of_le zero_le_one
    rw [heq1, heq2]
    obtain ⟨M, hM⟩ := ((isCompact_closedBall q 1).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
      hG1_cont.continuousOn
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le
      (μ := volume.restrict (Ioc (0 : ℝ) 1)) (s := ball q 1)
      (F := fun p θ => w_θ θ * H (ψ_map θ p)) (F' := G1) (x₀ := q) (bound := fun _ => max M 0)
      (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
      (Eventually.of_forall fun p => (hw.mul (hH_cd.continuous.comp
        ((continuous_id.mul continuous_const).smul continuous_const))).aestronglyMeasurable)
      ((hw.mul (hH_cd.continuous.comp
        ((continuous_id.mul continuous_const).smul continuous_const))).integrableOn_Ioc)
      ((hG1_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ p hp
        exact (hM (p, θ) ⟨ball_subset_closedBall hp, ⟨hθ.1.le, hθ.2⟩⟩).trans (le_max_left _ _))
      (integrableOn_const (by simp))
      (Eventually.of_forall fun θ p _ =>
        ((hH_cd.differentiable (by simp) _).hasFDerivAt.comp p (hψ_fd θ p)).const_mul (w_θ θ))
  have hF2 : ∀ q : E × ℝ, HasFDerivAt (fderiv ℝ (fun p : E × ℝ => ∫ θ in (0 : ℝ)..1, w_θ θ * H (ψ_map θ p)))
      (∫ θ in (0 : ℝ)..1, G2 q θ) q := fun q => by
    have hfun1 : fderiv ℝ (fun p : E × ℝ => ∫ θ in (0 : ℝ)..1, w_θ θ * H (ψ_map θ p)) =
        fun p => ∫ θ in Ioc (0 : ℝ) 1, G1 p θ :=
      funext fun p => (hF1 p).fderiv.trans (intervalIntegral.integral_of_le zero_le_one)
    have heq2 : (∫ θ in (0 : ℝ)..1, G2 q θ) = ∫ θ in Ioc (0 : ℝ) 1, G2 q θ :=
      intervalIntegral.integral_of_le zero_le_one
    rw [hfun1, heq2]
    obtain ⟨M, hM⟩ := ((isCompact_closedBall q 1).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
      (continuous_clm_norm hG2_cont).continuousOn
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le
      (μ := volume.restrict (Ioc (0 : ℝ) 1)) (s := ball q 1)
      (F := G1) (F' := G2) (x₀ := q) (bound := fun _ => max M 0)
      (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
      (Eventually.of_forall fun p => (hG1_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ((hG1_cont.comp (continuous_const.prodMk continuous_id)).integrableOn_Ioc)
      ((hG2_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ p hp
        have hb := hM (p, θ) ⟨ball_subset_closedBall hp, ⟨hθ.1.le, hθ.2⟩⟩
        rw [Real.norm_of_nonneg (ContinuousLinearMap.opNorm_nonneg (G2 p θ))] at hb
        exact hb.trans (le_max_left _ _))
      (integrableOn_const (by simp))
      (Eventually.of_forall fun θ p _ => hG1_fd θ p)
  rw [contDiff_two_iff_fderiv]
  refine ⟨fun q => (hF1 q).differentiableAt, fun q => (hF2 q).differentiableAt, ?_⟩
  have hfun2 : fderiv ℝ (fderiv ℝ (fun p : E × ℝ => ∫ θ in (0 : ℝ)..1, w_θ θ * H (ψ_map θ p))) =
      fun q => ∫ θ in Ioc (0 : ℝ) 1, G2 q θ :=
    funext fun q => (hF2 q).fderiv.trans (intervalIntegral.integral_of_le zero_le_one)
  rw [hfun2]
  exact continuous_iff_continuousAt.mpr fun q => by
    obtain ⟨M, hM⟩ := ((isCompact_closedBall q 1).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
      (continuous_clm_norm hG2_cont).continuousOn
    exact continuousAt_of_dominated (bound := fun _ => max M 0)
      (Eventually.of_forall fun p => (hG2_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Filter.Eventually.mono (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) fun p hp => by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
        have hb := hM (p, θ) ⟨ball_subset_closedBall hp, ⟨hθ.1.le, hθ.2⟩⟩
        rw [Real.norm_of_nonneg (ContinuousLinearMap.opNorm_nonneg (G2 p θ))] at hb
        exact hb.trans (le_max_left _ _))
      (integrableOn_const (by simp))
      (Eventually.of_forall fun θ => hG2_cont.continuousAt.comp (continuousAt_id.prodMk continuousAt_const))

private theorem contDiff_two_scaled_integral_joint (m : ℕ) {g : V n → ℝ} (hg : ContDiff ℝ ∞ g)
    (w_θ : ℝ → ℝ) (hw : Continuous w_θ) :
    ContDiff ℝ 2 (fun q : V n × ℝ =>
      ∫ θ in (0 : ℝ)..1, w_θ θ * iteratedFDeriv ℝ m g ((θ * q.2) • q.1) (fun _ => q.1)) := by
  have heq : (fun q : V n × ℝ => ∫ θ in (0 : ℝ)..1, w_θ θ * iteratedFDeriv ℝ m g ((θ * q.2) • q.1) (fun _ => q.1)) =
      fun q => ∑ α : Fin m → Fin n, (∏ r : Fin m, q.1 (α r)) *
        ∫ θ in (0 : ℝ)..1, w_θ θ * iteratedFDeriv ℝ m g ((θ * q.2) • q.1) (fun r => axis (α r)) := by
    ext ⟨v, u⟩
    have hpt : ∀ θ : ℝ, w_θ θ * iteratedFDeriv ℝ m g ((θ * u) • v) (fun _ => v) =
        ∑ α : Fin m → Fin n, (∏ r : Fin m, v (α r)) *
          (w_θ θ * iteratedFDeriv ℝ m g ((θ * u) • v) (fun r => axis (α r))) := fun θ => by
      rw [multilinear_apply_const_eq_sum (iteratedFDeriv ℝ m g ((θ * u) • v)) v, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => by ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_finsetSum fun α _ => by
      have hc : Continuous (fun θ : ℝ => (∏ r : Fin m, v (α r)) *
          (w_θ θ * iteratedFDeriv ℝ m g ((θ * u) • v) (fun r => axis (α r)))) :=
        continuous_const.mul (hw.mul ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => V n) ℝ (fun r => axis (α r))).continuous.comp
          ((hg.continuous_iteratedFDeriv (m := m) (by simp)).comp
            ((continuous_id.mul continuous_const).smul continuous_const))))
      exact hc.intervalIntegrable 0 1]
    exact Finset.sum_congr rfl fun α _ => intervalIntegral.integral_const_mul _ _
  rw [heq]
  refine ContDiff.sum fun α _ => ?_
  have hmono_cd : ContDiff ℝ 2 (fun q : V n × ℝ => ∏ r : Fin m, q.1 (α r)) := by
    have : ∀ s : Finset (Fin m), ContDiff ℝ 2 (fun q : V n × ℝ => ∏ r ∈ s, q.1 (α r)) := by
      intro s; induction s using Finset.induction_on with
      | empty => simpa using (contDiff_const : ContDiff ℝ 2 fun _ : V n × ℝ => (1 : ℝ))
      | @insert r s hr ih =>
        have h1 : (fun q : V n × ℝ => ∏ j ∈ insert r s, q.1 (α j)) =
            fun q => q.1 (α r) * ∏ j ∈ s, q.1 (α j) := funext fun q => Finset.prod_insert hr
        exact h1 ▸ ((EuclideanSpace.proj (α r) : V n →L[ℝ] ℝ).contDiff.comp contDiff_fst).mul ih
    exact this Finset.univ
  have hH_cd : ContDiff ℝ ∞ (fun x : V n => iteratedFDeriv ℝ m g x (fun r => axis (α r))) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => V n) ℝ (fun r => axis (α r))).contDiff.comp
      (hg.iteratedFDeriv_right (by simp))
  exact hmono_cd.mul (contDiff_two_scale_integral_joint hH_cd w_θ hw)

private theorem contDiff_two_freeEvol_joint (H : 𝓢(V (n + 1), ℂ)) :
    ContDiff ℝ 2 (fun r : V (n + 1) × ℝ => freeEvol r.2 H r.1) := by
  have : PseudoMetrizableSpace ((V (n + 1) × ℝ) →L[ℝ] ((V (n + 1) × ℝ) →L[ℝ] ℂ)) :=
    @PseudoEMetricSpace.pseudoMetrizableSpace ((V (n + 1) × ℝ) →L[ℝ] ((V (n + 1) × ℝ) →L[ℝ] ℂ))
      ContinuousLinearMap.toPseudoMetricSpace.toPseudoEMetricSpace
  let K0 : (V (n + 1) × ℝ) → V (n + 1) → ℂ := fun r ξ =>
    Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ r.1 : ℝ) : ℂ)) * (freePhase r.2 ξ * 𝓕 H ξ)
  have hval : ∀ r : V (n + 1) × ℝ, freeEvol r.2 H r.1 = ∫ ξ : V (n + 1), K0 r ξ := fun r => by
    rw [freeEvol_apply, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only [K0]
    rw [SchwartzMap.smulLeftCLM_apply_apply (freePhase_hasTemperateGrowth r.2), smul_eq_mul,
      Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    congr 2; push_cast; rw [real_inner_comm]; ring
  rw [funext hval]
  let Lξ : V (n + 1) → ((V (n + 1) × ℝ) →L[ℝ] ℂ) := fun ξ =>
    (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) •
      (Complex.ofRealCLM.comp ((innerSL ℝ ξ).comp (ContinuousLinearMap.fst ℝ (V (n + 1)) ℝ))) +
    ((-4 * Real.pi ^ 2 * Complex.I * (‖ξ‖ ^ 2 : ℂ)) •
      (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ (V (n + 1)) ℝ)))
  have hLξ_norm : ∀ ξ : V (n + 1), ‖Lξ ξ‖ ≤ 2 * Real.pi * ‖ξ‖ + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := fun ξ => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
    change ‖(Complex.I * ((2 * Real.pi : ℝ) : ℂ)) * ((inner ℝ ξ z.1 : ℝ) : ℂ) +
      (-4 * (Real.pi : ℂ) ^ 2 * Complex.I * (‖ξ‖ ^ 2 : ℂ)) * (z.2 : ℂ)‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖(Complex.I * ((2 * Real.pi : ℝ) : ℂ)) * ((inner ℝ ξ z.1 : ℝ) : ℂ)‖ ≤ 2 * Real.pi * ‖ξ‖ * ‖z‖ := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi), Real.norm_eq_abs]
      have hcs := (abs_real_inner_le_norm ξ z.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le z) (norm_nonneg ξ))
      nlinarith [Real.pi_pos]
    have h2 : ‖(-4 * (Real.pi : ℂ) ^ 2 * Complex.I * (‖ξ‖ ^ 2 : ℂ)) * (z.2 : ℂ)‖ ≤ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * ‖z‖ := by
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, show ‖(4 : ℂ)‖ = 4 by norm_num,
        norm_pow, Complex.norm_real, Complex.norm_I, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg (norm_nonneg ξ), mul_one]
      have hzs : ‖z.2‖ ≤ ‖z‖ := norm_snd_le z
      exact mul_le_mul_of_nonneg_left hzs (by positivity)
    linarith
  have hK0_d : ∀ (ξ : V (n + 1)) (r : V (n + 1) × ℝ), HasFDerivAt (fun x => K0 x ξ) (K0 r ξ • Lξ ξ) r := fun ξ r => by
    have harg : ∀ x : V (n + 1) × ℝ, K0 x ξ = Complex.exp (Lξ ξ x) * 𝓕 H ξ := fun x => by
      dsimp only [K0, freePhase, Lξ]
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      change Complex.I * ((2 * Real.pi * inner ℝ ξ x.1 : ℝ) : ℂ) +
          Complex.I * ((-(4 * Real.pi ^ 2 * x.2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) =
        (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) * ((inner ℝ ξ x.1 : ℝ) : ℂ) +
          (-4 * (Real.pi : ℂ) ^ 2 * Complex.I * (‖ξ‖ ^ 2 : ℂ)) * (x.2 : ℂ)
      push_cast; ring
    rw [funext harg]
    have hexp := ((Complex.hasDerivAt_exp (Lξ ξ r)).hasFDerivAt.restrictScalars ℝ).comp r (Lξ ξ).hasFDerivAt
    have h1 := hexp.mul_const (𝓕 H ξ)
    refine h1.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro z
    rw [harg r]
    simp only [clm_smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    ring
  have hK1_d : ∀ (ξ : V (n + 1)) (r : V (n + 1) × ℝ),
      HasFDerivAt (fun x => K0 x ξ • Lξ ξ) ((K0 r ξ • Lξ ξ).smulRight (Lξ ξ)) r := fun ξ r =>
    (hK0_d ξ r).smul_const (Lξ ξ)
  have hK0_norm : ∀ (r : V (n + 1) × ℝ) (ξ : V (n + 1)), ‖K0 r ξ‖ = ‖𝓕 H ξ‖ := fun r ξ => by
    dsimp only [K0]
    rw [norm_mul, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul, norm_freePhase, one_mul]
  have hdom1 : Integrable (fun ξ : V (n + 1) => (2 * Real.pi * ‖ξ‖ + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * ‖𝓕 H ξ‖) volume := by
    have heq : (fun ξ : V (n + 1) => (2 * Real.pi * ‖ξ‖ + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * ‖𝓕 H ξ‖) =
        fun ξ => 2 * Real.pi * (‖ξ‖ ^ 1 * ‖𝓕 H ξ‖) + 4 * Real.pi ^ 2 * (‖ξ‖ ^ 2 * ‖𝓕 H ξ‖) := by
      ext ξ; ring
    rw [heq]
    exact (((𝓕 H).integrable_pow_mul volume 1).const_mul _).add (((𝓕 H).integrable_pow_mul volume 2).const_mul _)
  have hdom2 : Integrable (fun ξ : V (n + 1) => (2 * Real.pi * ‖ξ‖ + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ 2 * ‖𝓕 H ξ‖) volume := by
    have heq : (fun ξ : V (n + 1) => (2 * Real.pi * ‖ξ‖ + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ 2 * ‖𝓕 H ξ‖) =
        fun ξ => 4 * Real.pi ^ 2 * (‖ξ‖ ^ 2 * ‖𝓕 H ξ‖) + 16 * Real.pi ^ 3 * (‖ξ‖ ^ 3 * ‖𝓕 H ξ‖) +
          16 * Real.pi ^ 4 * (‖ξ‖ ^ 4 * ‖𝓕 H ξ‖) := by
      ext ξ; ring
    rw [heq]
    exact ((((𝓕 H).integrable_pow_mul volume 2).const_mul _).add
      (((𝓕 H).integrable_pow_mul volume 3).const_mul _)).add
      (((𝓕 H).integrable_pow_mul volume 4).const_mul _)
  have hLξ_cont : Continuous Lξ := by
    have hc1 : Continuous (fun ξ : V (n + 1) =>
        Complex.ofRealCLM.comp ((innerSL ℝ ξ).comp (ContinuousLinearMap.fst ℝ (V (n + 1)) ℝ))) :=
      continuous_clm_comp₂ continuous_const (continuous_clm_comp₂ (innerSL ℝ).continuous continuous_const)
    have hc2 : Continuous (fun ξ : V (n + 1) => (-4 * (Real.pi : ℂ) ^ 2 * Complex.I * (‖ξ‖ ^ 2 : ℂ))) :=
      continuous_const.mul ((Complex.ofRealCLM.continuous.comp continuous_norm).pow 2)
    exact (continuous_clm_smul_C continuous_const hc1).add (continuous_clm_smul_C hc2 continuous_const)
  have hK1_cont : ∀ x : V (n + 1) × ℝ, Continuous (fun ξ => K0 x ξ • Lξ ξ) := fun x =>
    continuous_clm_smul_C (by unfold K0 freePhase; fun_prop) hLξ_cont
  have hK2_cont : ∀ x : V (n + 1) × ℝ, Continuous (fun ξ => (K0 x ξ • Lξ ξ).smulRight (Lξ ξ)) := fun x =>
    continuous_clm_smulRight_C (hK1_cont x) hLξ_cont
  have hK2_pt_cont : ∀ ξ : V (n + 1), Continuous (fun x => (K0 x ξ • Lξ ξ).smulRight (Lξ ξ)) := fun ξ =>
    continuous_clm_smulRight_C
      (continuous_clm_smul_C (by unfold K0 freePhase; fun_prop) continuous_const)
      continuous_const
  have hK2_norm : ∀ (x : V (n + 1) × ℝ) (ξ : V (n + 1)),
      ‖(K0 x ξ • Lξ ξ).smulRight (Lξ ξ)‖ ≤ (2 * Real.pi * ‖ξ‖ + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ 2 * ‖𝓕 H ξ‖ := fun x ξ => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    change ‖(K0 x ξ * Lξ ξ z) * Lξ ξ w‖ ≤ _
    rw [norm_mul, norm_mul, hK0_norm]
    have h1 := ((Lξ ξ).le_opNorm z).trans (mul_le_mul_of_nonneg_right (hLξ_norm ξ) (norm_nonneg z))
    have h2 := ((Lξ ξ).le_opNorm w).trans (mul_le_mul_of_nonneg_right (hLξ_norm ξ) (norm_nonneg w))
    exact (mul_le_mul (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) h2 (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hfd1 : ∀ r : V (n + 1) × ℝ, HasFDerivAt (fun x => ∫ ξ, K0 x ξ) (∫ ξ, K0 r ξ • Lξ ξ) r := fun r =>
    hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ) (x₀ := r)
      (F := K0) (F' := fun x ξ => K0 x ξ • Lξ ξ)
      (bound := fun ξ => (2 * Real.pi * ‖ξ‖ + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * ‖𝓕 H ξ‖)
      univ_mem
      (Eventually.of_forall fun x => (by unfold K0 freePhase; fun_prop : Continuous (K0 x)).aestronglyMeasurable)
      ((𝓕 H).integrable.norm.mono' (by unfold K0 freePhase; fun_prop : Continuous (K0 r)).aestronglyMeasurable
        (Eventually.of_forall fun ξ => (hK0_norm r ξ).le))
      (hK1_cont r).aestronglyMeasurable
      (Eventually.of_forall fun ξ x _ => by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
        change ‖K0 x ξ * Lξ ξ z‖ ≤ _
        rw [norm_mul, hK0_norm]
        have h1 := ((Lξ ξ).le_opNorm z).trans (mul_le_mul_of_nonneg_right (hLξ_norm ξ) (norm_nonneg z))
        exact (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans_eq (by ring))
      hdom1 (Eventually.of_forall fun ξ x _ => hK0_d ξ x)
  have hfd2 : ∀ r : V (n + 1) × ℝ, HasFDerivAt (fderiv ℝ (fun x => ∫ ξ, K0 x ξ))
      (∫ ξ, (K0 r ξ • Lξ ξ).smulRight (Lξ ξ)) r := fun r => by
    rw [show fderiv ℝ (fun x => ∫ ξ, K0 x ξ) = fun x => ∫ ξ, K0 x ξ • Lξ ξ from funext fun x => (hfd1 x).fderiv]
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ) (x₀ := r)
      (F := fun x ξ => K0 x ξ • Lξ ξ) (F' := fun x ξ => (K0 x ξ • Lξ ξ).smulRight (Lξ ξ))
      (bound := fun ξ => (2 * Real.pi * ‖ξ‖ + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ 2 * ‖𝓕 H ξ‖)
      univ_mem
      (Eventually.of_forall fun x => (hK1_cont x).aestronglyMeasurable)
      (hdom1.mono' (hK1_cont r).aestronglyMeasurable
        (Eventually.of_forall fun ξ => by
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
          change ‖K0 r ξ * Lξ ξ z‖ ≤ _
          rw [norm_mul, hK0_norm]
          have h1 := ((Lξ ξ).le_opNorm z).trans (mul_le_mul_of_nonneg_right (hLξ_norm ξ) (norm_nonneg z))
          exact (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans_eq (by ring)))
      (hK2_cont r).aestronglyMeasurable
      (Eventually.of_forall fun ξ x _ => hK2_norm x ξ)
      hdom2 (Eventually.of_forall fun ξ x _ => hK1_d ξ x)
  rw [contDiff_two_iff_fderiv]
  refine ⟨fun r => (hfd1 r).differentiableAt, fun r => (hfd2 r).differentiableAt, ?_⟩
  rw [show fderiv ℝ (fderiv ℝ (fun x => ∫ ξ, K0 x ξ)) = fun r => ∫ ξ, (K0 r ξ • Lξ ξ).smulRight (Lξ ξ) from
    funext fun r => (hfd2 r).fderiv]
  exact continuous_iff_continuousAt.mpr fun r =>
    continuousAt_of_dominated
      (Eventually.of_forall fun x => (hK2_cont x).aestronglyMeasurable)
      (Eventually.of_forall fun x => Eventually.of_forall fun ξ => hK2_norm x ξ)
      hdom2
      (Eventually.of_forall fun ξ => (hK2_pt_cont ξ).continuousAt)

private theorem contDiff_two_evalExpr_joint {φ : V n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (p : V (n + 1)) (E : SymExpr n) (F : 𝓢(V (n + 1), ℂ)) (t : ℝ) :
    ContDiff ℝ 2 (fun q : V n × ℝ => evalExpr φ p E F q.2 q.1 t) := by
  have hcoeff_cd : ∀ g : SymCoeff n, ContDiff ℝ 2 (fun q : V n × ℝ => evalCoeff φ g q.2 q.1 t) := by
    intro g
    induction g with
    | const _ => exact contDiff_const
    | varU => exact Complex.ofRealCLM.contDiff.comp contDiff_snd
    | varW => exact contDiff_const
    | phiD k =>
      exact Complex.ofRealCLM.contDiff.comp (contDiff_two_scaled_integral_joint (k + 2) hφ (fun θ => (1 - θ) * θ ^ k)
        ((continuous_const.sub continuous_id).mul (continuous_id.pow k)))
    | gradPhiD k j =>
      exact Complex.ofRealCLM.contDiff.comp (contDiff_two_scaled_integral_joint (k + 1) (contDiff_gradient_coord hφ j)
        (fun θ => θ ^ k) (continuous_id.pow k))
    | add _ _ iha ihb => exact iha.add ihb
    | mul _ _ iha ihb => exact iha.mul ihb
  have hphi0_cd : ContDiff ℝ 2 (fun q : V n × ℝ => phiScaled φ q.2 q.1) :=
    contDiff_two_scaled_integral_joint 2 hφ (fun θ => (1 - θ) * θ ^ 0) ((continuous_const.sub continuous_id).mul (continuous_id.pow 0))
  have hZ_joint_cd : ContDiff ℝ 2 (fun q : V n × ℝ => Zpu φ p q.2 q.1 t) := by
    have heq : (fun q : V n × ℝ => Zpu φ p q.2 q.1 t) =
        fun q => insertLastCLM n (q.1, q.2 * phiScaled φ q.2 q.1) - (2 * t) • p := rfl
    rw [heq]
    exact ((insertLastCLM n).contDiff.comp
      (contDiff_fst.prodMk (contDiff_snd.mul hphi0_cd))).sub contDiff_const
  have hph_cd : ContDiff ℝ 2 (fun q : V n × ℝ => Complex.exp (Complex.I * ((p (Fin.last n) * phiScaled φ q.2 q.1 : ℝ) : ℂ))) :=
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hphi0_cd))).cexp
  have hlist_cd : ∀ L : SymExpr n,
      ContDiff ℝ 2 (fun q : V n × ℝ => (L.map fun s => evalCoeff φ s.1 q.2 q.1 t *
        freeEvol (q.2 * t) (evalDiffOp s.2 F) (Zpu φ p q.2 q.1 t)).sum) := by
    intro L
    induction L with
    | nil => exact contDiff_const
    | cons s ss ihs =>
      simp only [List.map_cons, List.sum_cons]
      have hmap : ContDiff ℝ 2 (fun q : V n × ℝ => (Zpu φ p q.2 q.1 t, q.2 * t)) :=
        hZ_joint_cd.prodMk (contDiff_snd.mul (contDiff_const (c := t)))
      have hf_cd : ContDiff ℝ 2 (fun q : V n × ℝ => freeEvol (q.2 * t) (evalDiffOp s.2 F) (Zpu φ p q.2 q.1 t)) := by
        change ContDiff ℝ 2 ((fun r : V (n + 1) × ℝ => freeEvol r.2 (evalDiffOp s.2 F) r.1) ∘
          fun q : V n × ℝ => (Zpu φ p q.2 q.1 t, q.2 * t))
        exact (contDiff_two_freeEvol_joint (evalDiffOp s.2 F)).comp hmap
      exact ((hcoeff_cd s.1).mul hf_cd).add ihs
  exact hph_cd.mul (hlist_cd E)

private theorem continuous_evalExpr_rs {φ : V n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (p : V (n + 1)) (E : SymExpr n) (H : 𝓢(V (n + 1), ℂ)) (δ : ℝ) (v : V n) :
    Continuous (fun q : ℝ × ℝ => evalExpr φ p E H (q.2 * δ) v q.1) := by
  have hphi_s : ∀ k, Continuous (fun s : ℝ => phiScaledDeriv φ k (s * δ) v) := fun k =>
    continuous_iff_continuousAt.mpr fun s => by
      simpa [Function.comp_def] using
        ((hasDerivAt_phiScaledDeriv hφ k (s * δ) v).comp s ((hasDerivAt_id' s).mul_const δ)).continuousAt
  have hgrad_s : ∀ k l, Continuous (fun s : ℝ => gradPhiScaledDeriv φ k (s * δ) v l) := fun k l =>
    continuous_iff_continuousAt.mpr fun s => by
      simpa [Function.comp_def] using
        ((hasDerivAt_gradPhiScaledDeriv hφ k (s * δ) v l).comp s ((hasDerivAt_id' s).mul_const δ)).continuousAt
  have hcoeff_c : ∀ g : SymCoeff n, Continuous (fun q : ℝ × ℝ => evalCoeff φ g (q.2 * δ) v q.1) := by
    intro g; induction g with
    | const _ => exact continuous_const
    | varU => exact Complex.ofRealCLM.continuous.comp (continuous_snd.mul continuous_const)
    | varW => exact Complex.ofRealCLM.continuous.comp continuous_fst
    | phiD k => exact Complex.ofRealCLM.continuous.comp ((hphi_s k).comp continuous_snd)
    | gradPhiD k l => exact Complex.ofRealCLM.continuous.comp ((hgrad_s k l).comp continuous_snd)
    | add _ _ iha ihb => exact iha.add ihb
    | mul _ _ iha ihb => exact iha.mul ihb
  have hZ_c : Continuous (fun q : ℝ × ℝ => Zpu φ p (q.2 * δ) v q.1) := by
    have heq : (fun q : ℝ × ℝ => Zpu φ p (q.2 * δ) v q.1) =
        fun q => insertLastCLM n (v, (q.2 * δ) * phiScaled φ (q.2 * δ) v) - (2 * q.1) • p := rfl
    rw [heq]
    exact ((insertLastCLM n).continuous.comp (continuous_const.prodMk
      ((continuous_snd.mul continuous_const).mul ((hphi_s 0).comp continuous_snd)))).sub
      ((continuous_const.mul continuous_fst).smul continuous_const)
  have hfe_c : ∀ G : 𝓢(V (n + 1), ℂ),
      Continuous (fun q : ℝ × ℝ => freeEvol ((q.2 * δ) * q.1) G (Zpu φ p (q.2 * δ) v q.1)) := fun G => by
    have hmap : Continuous (fun q : ℝ × ℝ => (Zpu φ p (q.2 * δ) v q.1, (q.2 * δ) * q.1)) :=
      hZ_c.prodMk ((continuous_snd.mul continuous_const).mul continuous_fst)
    change Continuous ((fun r : V (n + 1) × ℝ => freeEvol r.2 G r.1) ∘
      fun q : ℝ × ℝ => (Zpu φ p (q.2 * δ) v q.1, (q.2 * δ) * q.1))
    exact (contDiff_two_freeEvol_joint G).continuous.comp hmap
  have hph_c : Continuous (fun q : ℝ × ℝ => Complex.exp (Complex.I * ((p (Fin.last n) * phiScaled φ (q.2 * δ) v : ℝ) : ℂ))) :=
    (continuous_const.mul (Complex.ofRealCLM.continuous.comp (continuous_const.mul ((hphi_s 0).comp continuous_snd)))).cexp
  have hlist_c : ∀ L : SymExpr n, Continuous (fun q : ℝ × ℝ =>
      (L.map fun s => evalCoeff φ s.1 (q.2 * δ) v q.1 * freeEvol ((q.2 * δ) * q.1) (evalDiffOp s.2 H) (Zpu φ p (q.2 * δ) v q.1)).sum) := by
    intro L; induction L with
    | nil => exact continuous_const
    | cons s ss ihs => simp only [List.map_cons, List.sum_cons]; exact ((hcoeff_c s.1).mul (hfe_c _)).add ihs
  exact hph_c.mul (hlist_c E)

private theorem deriv_localMismatch_eq_integral_remainder {φ : V n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {p_minus : V (n + 1)} (hp_ne : p_minus (Fin.last n) ≠ 0) (w : Wall) (K : ℕ)
    (F_minus : Fin (K + 1) → 𝓢(V (n + 1), ℂ)) (δ : ℝ) (v : V n) (t : ℝ) :
    let p_plus := reflectLast n p_minus
    let F_plus := reflectProfiles φ p_minus w K F_minus
    deriv (fun s : ℝ => localMismatch φ p_minus w K F_minus δ v s) t =
      (δ : ℂ) ^ (K + 1) * ∑ j : Fin (K + 1),
        ((1 / (Nat.factorial (K - j.1) : ℝ) : ℝ) : ℂ) *
          ∫ s in (0 : ℝ)..1, (((1 - s) ^ (K - j.1) : ℝ) : ℂ) *
            (evalExpr φ p_minus (diffW_expr p_minus ((diffU_expr (p_minus (Fin.last n)))^[K - j.1 + 1] (initExpr w p_minus)))
                (F_minus j) (s * δ) v t +
              evalExpr φ p_plus (diffW_expr p_plus ((diffU_expr (p_plus (Fin.last n)))^[K - j.1 + 1] (initExpr w p_plus)))
                (F_plus j) (s * δ) v t) := by
  intro p_plus F_plus
  have hfun : (fun r : ℝ => localMismatch φ p_minus w K F_minus δ v r) =
      fun r => (δ : ℂ) ^ (K + 1) * ∑ j : Fin (K + 1),
        ((1 / (Nat.factorial (K - j.1) : ℝ) : ℝ) : ℂ) *
          ∫ s in (0 : ℝ)..1, (((1 - s) ^ (K - j.1) : ℝ) : ℂ) *
            (evalExpr φ p_minus ((diffU_expr (p_minus (Fin.last n)))^[K - j.1 + 1] (initExpr w p_minus))
                (F_minus j) (s * δ) v r +
              evalExpr φ p_plus ((diffU_expr (p_plus (Fin.last n)))^[K - j.1 + 1] (initExpr w p_plus))
                (F_plus j) (s * δ) v r) :=
    funext fun r => localMismatch_eq_integral_remainder hφ hp_ne w K F_minus δ v r
  rw [hfun]
  have hterm_dt : ∀ j : Fin (K + 1),
      HasDerivAt (fun r : ℝ => ∫ s in (0 : ℝ)..1, (((1 - s) ^ (K - j.1) : ℝ) : ℂ) *
          (evalExpr φ p_minus ((diffU_expr (p_minus (Fin.last n)))^[K - j.1 + 1] (initExpr w p_minus))
              (F_minus j) (s * δ) v r +
            evalExpr φ p_plus ((diffU_expr (p_plus (Fin.last n)))^[K - j.1 + 1] (initExpr w p_plus))
              (F_plus j) (s * δ) v r))
        (∫ s in (0 : ℝ)..1, (((1 - s) ^ (K - j.1) : ℝ) : ℂ) *
          (evalExpr φ p_minus (diffW_expr p_minus ((diffU_expr (p_minus (Fin.last n)))^[K - j.1 + 1] (initExpr w p_minus)))
              (F_minus j) (s * δ) v t +
            evalExpr φ p_plus (diffW_expr p_plus ((diffU_expr (p_plus (Fin.last n)))^[K - j.1 + 1] (initExpr w p_plus)))
              (F_plus j) (s * δ) v t)) t := fun j => by
    let Em := (diffU_expr (p_minus (Fin.last n)))^[K - j.1 + 1] (initExpr w p_minus)
    let Ep := (diffU_expr (p_plus (Fin.last n)))^[K - j.1 + 1] (initExpr w p_plus)
    let Fm : ℝ → ℝ → ℂ := fun r s => (((1 - s) ^ (K - j.1) : ℝ) : ℂ) *
      (evalExpr φ p_minus Em (F_minus j) (s * δ) v r + evalExpr φ p_plus Ep (F_plus j) (s * δ) v r)
    let Fm' : ℝ → ℝ → ℂ := fun r s => (((1 - s) ^ (K - j.1) : ℝ) : ℂ) *
      (evalExpr φ p_minus (diffW_expr p_minus Em) (F_minus j) (s * δ) v r +
        evalExpr φ p_plus (diffW_expr p_plus Ep) (F_plus j) (s * δ) v r)
    have hFm_cont : Continuous (fun q : ℝ × ℝ => Fm q.1 q.2) :=
      (Complex.ofRealCLM.continuous.comp ((continuous_const.sub continuous_snd).pow (K - j.1))).mul
        ((continuous_evalExpr_rs hφ p_minus Em (F_minus j) δ v).add (continuous_evalExpr_rs hφ p_plus Ep (F_plus j) δ v))
    have hFm'_cont : Continuous (fun q : ℝ × ℝ => Fm' q.1 q.2) :=
      (Complex.ofRealCLM.continuous.comp ((continuous_const.sub continuous_snd).pow (K - j.1))).mul
        ((continuous_evalExpr_rs hφ p_minus (diffW_expr p_minus Em) (F_minus j) δ v).add
          (continuous_evalExpr_rs hφ p_plus (diffW_expr p_plus Ep) (F_plus j) δ v))
    obtain ⟨M, hM⟩ := ((isCompact_Icc (a := t - 1) (b := t + 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
      hFm'_cont.continuousOn
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := Ioo (t - 1) (t + 1)) (F := Fm) (F' := Fm') (x₀ := t) (a := (0 : ℝ)) (b := 1)
      (bound := fun _ => max M 0)
      (Ioo_mem_nhds (by linarith) (by linarith))
      (Eventually.of_forall fun r => (hFm_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ((hFm_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
      ((hFm'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun s hs r hr => by
        rw [uIoc_of_le zero_le_one] at hs
        exact (hM (r, s) ⟨⟨hr.1.le, hr.2.le⟩, ⟨hs.1.le, hs.2⟩⟩).trans (le_max_left _ _))
      intervalIntegrable_const
      (Eventually.of_forall fun s _ r _ =>
        ((hasDerivAt_w_evalExpr φ p_minus Em (F_minus j) (s * δ) v r).add
          (hasDerivAt_w_evalExpr φ p_plus Ep (F_plus j) (s * δ) v r)).const_mul _)).2
  have hsum_dt := (HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    (hterm_dt j).const_mul ((1 / (Nat.factorial (K - j.1) : ℝ) : ℝ) : ℂ)).const_mul ((δ : ℂ) ^ (K + 1))
  exact hsum_dt.deriv

/-- **Main Section 11.1–11.2 Local Reflection Remainder Bound (`C^1_t C^2_v`)**:
for fixed `(n, B, w, K)`, there exist universal `C_rem ≥ 1`, `P_rem`, `m_rem` such that
inside the reflection core (`δ * |t| ≤ b_*`, `100 B 2 b_* ≤ α / 4`), BOTH `localMismatch` AND
its `t`-derivative `∂_t (localMismatch)` satisfy `C^2_v` bounds
`≤ C_rem * (1 / α)^P_rem * δ^(K + 1) * gradedNorm K m_rem (stepLoss w K) F_minus`! -/
theorem exists_localMismatch_C1t_C2v_bound (B : ℕ → ℝ) (hB_nn : ∀ m, 0 ≤ B m)
    (w : Wall) (K : ℕ) :
    ∃ (C_rem : ℝ) (P_rem m_rem : ℕ), 1 ≤ C_rem ∧
      ∀ {φ : V n → ℝ}, ContDiff ℝ ∞ φ → (∀ m x, ‖iteratedFDeriv ℝ m φ x‖ ≤ B m) →
      ∀ {p_minus : V (n + 1)} {α δ b_star t : ℝ},
        ‖p_minus‖ ≤ 2 → 0 < α → α ≤ 1 → α / 2 ≤ |p_minus (Fin.last n)| →
        0 ≤ δ → δ ≤ 1 → 0 ≤ b_star → b_star ≤ 1 → 100 * B 2 * b_star ≤ α / 4 →
        δ * |t| ≤ b_star →
      ∀ (F_minus : Fin (K + 1) → 𝓢(V (n + 1), ℂ)),
        ContDiff ℝ 2 (fun v : V n => localMismatch φ p_minus w K F_minus δ v t) ∧
        (∀ v : V n, HasDerivAt (fun s : ℝ => localMismatch φ p_minus w K F_minus δ v s)
          (deriv (fun s : ℝ => localMismatch φ p_minus w K F_minus δ v s) t) t) ∧
        ContDiff ℝ 2 (fun v : V n => deriv (fun s : ℝ => localMismatch φ p_minus w K F_minus δ v s) t) ∧
        (∀ r ≤ 2, ∀ v : V n,
          ‖iteratedFDeriv ℝ r (fun x : V n => localMismatch φ p_minus w K F_minus δ x t) v‖ ≤
            C_rem * (1 / α) ^ P_rem * δ ^ (K + 1) * gradedNorm K m_rem (stepLoss (n := n) w K) F_minus ∧
          ‖iteratedFDeriv ℝ r (fun x : V n => deriv (fun s : ℝ => localMismatch φ p_minus w K F_minus δ x s) t) v‖ ≤
            C_rem * (1 / α) ^ P_rem * δ ^ (K + 1) * gradedNorm K m_rem (stepLoss (n := n) w K) F_minus) := by
  let shapeU : Fin (K + 1) → SymExpr n := fun j =>
    (diffU_expr (n := n) 0)^[K - j.1 + 1] (initExpr w 0)
  let shapeUW : Fin (K + 1) → SymExpr n := fun j =>
    diffW_expr (0 : V (n + 1)) (shapeU j)
  choose C0 P0 M0 hC0 hb0 using fun j : Fin (K + 1) =>
    exists_evalExpr_C2v_bound B hB_nn 2 (by norm_num) (shapeU j)
  choose C1 P1 M1 hC1 hb1 using fun j : Fin (K + 1) =>
    exists_evalExpr_C2v_bound B hB_nn 4 (by norm_num) (shapeUW j)
  let M_base : ℕ := max (Finset.univ.sup M0) (Finset.univ.sup M1)
  obtain ⟨C_hit, P_hit, hChit, hhit⟩ := exists_gradedNorm_reflectProfiles_bound (n := n) B hB_nn w K M_base
  let C_sum : ℝ := Finset.univ.sum fun j : Fin (K + 1) => max (C0 j) (C1 j)
  let P_base : ℕ := max (Finset.univ.sup P0) (Finset.univ.sup P1)
  let C_rem : ℝ := max 1 (C_sum * (1 + C_hit))
  refine ⟨C_rem, P_base + P_hit, M_base, le_max_left _ _,
    fun {φ} hφ hB {p_minus} {α δ b_star t} hp_le hα_pos hα_le hp_last hδ0 hδ1 hb0_nn hbs_le1 hbs hδt F_minus => ?_⟩
  set p_plus := reflectLast n p_minus
  set F_plus := reflectProfiles φ p_minus w K F_minus
  have hp_ne : p_minus (Fin.last n) ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hp_last; linarith
  have hpp_le : ‖p_plus‖ ≤ 2 := by rw [(reflectLast n).norm_map]; exact hp_le
  have hpp_last : α / 2 ≤ |p_plus (Fin.last n)| := by simp [p_plus, hp_last]
  have hinv_ge1 : (1 : ℝ) ≤ 1 / α := (one_le_div hα_pos).mpr hα_le
  have hdt_eq : ∀ v : V n,
      HasDerivAt (fun s : ℝ => localMismatch φ p_minus w K F_minus δ v s)
        (∑ j : Fin (K + 1), (δ : ℂ) ^ j.1 *
          (evalExpr φ p_minus (diffW_expr p_minus (initExpr w p_minus)) (F_minus j) δ v t +
            evalExpr φ p_plus (diffW_expr p_plus (initExpr w p_plus)) (F_plus j) δ v t)) t := fun v => by
    unfold localMismatch
    exact HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      ((hasDerivAt_w_evalExpr φ p_minus (initExpr w p_minus) (F_minus j) δ v t).add
        (hasDerivAt_w_evalExpr φ p_plus (initExpr w p_plus) (F_plus j) δ v t)).const_mul _
  have hFplus_gn : gradedNorm K M_base (stepLoss (n := n) w K) F_plus ≤
      C_hit * (1 / α) ^ P_hit * gradedNorm K M_base (stepLoss (n := n) w K) F_minus :=
    hhit hφ hB hp_le hα_pos hα_le hp_last F_minus
  have hterm_gen : ∀ (j : Fin (K + 1)) (Em Ep : SymExpr n) (C_j : ℝ) (P_j M_j : ℕ),
      C_j ≤ max (C0 j) (C1 j) → P_j ≤ P_base → M_j ≤ M_base →
      (∀ {u : ℝ}, 0 ≤ u → u ≤ 1 → u * |t| ≤ b_star →
        (∀ r ≤ 2, ∀ v : V n,
          ‖iteratedFDeriv ℝ r (fun x => evalExpr φ p_minus Em (F_minus j) u x t) v‖ ≤
            C_j * (1 / α) ^ P_j * schwartzL2 M_j (F_minus j)) ∧
        (∀ r ≤ 2, ∀ v : V n,
          ‖iteratedFDeriv ℝ r (fun x => evalExpr φ p_plus Ep (F_plus j) u x t) v‖ ≤
            C_j * (1 / α) ^ P_j * schwartzL2 M_j (F_plus j))) →
      let Ij : V n → ℂ := fun x =>
        ∫ s in (0 : ℝ)..1, (((1 - s) ^ (K - j.1) : ℝ) : ℂ) *
          (evalExpr φ p_minus Em (F_minus j) (s * δ) x t + evalExpr φ p_plus Ep (F_plus j) (s * δ) x t)
      ContDiff ℝ 2 Ij ∧
      ∀ r ≤ 2, ∀ v : V n,
        ‖iteratedFDeriv ℝ r Ij v‖ ≤
          max (C0 j) (C1 j) * (1 + C_hit) * (1 / α) ^ (P_base + P_hit) *
            gradedNorm K M_base (stepLoss (n := n) w K) F_minus := by
    intro j Em Ep C_j P_j M_j hCj_le hPj_le hMj_le hb_mp
    let G : V n → ℝ → ℂ := fun x s => (((1 - s) ^ (K - j.1) : ℝ) : ℂ) *
      (evalExpr φ p_minus Em (F_minus j) (s * δ) x t + evalExpr φ p_plus Ep (F_plus j) (s * δ) x t)
    have hG_joint : ContDiff ℝ 2 (fun q : V n × ℝ => G q.1 q.2) := by
      have hscale : ContDiff ℝ 2 (fun q : V n × ℝ => (q.1, q.2 * δ)) :=
        contDiff_fst.prodMk (contDiff_snd.mul (contDiff_const (c := δ)))
      have hwt : ContDiff ℝ 2 (fun q : V n × ℝ => (((1 - q.2) ^ (K - j.1) : ℝ) : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp ((contDiff_const.sub contDiff_snd).pow (K - j.1))
      have hm_cd : ContDiff ℝ 2 (fun q : V n × ℝ => evalExpr φ p_minus Em (F_minus j) (q.2 * δ) q.1 t) := by
        change ContDiff ℝ 2 ((fun r : V n × ℝ => evalExpr φ p_minus Em (F_minus j) r.2 r.1 t) ∘
          fun q : V n × ℝ => (q.1, q.2 * δ))
        exact (contDiff_two_evalExpr_joint hφ p_minus Em (F_minus j) t).comp hscale
      have hp_cd : ContDiff ℝ 2 (fun q : V n × ℝ => evalExpr φ p_plus Ep (F_plus j) (q.2 * δ) q.1 t) := by
        change ContDiff ℝ 2 ((fun r : V n × ℝ => evalExpr φ p_plus Ep (F_plus j) r.2 r.1 t) ∘
          fun q : V n × ℝ => (q.1, q.2 * δ))
        exact (contDiff_two_evalExpr_joint hφ p_plus Ep (F_plus j) t).comp hscale
      exact hwt.mul (hm_cd.add hp_cd)
    obtain ⟨hG0_c, hG1_c, hG2_c⟩ := contDiff_two_slice_continuous hG_joint
    refine contDiff_two_unit_integral G _ ?_ hG0_c hG1_c hG2_c ?_
    · intro s _
      change ContDiff ℝ 2 ((fun q : V n × ℝ => G q.1 q.2) ∘ fun x : V n => (x, s))
      exact hG_joint.comp (contDiff_id.prodMk (contDiff_const (c := s)))
    · intro s hs r hr v
      have hsδ0 : 0 ≤ s * δ := mul_nonneg hs.1 hδ0
      have hsδ1 : s * δ ≤ 1 := (mul_le_mul_of_nonneg_right hs.2 hδ0).trans (by rw [one_mul]; exact hδ1)
      have hsδt : (s * δ) * |t| ≤ b_star := by
        calc (s * δ) * |t| = s * (δ * |t|) := by ring
          _ ≤ 1 * b_star := mul_le_mul hs.2 hδt (mul_nonneg hδ0 (abs_nonneg t)) zero_le_one
          _ = b_star := one_mul _
      obtain ⟨hbm, hbp⟩ := hb_mp hsδ0 hsδ1 hsδt
      have hwt_le : ‖(((1 - s) ^ (K - j.1) : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr hs.2) _)]
        exact pow_le_one₀ (sub_nonneg.mpr hs.2) (by linarith [hs.1])
      have hcd_m : ContDiff ℝ 2 (fun x => evalExpr φ p_minus Em (F_minus j) (s * δ) x t) := by
        change ContDiff ℝ 2 ((fun r : V n × ℝ => evalExpr φ p_minus Em (F_minus j) r.2 r.1 t) ∘
          fun x : V n => (x, s * δ))
        exact (contDiff_two_evalExpr_joint hφ p_minus Em (F_minus j) t).comp (contDiff_id.prodMk (contDiff_const (c := s * δ)))
      have hcd_p : ContDiff ℝ 2 (fun x => evalExpr φ p_plus Ep (F_plus j) (s * δ) x t) := by
        change ContDiff ℝ 2 ((fun r : V n × ℝ => evalExpr φ p_plus Ep (F_plus j) r.2 r.1 t) ∘
          fun x : V n => (x, s * δ))
        exact (contDiff_two_evalExpr_joint hφ p_plus Ep (F_plus j) t).comp (contDiff_id.prodMk (contDiff_const (c := s * δ)))
      have hG_smul : (fun z => G z s) =
          (((1 - s) ^ (K - j.1) : ℝ) : ℂ) •
            (fun z => evalExpr φ p_minus Em (F_minus j) (s * δ) z t +
              evalExpr φ p_plus Ep (F_plus j) (s * δ) z t) := rfl
      have hadd_v : iteratedFDeriv ℝ r
            (fun x => evalExpr φ p_minus Em (F_minus j) (s * δ) x t +
              evalExpr φ p_plus Ep (F_plus j) (s * δ) x t) v =
          iteratedFDeriv ℝ r (fun x => evalExpr φ p_minus Em (F_minus j) (s * δ) x t) v +
          iteratedFDeriv ℝ r (fun x => evalExpr φ p_plus Ep (F_plus j) (s * δ) x t) v :=
        congrFun (iteratedFDeriv_add (hcd_m.of_le (by exact_mod_cast hr)) (hcd_p.of_le (by exact_mod_cast hr))) v
      rw [hG_smul, iteratedFDeriv_const_smul_apply (((hcd_m.add hcd_p).of_le (by exact_mod_cast hr)).contDiffAt),
        norm_smul, hadd_v]
      refine (mul_le_mul_of_nonneg_right hwt_le (norm_nonneg _)).trans ?_
      rw [one_mul]
      refine (norm_add_le _ _).trans ?_
      have hFm_gn : schwartzL2 M_j (F_minus j) ≤ gradedNorm K M_base (stepLoss (n := n) w K) F_minus :=
        schwartzL2_le_gradedNorm K M_base (stepLoss (n := n) w K) F_minus j (hMj_le.trans (Nat.le_add_right _ _))
      have hFp_gn : schwartzL2 M_j (F_plus j) ≤ C_hit * (1 / α) ^ P_hit * gradedNorm K M_base (stepLoss (n := n) w K) F_minus :=
        (schwartzL2_le_gradedNorm K M_base (stepLoss (n := n) w K) F_plus j (hMj_le.trans (Nat.le_add_right _ _))).trans hFplus_gn
      have h1 : C_j * (1 / α) ^ P_j * schwartzL2 M_j (F_minus j) ≤
          max (C0 j) (C1 j) * (1 / α) ^ (P_base + P_hit) * gradedNorm K M_base (stepLoss (n := n) w K) F_minus :=
        mul_le_mul (mul_le_mul hCj_le (pow_le_pow_right₀ hinv_ge1 (hPj_le.trans (Nat.le_add_right _ _))) (by positivity)
          ((hC0 j).trans (le_max_left _ _))) hFm_gn (schwartzL2_nonneg _ _)
          (mul_nonneg ((hC0 j).trans (le_max_left _ _)) (by positivity))
      have h2 : C_j * (1 / α) ^ P_j * schwartzL2 M_j (F_plus j) ≤
          max (C0 j) (C1 j) * C_hit * (1 / α) ^ (P_base + P_hit) * gradedNorm K M_base (stepLoss (n := n) w K) F_minus := by
        have hstep := mul_le_mul (mul_le_mul hCj_le (pow_le_pow_right₀ hinv_ge1 hPj_le) (by positivity)
          ((hC0 j).trans (le_max_left _ _))) hFp_gn (schwartzL2_nonneg _ _)
          (mul_nonneg ((hC0 j).trans (le_max_left _ _)) (by positivity))
        refine hstep.trans_eq ?_
        rw [pow_add]; ring
      have := add_le_add ((hbm r hr v).trans h1) ((hbp r hr v).trans h2)
      linarith
  have hterm0 : ∀ j : Fin (K + 1),
      let Ij : V n → ℂ := fun x =>
        ∫ s in (0 : ℝ)..1, (((1 - s) ^ (K - j.1) : ℝ) : ℂ) *
          (evalExpr φ p_minus ((diffU_expr (p_minus (Fin.last n)))^[K - j.1 + 1] (initExpr w p_minus))
              (F_minus j) (s * δ) x t +
            evalExpr φ p_plus ((diffU_expr (p_plus (Fin.last n)))^[K - j.1 + 1] (initExpr w p_plus))
              (F_plus j) (s * δ) x t)
      ContDiff ℝ 2 Ij ∧
      ∀ r ≤ 2, ∀ v : V n,
        ‖iteratedFDeriv ℝ r Ij v‖ ≤
          max (C0 j) (C1 j) * (1 + C_hit) * (1 / α) ^ (P_base + P_hit) *
            gradedNorm K M_base (stepLoss (n := n) w K) F_minus := fun j =>
    hterm_gen j _ _ (C0 j) (P0 j) (M0 j) (le_max_left _ _)
      ((Finset.le_sup (f := P0) (Finset.mem_univ j)).trans (le_max_left _ _))
      ((Finset.le_sup (f := M0) (Finset.mem_univ j)).trans (le_max_left _ _))
      (fun hu0 hu1 hut =>
        ⟨(hb0 j (sameShape_iterate_diffU w p_minus _) (allConstLe_iterate_diffU w hp_le _) hφ hB hp_le hα_pos hα_le hp_last hu0 hu1 hut hbs_le1 hbs (F_minus j)).2,
         (hb0 j (sameShape_iterate_diffU w p_plus _) (allConstLe_iterate_diffU w hpp_le _) hφ hB hpp_le hα_pos hα_le hpp_last hu0 hu1 hut hbs_le1 hbs (F_plus j)).2⟩)
  have hterm1 : ∀ j : Fin (K + 1),
      let Ij : V n → ℂ := fun x =>
        ∫ s in (0 : ℝ)..1, (((1 - s) ^ (K - j.1) : ℝ) : ℂ) *
          (evalExpr φ p_minus (diffW_expr p_minus ((diffU_expr (p_minus (Fin.last n)))^[K - j.1 + 1] (initExpr w p_minus)))
              (F_minus j) (s * δ) x t +
            evalExpr φ p_plus (diffW_expr p_plus ((diffU_expr (p_plus (Fin.last n)))^[K - j.1 + 1] (initExpr w p_plus)))
              (F_plus j) (s * δ) x t)
      ContDiff ℝ 2 Ij ∧
      ∀ r ≤ 2, ∀ v : V n,
        ‖iteratedFDeriv ℝ r Ij v‖ ≤
          max (C0 j) (C1 j) * (1 + C_hit) * (1 / α) ^ (P_base + P_hit) *
            gradedNorm K M_base (stepLoss (n := n) w K) F_minus := fun j =>
    hterm_gen j _ _ (C1 j) (P1 j) (M1 j) (le_max_right _ _)
      ((Finset.le_sup (f := P1) (Finset.mem_univ j)).trans (le_max_right _ _))
      ((Finset.le_sup (f := M1) (Finset.mem_univ j)).trans (le_max_right _ _))
      (fun hu0 hu1 hut =>
        ⟨(hb1 j (sameShape_iterate_diffU w p_minus _).diffW (allConstLe_diffW_expr hp_le (allConstLe_iterate_diffU w hp_le _)) hφ hB hp_le hα_pos hα_le hp_last hu0 hu1 hut hbs_le1 hbs (F_minus j)).2,
         (hb1 j (sameShape_iterate_diffU w p_plus _).diffW (allConstLe_diffW_expr hpp_le (allConstLe_iterate_diffU w hpp_le _)) hφ hB hpp_le hα_pos hα_le hpp_last hu0 hu1 hut hbs_le1 hbs (F_plus j)).2⟩)
  have hsum_assemble : ∀ (I : Fin (K + 1) → V n → ℂ),
      (∀ j, ContDiff ℝ 2 (I j) ∧
        ∀ r ≤ 2, ∀ v : V n, ‖iteratedFDeriv ℝ r (I j) v‖ ≤
          max (C0 j) (C1 j) * (1 + C_hit) * (1 / α) ^ (P_base + P_hit) *
            gradedNorm K M_base (stepLoss (n := n) w K) F_minus) →
      let S : V n → ℂ := fun x => (δ : ℂ) ^ (K + 1) * ∑ j : Fin (K + 1),
        ((1 / (Nat.factorial (K - j.1) : ℝ) : ℝ) : ℂ) * I j x
      ContDiff ℝ 2 S ∧
      ∀ r ≤ 2, ∀ v : V n, ‖iteratedFDeriv ℝ r S v‖ ≤
        C_rem * (1 / α) ^ (P_base + P_hit) * δ ^ (K + 1) *
          gradedNorm K M_base (stepLoss (n := n) w K) F_minus := by
    intro I hI S
    have hS_cd : ContDiff ℝ 2 S :=
      contDiff_const.mul (ContDiff.sum fun j _ => contDiff_const.mul (hI j).1)
    refine ⟨hS_cd, fun r hr v => ?_⟩
    have hS_smul : S = ((δ : ℂ) ^ (K + 1)) •
        (fun x : V n => ∑ j : Fin (K + 1), ((1 / (Nat.factorial (K - j.1) : ℝ) : ℝ) : ℂ) * I j x) := rfl
    rw [hS_smul, iteratedFDeriv_const_smul_apply
      (((ContDiff.sum (f := fun j x => ((1 / (Nat.factorial (K - j.1) : ℝ) : ℝ) : ℂ) * I j x)
        fun j _ => contDiff_const.mul (hI j).1).of_le (by exact_mod_cast hr)).contDiffAt),
      norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hδ0]
    rw [congrFun (iteratedFDeriv_sum (u := Finset.univ)
      (f := fun j x => ((1 / (Nat.factorial (K - j.1) : ℝ) : ℝ) : ℂ) * I j x) fun j _ =>
      (contDiff_const.mul (hI j).1).of_le (by exact_mod_cast hr)) v, Finset.sum_apply]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hδ0 _)).trans ?_
    have hterm_le : ∀ j : Fin (K + 1),
        ‖iteratedFDeriv ℝ r (fun x => ((1 / (Nat.factorial (K - j.1) : ℝ) : ℝ) : ℂ) * I j x) v‖ ≤
          max (C0 j) (C1 j) * (1 + C_hit) * (1 / α) ^ (P_base + P_hit) *
            gradedNorm K M_base (stepLoss (n := n) w K) F_minus := fun j => by
      have hsm : (fun x => ((1 / (Nat.factorial (K - j.1) : ℝ) : ℝ) : ℂ) * I j x) =
          ((1 / (Nat.factorial (K - j.1) : ℝ) : ℝ) : ℂ) • I j := rfl
      rw [hsm, iteratedFDeriv_const_smul_apply (((hI j).1.of_le (by exact_mod_cast hr)).contDiffAt), norm_smul]
      have hfac : ‖((1 / (Nat.factorial (K - j.1) : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact div_le_one_of_le₀ (by exact_mod_cast Nat.factorial_pos _) (by positivity)
      exact (mul_le_mul_of_nonneg_right hfac (norm_nonneg _)).trans (by rw [one_mul]; exact (hI j).2 r hr v)
    have hsum_le : ∑ j : Fin (K + 1),
          ‖iteratedFDeriv ℝ r (fun x => ((1 / (Nat.factorial (K - j.1) : ℝ) : ℝ) : ℂ) * I j x) v‖ ≤
        C_sum * (1 + C_hit) * (1 / α) ^ (P_base + P_hit) *
          gradedNorm K M_base (stepLoss (n := n) w K) F_minus := by
      refine (Finset.sum_le_sum fun j _ => hterm_le j).trans ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
    calc δ ^ (K + 1) * ∑ j : Fin (K + 1),
            ‖iteratedFDeriv ℝ r (fun x => ((1 / (Nat.factorial (K - j.1) : ℝ) : ℝ) : ℂ) * I j x) v‖
        ≤ δ ^ (K + 1) * (C_sum * (1 + C_hit) * (1 / α) ^ (P_base + P_hit) *
            gradedNorm K M_base (stepLoss (n := n) w K) F_minus) :=
          mul_le_mul_of_nonneg_left hsum_le (pow_nonneg hδ0 _)
      _ = (C_sum * (1 + C_hit)) * (1 / α) ^ (P_base + P_hit) * δ ^ (K + 1) *
            gradedNorm K M_base (stepLoss (n := n) w K) F_minus := by ring
      _ ≤ C_rem * (1 / α) ^ (P_base + P_hit) * δ ^ (K + 1) *
            gradedNorm K M_base (stepLoss (n := n) w K) F_minus := by
          have hC_le : C_sum * (1 + C_hit) ≤ C_rem := le_max_right _ _
          have hnn : 0 ≤ (1 / α) ^ (P_base + P_hit) * δ ^ (K + 1) *
              gradedNorm K M_base (stepLoss (n := n) w K) F_minus :=
            mul_nonneg (by positivity) (gradedNorm_nonneg _ _ _ _)
          rw [mul_assoc (C_sum * (1 + C_hit)), mul_assoc (C_sum * (1 + C_hit)),
            mul_assoc C_rem, mul_assoc C_rem]
          exact mul_le_mul_of_nonneg_right hC_le hnn
  have hres0 := hsum_assemble _ hterm0
  have hres1 := hsum_assemble _ hterm1
  have hfun0 : (fun v : V n => localMismatch φ p_minus w K F_minus δ v t) =
      fun x => (δ : ℂ) ^ (K + 1) * ∑ j : Fin (K + 1),
        ((1 / (Nat.factorial (K - j.1) : ℝ) : ℝ) : ℂ) *
          ∫ s in (0 : ℝ)..1, (((1 - s) ^ (K - j.1) : ℝ) : ℂ) *
            (evalExpr φ p_minus ((diffU_expr (p_minus (Fin.last n)))^[K - j.1 + 1] (initExpr w p_minus))
                (F_minus j) (s * δ) x t +
              evalExpr φ p_plus ((diffU_expr (p_plus (Fin.last n)))^[K - j.1 + 1] (initExpr w p_plus))
                (F_plus j) (s * δ) x t) :=
    funext fun v => localMismatch_eq_integral_remainder hφ hp_ne w K F_minus δ v t
  have hfun1 : (fun v : V n => deriv (fun s : ℝ => localMismatch φ p_minus w K F_minus δ v s) t) =
      fun x => (δ : ℂ) ^ (K + 1) * ∑ j : Fin (K + 1),
        ((1 / (Nat.factorial (K - j.1) : ℝ) : ℝ) : ℂ) *
          ∫ s in (0 : ℝ)..1, (((1 - s) ^ (K - j.1) : ℝ) : ℂ) *
            (evalExpr φ p_minus (diffW_expr p_minus ((diffU_expr (p_minus (Fin.last n)))^[K - j.1 + 1] (initExpr w p_minus)))
                (F_minus j) (s * δ) x t +
              evalExpr φ p_plus (diffW_expr p_plus ((diffU_expr (p_plus (Fin.last n)))^[K - j.1 + 1] (initExpr w p_plus)))
                (F_plus j) (s * δ) x t) :=
    funext fun v => deriv_localMismatch_eq_integral_remainder hφ hp_ne w K F_minus δ v t
  refine ⟨hfun0 ▸ hres0.1, fun v => ?_, hfun1 ▸ hres1.1, fun r hr v => ?_⟩
  · have hd := hdt_eq v
    rw [hd.deriv]
    exact hd
  · rw [hfun0, hfun1]
    exact ⟨hres0.2 r hr v, hres1.2 r hr v⟩

end Weyl.Dyn
