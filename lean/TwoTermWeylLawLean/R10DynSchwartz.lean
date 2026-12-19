module

public import TwoTermWeylLawLean.R10DynFree

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric BigOperators
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate RealInnerProductSpace
open scoped SchwartzMap FourierTransform LineDeriv

namespace Weyl.Dyn

open Dirichlet Boundary

variable {d : ℕ}

/-! ## Section 1: Oscillatory phases of temperate growth and the Gaussian Schwartz profile -/

/-- `t ↦ exp(i t)` has temperate growth on `ℝ` (every derivative has norm `1`). -/
theorem hasTemperateGrowth_cexp_I :
    Function.HasTemperateGrowth (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ))) := by
  have heq : (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ))) =
      fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I) := by ext t; rw [mul_comm]
  rw [heq]
  exact Complex.hasTemperateGrowth_exp_mul_I

/-- Composition of `exp(i ·)` with any real function of temperate growth has temperate growth. -/
theorem hasTemperateGrowth_cexp_I_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} (hφ : φ.HasTemperateGrowth) :
    Function.HasTemperateGrowth (fun x : E => Complex.exp (Complex.I * (φ x : ℂ))) :=
  hasTemperateGrowth_cexp_I.comp hφ

/-- Fréchet derivative of a function of temperate growth again has temperate growth. -/
private theorem hasTemperateGrowth_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V d → E} (hf : f.HasTemperateGrowth) : (fderiv ℝ f).HasTemperateGrowth := by
  refine ⟨hf.1.fderiv_right (by simp), fun n => ?_⟩
  obtain ⟨k, C, hC⟩ := hf.2 (n + 1)
  refine ⟨k, C, fun x => ?_⟩
  simpa [norm_iteratedFDeriv_fderiv] using hC x

/-- Helper (1D): iterated derivative of a constant vanishes for order `≥ 1`. -/
private theorem iteratedDeriv_const_succ (r : ℕ) (c : ℝ) (t : ℝ) :
    iteratedDeriv (r + 1) (fun _ : ℝ => c) t = 0 := by
  induction r generalizing c t with
  | zero => simp [iteratedDeriv_one]
  | succ r ih =>
    rw [iteratedDeriv_succ', deriv_const']
    exact ih 0 t

/-- Helper (1D): `deriv L` is `C^∞` whenever `L : ℝ → ℝ` is `C^∞`. -/
private theorem contDiff_deriv_real {L : ℝ → ℝ} (hL : ContDiff ℝ ∞ L) : ContDiff ℝ ∞ (deriv L) := by
  have heq : deriv L = fun x => fderiv ℝ L x 1 := funext fun _ => rfl
  rw [heq]
  exact (hL.fderiv_right (by simp)).clm_apply contDiff_const

/-- Helper (1D): `Complex.ofReal` commutes with `iteratedDeriv` on smooth real functions. -/
private theorem iteratedDeriv_ofReal_comp :
    ∀ (r : ℕ) (g : ℝ → ℝ), ContDiff ℝ ∞ g → ∀ t : ℝ,
      iteratedDeriv r (fun x : ℝ => (g x : ℂ)) t = Complex.ofReal (iteratedDeriv r g t) := by
  intro r
  induction r with
  | zero => intro g _ t; simp [iteratedDeriv_zero]
  | succ r ih =>
    intro g hg t
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hd : deriv (fun x : ℝ => (g x : ℂ)) = fun x => Complex.ofReal (deriv g x) := by
      ext x
      have h1 : HasDerivAt g (deriv g x) x := (hg.differentiable (by simp) x).hasDerivAt
      exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x h1).deriv
    rw [hd]
    exact ih (deriv g) (contDiff_deriv_real hg) t

/-- Helper (1D): every iterated derivative of `L(x) exp(-x²/2)` (for polynomially bounded `C^∞` `L`)
is bounded by `C (1 + |t|)^m exp(-t²/2)`. -/
private theorem iteratedDeriv_poly_mul_exp_1d :
    ∀ (r : ℕ) (L : ℝ → ℝ), ContDiff ℝ ∞ L →
      (∀ k : ℕ, ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ t : ℝ, |iteratedDeriv k L t| ≤ C * (1 + |t|) ^ m) →
      ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ t : ℝ,
        |iteratedDeriv r (fun x : ℝ => L x * Real.exp (-x ^ 2 / 2)) t| ≤
          C * (1 + |t|) ^ m * Real.exp (-t ^ 2 / 2) := by
  intro r
  induction r with
  | zero =>
    intro L _ hL
    obtain ⟨m, C, hC, hb⟩ := hL 0
    refine ⟨m, C, hC, fun t => ?_⟩
    rw [iteratedDeriv_zero, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h0 := hb t
    rw [iteratedDeriv_zero] at h0
    exact mul_le_mul_of_nonneg_right h0 (Real.exp_pos _).le
  | succ r ih =>
    intro L hLcd hL
    let L' : ℝ → ℝ := fun x => deriv L x - x * L x
    have hderiv_eq : deriv (fun x : ℝ => L x * Real.exp (-x ^ 2 / 2)) =
        fun x => L' x * Real.exp (-x ^ 2 / 2) := by
      ext x
      have h1 : HasDerivAt L (deriv L x) x := (hLcd.differentiable (by simp) x).hasDerivAt
      have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y ^ 2 / 2)) (-x * Real.exp (-x ^ 2 / 2)) x := by
        have hq : HasDerivAt (fun y : ℝ => -y ^ 2 / 2) (-x) x := by
          have := ((hasDerivAt_pow 2 x).neg).div_const (2 : ℝ)
          refine this.congr_deriv ?_; ring
        refine hq.exp.congr_deriv ?_; ring
      have hprod := h1.mul h2
      change deriv (L * fun y : ℝ => Real.exp (-y ^ 2 / 2)) x = _
      rw [hprod.deriv]; dsimp only [L']; ring
    have hL'cd : ContDiff ℝ ∞ L' := (contDiff_deriv_real hLcd).sub (contDiff_id.mul hLcd)
    have hL'b : ∀ k : ℕ, ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ t : ℝ, |iteratedDeriv k L' t| ≤ C * (1 + |t|) ^ m := by
      intro k
      obtain ⟨m1, C1, hC1, hb1⟩ := hL (k + 1)
      choose m2 C2 hC2 hb2 using fun i : Fin (k + 1) => hL (k - i.1)
      let M : ℕ := max m1 (1 + Finset.univ.sup fun i : Fin (k + 1) => m2 i)
      let B : ℝ := C1 + ∑ i : Fin (k + 1), (k.choose i.1 : ℝ) * C2 i
      refine ⟨M, B, add_nonneg hC1 (Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hC2 i)), fun t => ?_⟩
      have h1_nn : (1 : ℝ) ≤ 1 + |t| := by linarith [abs_nonneg t]
      have hsub : iteratedDeriv k L' t =
          iteratedDeriv k (deriv L) t - iteratedDeriv k (fun x => x * L x) t := by
        change iteratedDeriv k (fun x => deriv L x - x * L x) t = _
        have hcd1 : ContDiffAt ℝ k (deriv L) t := ((contDiff_deriv_real hLcd).of_le (by simp)).contDiffAt
        have hcd2 : ContDiffAt ℝ k (fun x => x * L x) t := ((contDiff_id.mul hLcd).of_le (by simp)).contDiffAt
        exact iteratedDeriv_sub hcd1 hcd2
      rw [hsub]
      have ht1 : |iteratedDeriv k (deriv L) t| ≤ C1 * (1 + |t|) ^ M := by
        rw [← iteratedDeriv_succ']
        exact (hb1 t).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ h1_nn (le_max_left _ _)) hC1)
      have ht2 : |iteratedDeriv k (fun x => x * L x) t| ≤
          (∑ i : Fin (k + 1), (k.choose i.1 : ℝ) * C2 i) * (1 + |t|) ^ M := by
        have hmul := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := (∞ : ℕ∞ω)) contDiff_id hLcd t (n := k) (by simp)
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at hmul
        refine hmul.trans ?_
        rw [Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
          Real.norm_eq_abs, Real.norm_eq_abs]
        have hid_le : |iteratedDeriv i.1 (id : ℝ → ℝ) t| ≤ 1 + |t| := by
          cases hi : i.1 with
          | zero => simp [iteratedDeriv_zero]
          | succ j =>
            cases j with
            | zero => simp [iteratedDeriv_one]
            | succ j' =>
              have h0 : iteratedDeriv (j' + 2) (id : ℝ → ℝ) t = 0 := by
                rw [iteratedDeriv_succ', deriv_id']
                exact iteratedDeriv_const_succ j' 1 t
              rw [h0, abs_zero]; linarith [abs_nonneg t]
        have hL_le : |iteratedDeriv (k - i.1) L t| ≤ C2 i * (1 + |t|) ^ (m2 i) := hb2 i t
        have hpow : (1 + |t|) * (1 + |t|) ^ (m2 i) ≤ (1 + |t|) ^ M := by
          rw [← pow_succ']
          refine pow_le_pow_right₀ h1_nn ?_
          have hsup : m2 i ≤ Finset.univ.sup fun j : Fin (k + 1) => m2 j := Finset.le_sup (Finset.mem_univ i)
          exact (by omega : m2 i + 1 ≤ 1 + Finset.univ.sup fun j : Fin (k + 1) => m2 j).trans (le_max_right _ _)
        calc (k.choose i.1 : ℝ) * |iteratedDeriv i.1 (id : ℝ → ℝ) t| * |iteratedDeriv (k - i.1) L t|
            ≤ (k.choose i.1 : ℝ) * (1 + |t|) * (C2 i * (1 + |t|) ^ (m2 i)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hid_le (Nat.cast_nonneg _)) hL_le
                (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (by positivity))
          _ = (k.choose i.1 : ℝ) * C2 i * ((1 + |t|) * (1 + |t|) ^ (m2 i)) := by ring
          _ ≤ (k.choose i.1 : ℝ) * C2 i * (1 + |t|) ^ M :=
              mul_le_mul_of_nonneg_left hpow (mul_nonneg (Nat.cast_nonneg _) (hC2 i))
      calc |iteratedDeriv k (deriv L) t - iteratedDeriv k (fun x => x * L x) t|
          ≤ |iteratedDeriv k (deriv L) t| + |iteratedDeriv k (fun x => x * L x) t| := abs_sub _ _
        _ ≤ C1 * (1 + |t|) ^ M + (∑ i : Fin (k + 1), (k.choose i.1 : ℝ) * C2 i) * (1 + |t|) ^ M :=
            add_le_add ht1 ht2
        _ = B * (1 + |t|) ^ M := by dsimp only [B]; ring
    obtain ⟨m, C, hC, hb⟩ := ih L' hL'cd hL'b
    refine ⟨m, C, hC, fun t => ?_⟩
    rw [iteratedDeriv_succ', hderiv_eq]
    exact hb t

/-- Helper (dD product): every iterated Fréchet derivative of `∏ i ∈ s, exp(-(Z i)² / 2)` (in `ℂ`)
is bounded by `C (1 + ‖Z‖)^m * ∏ i ∈ s, exp(-(Z i)² / 2)`. -/
private theorem norm_iteratedFDeriv_prod_exp_neg_half_sq (s : Finset (Fin d)) :
    ContDiff ℝ ∞ (fun x : V d => ∏ i ∈ s, (Real.exp (-(x i) ^ 2 / 2) : ℂ)) ∧
    ∀ n : ℕ, ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ Z : V d,
      ‖iteratedFDeriv ℝ n (fun x : V d => ∏ i ∈ s, (Real.exp (-(x i) ^ 2 / 2) : ℂ)) Z‖ ≤
        C * (1 + ‖Z‖) ^ m * ∏ i ∈ s, Real.exp (-(Z i) ^ 2 / 2) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using (contDiff_const : ContDiff ℝ ∞ fun _ : V d => (1 : ℂ)), fun n => ?_⟩
    refine ⟨0, 1, zero_le_one, fun Z => ?_⟩
    simp only [Finset.prod_empty, pow_zero, mul_one]
    cases n with
    | zero => simp [iteratedFDeriv_zero_eq_comp]
    | succ k => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]; simp
  | @insert i s hi ih =>
    have hf_cd : ContDiff ℝ ∞ (fun x : V d => (Real.exp (-(x i) ^ 2 / 2) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp
        ((((EuclideanSpace.proj i : V d →L[ℝ] ℝ).contDiff.pow 2).neg).div_const 2))
    have hprod_eq : (fun x : V d => ∏ j ∈ insert i s, (Real.exp (-(x j) ^ 2 / 2) : ℂ)) =
        fun x => (Real.exp (-(x i) ^ 2 / 2) : ℂ) * ∏ j ∈ s, (Real.exp (-(x j) ^ 2 / 2) : ℂ) := by
      ext x; exact Finset.prod_insert hi
    refine ⟨hprod_eq ▸ hf_cd.mul ih.1, fun n => ?_⟩
    have h1d : ∀ r : ℕ, ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ Z : V d,
        ‖iteratedFDeriv ℝ r (fun x : V d => (Real.exp (-(x i) ^ 2 / 2) : ℂ)) Z‖ ≤
          C * (1 + ‖Z‖) ^ m * Real.exp (-(Z i) ^ 2 / 2) := fun r => by
      obtain ⟨m, C, hC, hb⟩ := iteratedDeriv_poly_mul_exp_1d r (fun _ => (1 : ℝ)) contDiff_const fun k => by
        refine ⟨0, 1, zero_le_one, fun t => ?_⟩
        cases k with
        | zero => simp [iteratedDeriv_zero]
        | succ k' => rw [iteratedDeriv_const_succ]; simp
      refine ⟨m, C, hC, fun Z => ?_⟩
      let f1 : ℝ → ℂ := fun t => (Real.exp (-t ^ 2 / 2) : ℂ)
      have hg1_cd : ContDiff ℝ ∞ (fun t : ℝ => Real.exp (-t ^ 2 / 2)) :=
        Real.contDiff_exp.comp (((contDiff_id.pow 2).neg).div_const 2)
      have hf1_cd : ContDiff ℝ ∞ f1 := Complex.ofRealCLM.contDiff.comp hg1_cd
      have hcomp := (EuclideanSpace.proj i : V d →L[ℝ] ℝ).iteratedFDeriv_comp_right hf1_cd Z (i := r) (by simp)
      have hfun : (fun x : V d => (Real.exp (-(x i) ^ 2 / 2) : ℂ)) = f1 ∘ (EuclideanSpace.proj i : V d →L[ℝ] ℝ) := rfl
      rw [hfun, hcomp]
      have hnorm_comp : ‖(iteratedFDeriv ℝ r f1 (Z i)).compContinuousLinearMap
          (fun _ => (EuclideanSpace.proj i : V d →L[ℝ] ℝ))‖ ≤ ‖iteratedFDeriv ℝ r f1 (Z i)‖ := by
        refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => ?_
        refine ((iteratedFDeriv ℝ r f1 (Z i)).le_opNorm _).trans ?_
        gcongr with k
        exact PiLp.norm_apply_le (v k) i
      refine hnorm_comp.trans ?_
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      have hreal_c : ‖iteratedDeriv r f1 (Z i)‖ = |iteratedDeriv r (fun t : ℝ => Real.exp (-t ^ 2 / 2)) (Z i)| := by
        rw [iteratedDeriv_ofReal_comp r (fun t : ℝ => Real.exp (-t ^ 2 / 2)) hg1_cd (Z i),
          Complex.norm_real, Real.norm_eq_abs]
      rw [hreal_c]
      have hZi : |Z i| ≤ ‖Z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le Z i
      have h1 := hb (Z i)
      simp only [one_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) m) hC)
        (Real.exp_pos _).le)
    choose m1 C1 hC1 hb1 using fun j : Fin (n + 1) => h1d j.1
    choose m2 C2 hC2 hb2 using fun j : Fin (n + 1) => ih.2 (n - j.1)
    let M : ℕ := Finset.univ.sup fun j : Fin (n + 1) => m1 j + m2 j
    let B : ℝ := ∑ j : Fin (n + 1), (n.choose j.1 : ℝ) * C1 j * C2 j
    refine ⟨M, B, Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC1 j)) (hC2 j), fun Z => ?_⟩
    rw [hprod_eq, Finset.prod_insert hi]
    refine (norm_iteratedFDeriv_mul_le hf_cd ih.1 Z (by simp)).trans ?_
    rw [← Fin.sum_univ_eq_sum_range, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 := hb1 j Z
    have h2 := hb2 j Z
    have hpow : (1 + ‖Z‖) ^ (m1 j + m2 j) ≤ (1 + ‖Z‖) ^ M :=
      pow_le_pow_right₀ (by linarith [norm_nonneg Z])
        (Finset.le_sup (f := fun k : Fin (n + 1) => m1 k + m2 k) (Finset.mem_univ j))
    calc (n.choose j.1 : ℝ) * ‖iteratedFDeriv ℝ j.1 (fun x : V d => (Real.exp (-(x i) ^ 2 / 2) : ℂ)) Z‖ *
            ‖iteratedFDeriv ℝ (n - j.1) (fun x : V d => ∏ k ∈ s, (Real.exp (-(x k) ^ 2 / 2) : ℂ)) Z‖
        ≤ (n.choose j.1 : ℝ) * (C1 j * (1 + ‖Z‖) ^ (m1 j) * Real.exp (-(Z i) ^ 2 / 2)) *
            (C2 j * (1 + ‖Z‖) ^ (m2 j) * ∏ k ∈ s, Real.exp (-(Z k) ^ 2 / 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2
            (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
              (mul_nonneg (mul_nonneg (hC1 j) (by positivity)) (Real.exp_pos _).le))
      _ = (n.choose j.1 : ℝ) * C1 j * C2 j * (1 + ‖Z‖) ^ (m1 j + m2 j) *
            (Real.exp (-(Z i) ^ 2 / 2) * ∏ k ∈ s, Real.exp (-(Z k) ^ 2 / 2)) := by
          rw [pow_add]; ring
      _ ≤ (n.choose j.1 : ℝ) * C1 j * C2 j * (1 + ‖Z‖) ^ M *
            (Real.exp (-(Z i) ^ 2 / 2) * ∏ k ∈ s, Real.exp (-(Z k) ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC1 j)) (hC2 j)))
            (mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))

/-- The `L²`-normalized Euclidean Gaussian `Z ↦ π^{-d/4} exp(-‖Z‖²/2)` as a Schwartz function. -/
def gaussSchwartz : 𝓢(V d, ℂ) where
  toFun Z := (gauss Z : ℂ)
  smooth' := Complex.ofRealCLM.contDiff.comp gauss_contDiff
  decay' k n := by
    have hprod_all := norm_iteratedFDeriv_prod_exp_neg_half_sq (d := d) Finset.univ
    obtain ⟨m, C, hC, hb⟩ := hprod_all.2 n
    have hprod_r : ∀ Z : V d, (∏ i : Fin d, Real.exp (-(Z i) ^ 2 / 2)) = Real.exp (-‖Z‖ ^ 2 / 2) := fun Z => by
      rw [← Real.exp_sum]; congr 1
      rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_div, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Real.norm_eq_abs, sq_abs]
    have hprod_eq : (fun Z : V d => ∏ i : Fin d, (Real.exp (-(Z i) ^ 2 / 2) : ℂ)) =
        fun Z => (Real.exp (-‖Z‖ ^ 2 / 2) : ℂ) := by
      ext Z
      rw [show (∏ i : Fin d, (Real.exp (-(Z i) ^ 2 / 2) : ℂ)) =
        ((∏ i : Fin d, Real.exp (-(Z i) ^ 2 / 2) : ℝ) : ℂ) from (Complex.ofReal_prod _ _).symm, hprod_r Z]
    let c₀ : ℝ := Real.pi ^ (-(d : ℝ) / 4)
    have hc₀ : 0 ≤ c₀ := Real.rpow_nonneg Real.pi_pos.le _
    let N : ℕ := k + m + 1
    let B : ℝ := (c₀ * C) * (2 ^ (k + m) * ((2 : ℝ) ^ N * (Nat.factorial N : ℝ) + 1))
    refine ⟨B, fun Z => ?_⟩
    have hderiv_bound : ‖iteratedFDeriv ℝ n (fun x : V d => (gauss x : ℂ)) Z‖ ≤
        (c₀ * C) * (1 + ‖Z‖) ^ m * Real.exp (-‖Z‖ ^ 2 / 2) := by
      have hgauss_smul : (fun x : V d => (gauss x : ℂ)) =
          ((c₀ : ℂ) • fun x : V d => ∏ i : Fin d, (Real.exp (-(x i) ^ 2 / 2) : ℂ)) := by
        ext x; unfold gauss
        change ((c₀ * Real.exp (-‖x‖ ^ 2 / 2) : ℝ) : ℂ) = (c₀ : ℂ) * ∏ i : Fin d, (Real.exp (-(x i) ^ 2 / 2) : ℂ)
        rw [Complex.ofReal_mul, congrFun hprod_eq x]
      rw [hgauss_smul, iteratedFDeriv_const_smul_apply (hprod_all.1.contDiffAt.of_le (by simp)),
        norm_smul, Complex.norm_real, Real.norm_of_nonneg hc₀]
      have h1 := hb Z
      rw [hprod_r Z] at h1
      calc c₀ * ‖iteratedFDeriv ℝ n (fun x : V d => ∏ i : Fin d, (Real.exp (-(x i) ^ 2 / 2) : ℂ)) Z‖
          ≤ c₀ * (C * (1 + ‖Z‖) ^ m * Real.exp (-‖Z‖ ^ 2 / 2)) := mul_le_mul_of_nonneg_left h1 hc₀
        _ = (c₀ * C) * (1 + ‖Z‖) ^ m * Real.exp (-‖Z‖ ^ 2 / 2) := by ring
    have hC0 : 0 ≤ c₀ * C := mul_nonneg hc₀ hC
    have h1 : ‖Z‖ ^ k * ‖iteratedFDeriv ℝ n (fun x : V d => (gauss x : ℂ)) Z‖ ≤
        (c₀ * C) * ((1 + ‖Z‖) ^ (k + m) * Real.exp (-‖Z‖ ^ 2 / 2)) := by
      have hz1 : ‖Z‖ ^ k ≤ (1 + ‖Z‖) ^ k := pow_le_pow_left₀ (norm_nonneg _) (by linarith) k
      calc ‖Z‖ ^ k * ‖iteratedFDeriv ℝ n (fun x : V d => (gauss x : ℂ)) Z‖
          ≤ (1 + ‖Z‖) ^ k * ((c₀ * C) * (1 + ‖Z‖) ^ m * Real.exp (-‖Z‖ ^ 2 / 2)) :=
            mul_le_mul hz1 hderiv_bound (norm_nonneg _) (by positivity)
        _ = (c₀ * C) * ((1 + ‖Z‖) ^ (k + m) * Real.exp (-‖Z‖ ^ 2 / 2)) := by rw [pow_add]; ring
    have hexp_bound : (1 + ‖Z‖) ^ (k + m) * Real.exp (-‖Z‖ ^ 2 / 2) ≤
        2 ^ (k + m) * ((2 : ℝ) ^ N * (Nat.factorial N : ℝ) + 1) := by
      by_cases hz : ‖Z‖ ≤ 1
      · have h1z : (1 + ‖Z‖) ^ (k + m) ≤ 2 ^ (k + m) :=
          pow_le_pow_left₀ (by positivity) (by linarith) _
        have he1 : Real.exp (-‖Z‖ ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖Z‖])
        have hpos : (1 : ℝ) ≤ (2 : ℝ) ^ N * (Nat.factorial N : ℝ) + 1 := by
          have : (0 : ℝ) ≤ (2 : ℝ) ^ N * (Nat.factorial N : ℝ) := by positivity
          linarith
        calc (1 + ‖Z‖) ^ (k + m) * Real.exp (-‖Z‖ ^ 2 / 2)
            ≤ 2 ^ (k + m) * 1 := mul_le_mul h1z he1 (Real.exp_pos _).le (by positivity)
          _ ≤ 2 ^ (k + m) * ((2 : ℝ) ^ N * (Nat.factorial N : ℝ) + 1) :=
              mul_le_mul_of_nonneg_left hpos (by positivity)
      · push Not at hz
        have h1z : (1 + ‖Z‖) ^ (k + m) ≤ (2 * ‖Z‖) ^ (k + m) :=
          pow_le_pow_left₀ (by positivity) (by linarith) _
        have hpow_le : ‖Z‖ ^ (k + m) ≤ (‖Z‖ ^ 2) ^ N := by
          rw [← pow_mul]
          exact pow_le_pow_right₀ hz.le (by omega)
        have hser := Real.pow_div_factorial_le_exp (‖Z‖ ^ 2 / 2) (by positivity) N
        have hexp_inv : Real.exp (-‖Z‖ ^ 2 / 2) = (Real.exp (‖Z‖ ^ 2 / 2))⁻¹ := by
          rw [neg_div, Real.exp_neg]
        have hfac : (‖Z‖ ^ 2) ^ N * Real.exp (-‖Z‖ ^ 2 / 2) ≤ (2 : ℝ) ^ N * (Nat.factorial N : ℝ) := by
          rw [hexp_inv, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
          have hmul : (‖Z‖ ^ 2 / 2) ^ N ≤ Real.exp (‖Z‖ ^ 2 / 2) * (Nat.factorial N : ℝ) :=
            (div_le_iff₀ (by positivity)).mp hser
          rw [div_pow] at hmul
          have hmul2 := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ N)).mp hmul
          linarith
        calc
          (1 + ‖Z‖) ^ (k + m) * Real.exp (-‖Z‖ ^ 2 / 2)
              ≤ (2 * ‖Z‖) ^ (k + m) * Real.exp (-‖Z‖ ^ 2 / 2) :=
                mul_le_mul_of_nonneg_right h1z (Real.exp_pos _).le
          _ = 2 ^ (k + m) * (‖Z‖ ^ (k + m) * Real.exp (-‖Z‖ ^ 2 / 2)) := by rw [mul_pow]; ring
          _ ≤ 2 ^ (k + m) * ((‖Z‖ ^ 2) ^ N * Real.exp (-‖Z‖ ^ 2 / 2)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le) (by positivity)
          _ ≤ 2 ^ (k + m) * ((2 : ℝ) ^ N * (Nat.factorial N : ℝ)) :=
                mul_le_mul_of_nonneg_left hfac (by positivity)
          _ ≤ 2 ^ (k + m) * ((2 : ℝ) ^ N * (Nat.factorial N : ℝ) + 1) := by
                gcongr; linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hexp_bound hC0)

@[simp]
theorem gaussSchwartz_apply (Z : V d) : gaussSchwartz Z = (gauss Z : ℂ) := rfl

/-- Exact Fourier transform of `gaussSchwartz`:
`𝓕 gaussSchwartz ξ = (2π)^{d/2} * gauss (2π • ξ)`. -/
theorem fourier_gaussSchwartz (ξ : V d) :
    𝓕 (gaussSchwartz (d := d)) ξ =
      (((2 * Real.pi) ^ ((d : ℝ) / 2) * gauss ((2 * Real.pi) • ξ) : ℝ) : ℂ) := by
  rw [SchwartzMap.fourier_coe]
  have hfun : (gaussSchwartz (d := d) : V d → ℂ) =
      fun v => ((Real.pi ^ (-(d : ℝ) / 4) : ℝ) : ℂ) • Complex.exp (-(1 / 2 : ℂ) * (‖v‖ : ℂ) ^ 2) := by
    ext v
    simp only [gaussSchwartz_apply, gauss, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_exp]
    congr 2
    push_cast
    ring
  have hsmul : 𝓕 (fun v : V d => ((Real.pi ^ (-(d : ℝ) / 4) : ℝ) : ℂ) •
        Complex.exp (-(1 / 2 : ℂ) * (‖v‖ : ℂ) ^ 2)) ξ =
      ((Real.pi ^ (-(d : ℝ) / 4) : ℝ) : ℂ) •
        𝓕 (fun v : V d => Complex.exp (-(1 / 2 : ℂ) * (‖v‖ : ℂ) ^ 2)) ξ := by
    rw [Real.fourier_eq, Real.fourier_eq, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only
    rw [smul_comm]
  rw [hfun, hsmul,
    _root_.fourier_gaussian_innerProductSpace (b := (1 / 2 : ℂ)) (by norm_num) ξ]
  rw [finrank_euclideanSpace_fin]
  have hbase : (Real.pi / (1 / 2 : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
  rw [hbase, smul_eq_mul]
  have hrpow : (((2 * Real.pi : ℝ) : ℂ)) ^ ((d : ℂ) / 2) = (((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by
    rw [show ((d : ℂ) / 2) = (((d : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  rw [hrpow]
  have hexp : Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / (1 / 2 : ℂ)) =
      (Real.exp (-‖(2 * Real.pi) • ξ‖ ^ 2 / 2) : ℂ) := by
    rw [Complex.ofReal_exp, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    congr 1
    push_cast
    ring
  rw [hexp]
  unfold gauss
  push_cast
  ring

/-! ## Section 2: Free Schrödinger propagator `freeEvol τ = exp(i τ Δ)` on `𝓢(V d, ℂ)` -/

/-- Free Schrödinger Fourier multiplier `ξ ↦ exp(-4 π² i τ ‖ξ‖²)`. -/
def freePhase (τ : ℝ) (ξ : V d) : ℂ :=
  Complex.exp (Complex.I * ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) : ℂ))

theorem norm_freePhase (τ : ℝ) (ξ : V d) : ‖freePhase τ ξ‖ = 1 := by
  unfold freePhase
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

theorem freePhase_zero (ξ : V d) : freePhase 0 ξ = 1 := by
  simp [freePhase]

theorem freePhase_add (τ₁ τ₂ : ℝ) (ξ : V d) :
    freePhase (τ₁ + τ₂) ξ = freePhase τ₁ ξ * freePhase τ₂ ξ := by
  unfold freePhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem freePhase_hasTemperateGrowth (τ : ℝ) : (freePhase (d := d) τ).HasTemperateGrowth := by
  refine hasTemperateGrowth_cexp_I_comp ?_
  have h1 : (fun ξ : V d => -(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2)) =
      fun ξ => (-(4 * Real.pi ^ 2 * τ)) * ‖ξ‖ ^ 2 := by ext ξ; ring
  rw [h1]
  exact (Function.HasTemperateGrowth.const _).mul (Function.hasTemperateGrowth_norm_sq (V d))

/-- Exact free Schrödinger propagator `𝒰(τ) = exp(i τ Δ)` on `𝓢(V d, ℂ)`. -/
def freeEvol (τ : ℝ) : 𝓢(V d, ℂ) →L[ℂ] 𝓢(V d, ℂ) :=
  ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (LinearIsometryEquiv.neg ℝ (E := V d)).toContinuousLinearEquiv).comp
    (SchwartzMap.fourierTransformCLM ℂ)).comp
    ((SchwartzMap.smulLeftCLM ℂ (freePhase τ)).comp
      (SchwartzMap.fourierTransformCLM ℂ))

theorem freeEvol_apply (τ : ℝ) (F : 𝓢(V d, ℂ)) :
    freeEvol τ F = 𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (freePhase τ) (𝓕 F)) := by
  ext Z
  simp only [freeEvol, ContinuousLinearMap.comp_apply, SchwartzMap.fourierTransformCLM_apply,
    SchwartzMap.fourierInv_apply_eq]

theorem fourier_freeEvol (τ : ℝ) (F : 𝓢(V d, ℂ)) :
    𝓕 (freeEvol τ F) = SchwartzMap.smulLeftCLM ℂ (freePhase τ) (𝓕 F) := by
  rw [freeEvol_apply, FourierTransform.fourier_fourierInv_eq]

theorem fourier_freeEvol_apply (τ : ℝ) (F : 𝓢(V d, ℂ)) (ξ : V d) :
    𝓕 (freeEvol τ F) ξ = freePhase τ ξ * 𝓕 F ξ := by
  rw [fourier_freeEvol, SchwartzMap.smulLeftCLM_apply_apply (freePhase_hasTemperateGrowth τ), smul_eq_mul]

theorem freeEvol_zero (F : 𝓢(V d, ℂ)) : freeEvol 0 F = F := by
  rw [freeEvol_apply]
  have h1 : SchwartzMap.smulLeftCLM ℂ (freePhase (d := d) 0) (𝓕 F) = 𝓕 F := by
    ext ξ
    rw [SchwartzMap.smulLeftCLM_apply_apply (freePhase_hasTemperateGrowth 0), freePhase_zero, one_smul]
  rw [h1, FourierTransform.fourierInv_fourier_eq]

theorem freeEvol_add (τ₁ τ₂ : ℝ) (F : 𝓢(V d, ℂ)) :
    freeEvol (τ₁ + τ₂) F = freeEvol τ₁ (freeEvol τ₂ F) := by
  rw [freeEvol_apply, freeEvol_apply, fourier_freeEvol]
  congr 1
  ext ξ
  rw [SchwartzMap.smulLeftCLM_apply_apply (freePhase_hasTemperateGrowth _),
    SchwartzMap.smulLeftCLM_apply_apply (freePhase_hasTemperateGrowth _),
    SchwartzMap.smulLeftCLM_apply_apply (freePhase_hasTemperateGrowth _),
    smul_eq_mul, smul_eq_mul, smul_eq_mul, freePhase_add, mul_assoc]

/-- Exact `L²` inner product invariance (unitarity) of `freeEvol τ`. -/
theorem inner_L2_freeEvol (τ : ℝ) (F G : 𝓢(V d, ℂ)) :
    (∫ Z : V d, inner ℂ (freeEvol τ F Z) (freeEvol τ G Z)) =
      ∫ Z : V d, inner ℂ (F Z) (G Z) := by
  rw [← SchwartzMap.integral_inner_fourier_fourier (freeEvol τ F) (freeEvol τ G),
    ← SchwartzMap.integral_inner_fourier_fourier F G]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [fourier_freeEvol_apply, fourier_freeEvol_apply]
  simp only [RCLike.inner_apply, map_mul, mul_assoc]
  rw [mul_left_comm (freePhase τ ξ), ← mul_assoc (freePhase τ ξ), Complex.mul_conj',
    norm_freePhase, Complex.ofReal_one, one_pow, one_mul]

/-- Exact `L²` norm preservation of `freeEvol τ`. -/
theorem norm_L2_sq_freeEvol (τ : ℝ) (F : 𝓢(V d, ℂ)) :
    (∫ Z : V d, ‖freeEvol τ F Z‖ ^ 2) = ∫ Z : V d, ‖F Z‖ ^ 2 := by
  rw [← SchwartzMap.integral_norm_sq_fourier (freeEvol τ F),
    ← SchwartzMap.integral_norm_sq_fourier F]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [fourier_freeEvol_apply, norm_mul, norm_freePhase, one_mul]

/-- `freeEvol τ` commutes exactly with every directional derivative `∂_{v}`. -/
theorem lineDerivOp_freeEvol (τ : ℝ) (v : V d) (F : 𝓢(V d, ℂ)) :
    ∂_{v} (freeEvol τ F) = freeEvol τ (∂_{v} F) := by
  rw [freeEvol_apply, freeEvol_apply, SchwartzMap.lineDerivOp_fourierInv_eq,
    SchwartzMap.fourier_lineDerivOp_eq]
  congr 1
  ext ξ
  have hin_tg : (fun x : V d => inner ℝ x v).HasTemperateGrowth :=
    ((innerSL ℝ).flip v).hasTemperateGrowth
  simp only [smul_apply, SchwartzMap.smulLeftCLM_apply_apply hin_tg,
    SchwartzMap.smulLeftCLM_apply_apply (freePhase_hasTemperateGrowth τ),
    smul_eq_mul, Complex.real_smul]
  ring

/-- Helper: directional derivative of `smulLeftCLM ℂ g F` via Leibniz rule. -/
theorem lineDerivOp_smulLeftCLM {g : V d → ℂ} (hg : g.HasTemperateGrowth)
    (v : V d) (F : 𝓢(V d, ℂ)) :
    ∂_{v} (SchwartzMap.smulLeftCLM ℂ g F) =
      SchwartzMap.smulLeftCLM ℂ (fun x => fderiv ℝ g x v) F +
      SchwartzMap.smulLeftCLM ℂ g (∂_{v} F) := by
  have hdg : (fun x : V d => fderiv ℝ g x v).HasTemperateGrowth :=
    (ContinuousLinearMap.apply ℝ ℂ v).hasTemperateGrowth.comp (hasTemperateGrowth_fderiv hg)
  ext x
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, add_apply,
    SchwartzMap.smulLeftCLM_apply_apply hdg, SchwartzMap.smulLeftCLM_apply_apply hg,
    SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have h1 : HasFDerivAt (fun y : V d => g y * F y)
      ((g x) • fderiv ℝ F x + (F x) • fderiv ℝ g x) x := by
    have ha := (hg.1.differentiable (by simp) x).hasFDerivAt
    have hb := (F.smooth ⊤ |>.differentiable (by simp) x).hasFDerivAt
    exact ha.mul hb
  have hfun : (SchwartzMap.smulLeftCLM ℂ g F : V d → ℂ) = fun y => g y * F y := by
    ext y; rw [SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul]
  rw [hfun, h1.fderiv]
  simp
  ring

/-- Exact Heisenberg position commutation:
`⟨Z, v⟩ (𝒰(τ) F) = 𝒰(τ) (⟨Z, v⟩ F - 2 i τ ∂_{v} F)`. -/
theorem mul_inner_freeEvol (τ : ℝ) (v : V d) (F : 𝓢(V d, ℂ)) :
    SchwartzMap.smulLeftCLM ℂ (fun x : V d => (inner ℝ x v : ℂ)) (freeEvol τ F) =
      freeEvol τ (SchwartzMap.smulLeftCLM ℂ (fun x : V d => (inner ℝ x v : ℂ)) F -
        (2 * Complex.I * τ) • ∂_{v} F) := by
  have hin_tg : (fun x : V d => inner ℝ x v).HasTemperateGrowth :=
    ((innerSL ℝ).flip v).hasTemperateGrowth
  have hinC_tg : (fun x : V d => (inner ℝ x v : ℂ)).HasTemperateGrowth :=
    Complex.ofRealCLM.hasTemperateGrowth.comp hin_tg
  have hsmul_eq : ∀ H : 𝓢(V d, ℂ),
      SchwartzMap.smulLeftCLM ℂ (fun x : V d => (inner ℝ x v : ℂ)) H =
      SchwartzMap.smulLeftCLM ℂ (inner ℝ · v) H := fun H => by
    ext x
    rw [SchwartzMap.smulLeftCLM_apply_apply hinC_tg, SchwartzMap.smulLeftCLM_apply_apply hin_tg,
      smul_eq_mul, Complex.real_smul]
  -- Apply `fourierInv_lineDerivOp_eq` to `G = freePhase τ * 𝓕 F`
  let G : 𝓢(V d, ℂ) := SchwartzMap.smulLeftCLM ℂ (freePhase τ) (𝓕 F)
  have hinv := SchwartzMap.fourierInv_lineDerivOp_eq G v
  have hdphase : ∀ ξ : V d, fderiv ℝ (freePhase τ) ξ v =
      (-8 * Real.pi ^ 2 * Complex.I * τ * (inner ℝ ξ v : ℂ)) * freePhase τ ξ := by
    intro ξ
    have hsq : HasFDerivAt (fun x : V d => ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ ξ) ξ := by
      have h1 : (fun x : V d => ‖x‖ ^ 2) = fun x => inner ℝ x x :=
        funext fun x => (real_inner_self_eq_norm_sq x).symm
      rw [h1]
      refine ((hasFDerivAt_id ξ).inner ℝ (hasFDerivAt_id ξ)).congr_fderiv ?_
      ext w; simp [innerSL_apply_apply, real_inner_comm, two_smul]
    have harg : HasFDerivAt (fun x : V d => Complex.I * ((-(4 * Real.pi ^ 2 * τ * ‖x‖ ^ 2) : ℝ) : ℂ))
        ((-8 * Real.pi ^ 2 * Complex.I * τ : ℂ) • (Complex.ofRealCLM.comp (innerSL ℝ ξ))) ξ := by
      have h1 := ((hsq.const_mul (4 * Real.pi ^ 2 * τ)).neg)
      have h2 := (Complex.ofRealCLM.hasFDerivAt.comp ξ h1).const_mul Complex.I
      refine h2.congr_fderiv ?_
      ext w
      simp [Complex.ofRealCLM_apply, innerSL_apply_apply]
      ring
    have hexp := harg.cexp
    change fderiv ℝ (fun x : V d => Complex.exp (Complex.I * ((-(4 * Real.pi ^ 2 * τ * ‖x‖ ^ 2) : ℝ) : ℂ))) ξ v = _
    rw [hexp.fderiv]
    simp [Complex.ofRealCLM_apply, innerSL_apply_apply, freePhase]
    ring
  have h2pi_ne : (-(2 * Real.pi * Complex.I) : ℂ) ≠ 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    simp [hpi, Complex.I_ne_zero]
  have hG_deriv : ∂_{v} G =
      (-(2 * Real.pi * Complex.I) : ℂ) •
        SchwartzMap.smulLeftCLM ℂ (freePhase τ)
          (𝓕 (SchwartzMap.smulLeftCLM ℂ (fun x : V d => (inner ℝ x v : ℂ)) F -
            (2 * Complex.I * τ) • ∂_{v} F)) := by
    dsimp only [G]
    rw [lineDerivOp_smulLeftCLM (freePhase_hasTemperateGrowth τ) v (𝓕 F),
      SchwartzMap.lineDerivOp_fourier_eq F v]
    have hF_lin : 𝓕 (SchwartzMap.smulLeftCLM ℂ (fun x : V d => (inner ℝ x v : ℂ)) F -
          (2 * Complex.I * τ) • ∂_{v} F) =
        𝓕 (SchwartzMap.smulLeftCLM ℂ (inner ℝ · v) F) -
          (2 * Complex.I * τ) • ((2 * Real.pi * Complex.I) • SchwartzMap.smulLeftCLM ℂ (inner ℝ · v) (𝓕 F)) := by
      rw [hsmul_eq F, ← SchwartzMap.fourierTransformCLM_apply (𝕜 := ℂ),
        map_sub, map_smul, SchwartzMap.fourierTransformCLM_apply,
        SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_lineDerivOp_eq]
    rw [hF_lin]
    ext ξ
    have hdg_tg : (fun x : V d => fderiv ℝ (freePhase τ) x v).HasTemperateGrowth :=
      (ContinuousLinearMap.apply ℝ ℂ v).hasTemperateGrowth.comp
        (hasTemperateGrowth_fderiv (freePhase_hasTemperateGrowth τ))
    have hneg_fourier : 𝓕 ((-(2 * Real.pi * Complex.I) : ℂ) • SchwartzMap.smulLeftCLM ℂ (inner ℝ · v) F) =
        (-(2 * Real.pi * Complex.I) : ℂ) • 𝓕 (SchwartzMap.smulLeftCLM ℂ (inner ℝ · v) F) := by
      rw [← SchwartzMap.fourierTransformCLM_apply (𝕜 := ℂ), map_smul, SchwartzMap.fourierTransformCLM_apply]
    simp only [hneg_fourier, add_apply, sub_apply, smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply hdg_tg,
      SchwartzMap.smulLeftCLM_apply_apply (freePhase_hasTemperateGrowth τ),
      SchwartzMap.smulLeftCLM_apply_apply hin_tg, hdphase ξ, smul_eq_mul, Complex.real_smul]
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    linear_combination
      -(8 * Real.pi ^ 2 * τ * (inner ℝ ξ v : ℂ) * freePhase τ ξ * 𝓕 F ξ) * hI3
  have hinv_smul : 𝓕⁻ (∂_{v} G) =
      (-(2 * Real.pi * Complex.I) : ℂ) •
        𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (freePhase τ)
          (𝓕 (SchwartzMap.smulLeftCLM ℂ (fun x : V d => (inner ℝ x v : ℂ)) F -
            (2 * Complex.I * τ) • ∂_{v} F))) := by
    rw [hG_deriv]
    ext Z
    simp only [SchwartzMap.fourierInv_apply_eq,
      ← SchwartzMap.fourierTransformCLM_apply (𝕜 := ℂ), map_smul]
  rw [hinv_smul] at hinv
  have hcancel : SchwartzMap.smulLeftCLM ℂ (inner ℝ · v) (𝓕⁻ G) =
      𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (freePhase τ)
        (𝓕 (SchwartzMap.smulLeftCLM ℂ (fun x : V d => (inner ℝ x v : ℂ)) F -
          (2 * Complex.I * τ) • ∂_{v} F))) :=
    smul_right_injective (𝓢(V d, ℂ)) h2pi_ne hinv.symm
  rw [hsmul_eq (freeEvol τ F), freeEvol_apply, freeEvol_apply]
  exact hcancel

/-- Exact time derivative PDE `∂_τ (𝒰(τ) F) = i Δ (𝒰(τ) F)` pointwise on `V d`. -/
theorem hasDerivAt_freeEvol (F : 𝓢(V d, ℂ)) (Z : V d) (τ : ℝ) :
    HasDerivAt (fun s : ℝ => freeEvol s F Z)
      (Complex.I * lap (fun x => freeEvol τ F x) Z) τ := by
  -- Express freeEvol s F Z as an explicit Fourier inverse integral over ξ
  have hval : ∀ s : ℝ, freeEvol s F Z =
      ∫ ξ : V d, Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ Z : ℝ) : ℂ)) *
        (freePhase s ξ * 𝓕 F ξ) := fun s => by
    rw [freeEvol_apply, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [SchwartzMap.smulLeftCLM_apply_apply (freePhase_hasTemperateGrowth s), smul_eq_mul,
      Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    congr 2
    push_cast
    rw [real_inner_comm]
    ring
  simp_rw [hval]
  -- Evaluate i * lap (freeEvol τ F) Z as the differentiated Fourier integral
  have hlap_eq : Complex.I * lap (fun x => freeEvol τ F x) Z =
      ∫ ξ : V d, Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ Z : ℝ) : ℂ)) *
        ((-4 * Real.pi ^ 2 * Complex.I * (‖ξ‖ ^ 2 : ℂ)) * freePhase τ ξ * 𝓕 F ξ) := by
    have hlap_sum : lap (fun x => freeEvol τ F x) Z =
        ∑ i : Fin d, ∂_{axis i} (∂_{axis i} (freeEvol τ F)) Z := by
      rw [lap_eq_sum_partialAt ((freeEvol τ F).smooth ⊤) Z]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
      unfold partialAt
      congr 1
    have hcoord2 : ∀ i : Fin d,
        ∂_{axis i} (∂_{axis i} (freeEvol τ F)) Z =
          ∫ ξ : V d, Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ Z : ℝ) : ℂ)) *
            ((-4 * Real.pi ^ 2 * ((inner ℝ ξ (axis i) : ℝ) : ℂ) ^ 2) * freePhase τ ξ * 𝓕 F ξ) := by
      intro i
      have hin_tg : (fun x : V d => inner ℝ x (axis i)).HasTemperateGrowth :=
        ((innerSL ℝ).flip (axis i)).hasTemperateGrowth
      rw [freeEvol_apply, SchwartzMap.lineDerivOp_fourierInv_eq, SchwartzMap.lineDerivOp_fourierInv_eq,
        SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only
      have harg : (𝐞 (inner ℝ ξ Z) : ℂ) =
          Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ Z : ℝ) : ℂ)) := by
        rw [Real.fourierChar_apply]; congr 1; push_cast; ring
      rw [Circle.smul_def, harg]
      simp only [smul_apply, SchwartzMap.smulLeftCLM_apply_apply hin_tg,
        SchwartzMap.smulLeftCLM_apply_apply (freePhase_hasTemperateGrowth τ),
        smul_eq_mul, Complex.real_smul]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination (4 * Real.pi ^ 2 * ((inner ℝ ξ (axis i) : ℝ) : ℂ) ^ 2 *
        Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ Z : ℝ) : ℂ)) *
        freePhase τ ξ * 𝓕 F ξ) * hI2
    have hint_i : ∀ i : Fin d, Integrable (fun ξ : V d =>
        Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ Z : ℝ) : ℂ)) *
          ((-4 * Real.pi ^ 2 * ((inner ℝ ξ (axis i) : ℝ) : ℂ) ^ 2) * freePhase τ ξ * 𝓕 F ξ)) volume := by
      intro i
      refine (((𝓕 F).integrable_pow_mul volume 2).const_mul (4 * Real.pi ^ 2)).mono' ?_ ?_
      · exact (by unfold freePhase; fun_prop : Continuous fun ξ : V d =>
          Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ Z : ℝ) : ℂ)) *
            ((-4 * Real.pi ^ 2 * ((inner ℝ ξ (axis i) : ℝ) : ℂ) ^ 2) * freePhase τ ξ * 𝓕 F ξ)).aestronglyMeasurable
      · refine Eventually.of_forall fun ξ => ?_
        rw [norm_mul, norm_mul, norm_mul,
          show Complex.I * ((2 * Real.pi * inner ℝ ξ Z : ℝ) : ℂ) =
            ((2 * Real.pi * inner ℝ ξ Z : ℝ) : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, one_mul, norm_freePhase, mul_one, norm_mul,
          norm_mul, norm_neg, norm_pow, norm_pow, Complex.norm_ofNat, Complex.norm_real,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]
        have hcs : |inner ℝ ξ (axis i)| ^ 2 ≤ ‖ξ‖ ^ 2 := by
          have h1 := abs_real_inner_le_norm ξ (axis i)
          have ha1 : ‖axis i‖ = 1 := by simp [axis]
          rw [ha1, mul_one] at h1
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        calc 4 * Real.pi ^ 2 * |inner ℝ ξ (axis i)| ^ 2 * ‖𝓕 F ξ‖
            ≤ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 F ξ‖ := by gcongr
          _ = 4 * Real.pi ^ 2 * (‖ξ‖ ^ 2 * ‖𝓕 F ξ‖) := by ring
    rw [hlap_sum]
    simp_rw [hcoord2]
    rw [← integral_finsetSum _ (fun i _ => hint_i i), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    have hnorm_sum : (∑ i : Fin d, ((inner ℝ ξ (axis i) : ℝ) : ℂ) ^ 2) = (‖ξ‖ ^ 2 : ℂ) := by
      have hR : (∑ i : Fin d, (inner ℝ ξ (axis i)) ^ 2) = ‖ξ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hax : inner ℝ ξ (axis i) = ξ i := by
          simp [axis, EuclideanSpace.inner_single_right]
        rw [hax, Real.norm_eq_abs, sq_abs]
      have hC := congrArg (fun r : ℝ => (r : ℂ)) hR
      push_cast at hC
      exact hC
    have hfac : (∑ i : Fin d,
          Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ Z : ℝ) : ℂ)) *
            ((-4 * Real.pi ^ 2 * ((inner ℝ ξ (axis i) : ℝ) : ℂ) ^ 2) * freePhase τ ξ * 𝓕 F ξ)) =
        Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ Z : ℝ) : ℂ)) *
          ((-4 * Real.pi ^ 2 * (∑ i : Fin d, ((inner ℝ ξ (axis i) : ℝ) : ℂ) ^ 2)) * freePhase τ ξ * 𝓕 F ξ) := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    rw [hfac, hnorm_sum]
    ring
  rw [hlap_eq]
  -- Apply Leibniz rule `hasDerivAt_integral_of_dominated_loc_of_deriv_le`
  let G : ℝ → V d → ℂ := fun s ξ =>
    Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ Z : ℝ) : ℂ)) * (freePhase s ξ * 𝓕 F ξ)
  let G' : ℝ → V d → ℂ := fun s ξ =>
    Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ Z : ℝ) : ℂ)) *
      ((-4 * Real.pi ^ 2 * Complex.I * (‖ξ‖ ^ 2 : ℂ)) * freePhase s ξ * 𝓕 F ξ)
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Ioo (τ - 1) (τ + 1)) (F := G) (F' := G')
    (bound := fun ξ : V d => 4 * Real.pi ^ 2 * (‖ξ‖ ^ 2 * ‖𝓕 F ξ‖))
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun s =>
      (by unfold G freePhase; fun_prop : Continuous fun ξ : V d => G s ξ).aestronglyMeasurable)
    (by
      refine (𝓕 F).integrable.norm.mono'
        (by unfold G freePhase; fun_prop : Continuous fun ξ : V d => G τ ξ).aestronglyMeasurable
        (Eventually.of_forall fun ξ => ?_)
      dsimp only [G]
      rw [norm_mul, norm_mul,
        show Complex.I * ((2 * Real.pi * inner ℝ ξ Z : ℝ) : ℂ) =
          ((2 * Real.pi * inner ℝ ξ Z : ℝ) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, norm_freePhase, one_mul])
    ((by dsimp only [G']; unfold freePhase; fun_prop : Continuous fun ξ : V d => G' τ ξ).aestronglyMeasurable)
    (Eventually.of_forall fun ξ s _ => by
      dsimp only [G']
      rw [norm_mul, norm_mul, norm_mul,
        show Complex.I * ((2 * Real.pi * inner ℝ ξ Z : ℝ) : ℂ) =
          ((2 * Real.pi * inner ℝ ξ Z : ℝ) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, norm_freePhase, mul_one, norm_mul, norm_mul,
        norm_mul, norm_neg, norm_pow, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
        mul_one, Real.norm_of_nonneg Real.pi_pos.le, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _)]
      exact le_of_eq (by ring))
    (((𝓕 F).integrable_pow_mul volume 2).const_mul (4 * Real.pi ^ 2))
    (Eventually.of_forall fun ξ s _ => by
      dsimp only [G, G']
      have hph : HasDerivAt (fun r : ℝ => freePhase r ξ)
          ((-4 * Real.pi ^ 2 * Complex.I * (‖ξ‖ ^ 2 : ℂ)) * freePhase s ξ) s := by
        unfold freePhase
        have hlin : HasDerivAt (fun r : ℝ => Complex.I * ((-(4 * Real.pi ^ 2 * r * ‖ξ‖ ^ 2) : ℝ) : ℂ))
            (-4 * Real.pi ^ 2 * Complex.I * (‖ξ‖ ^ 2 : ℂ)) s := by
          have h1 : HasDerivAt (fun r : ℝ => -(4 * Real.pi ^ 2 * r * ‖ξ‖ ^ 2))
              (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)) s := by
            have := (((hasDerivAt_id s).const_mul (4 * Real.pi ^ 2)).mul_const (‖ξ‖ ^ 2)).neg
            refine this.congr_deriv ?_; ring
          have h2 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h1).const_mul Complex.I
          refine h2.congr_deriv ?_
          simp only [Complex.ofRealCLM_apply]; push_cast; ring
        simpa [mul_comm] using hlin.cexp
      have h1 := (hph.mul_const (𝓕 F ξ)).const_mul
        (Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ Z : ℝ) : ℂ)))
      exact h1.congr_deriv (by ring))
  exact hmain.2

/-! ## Section 3: Recursive `L²` Schwartz seminorms, reflection bounds & Sobolev embedding -/

/-- Coordinate multiplication operator `X_i F(Z) = Z_i F(Z)` on `𝓢(V d, ℂ)`. -/
def coordMul (i : Fin d) : 𝓢(V d, ℂ) →L[ℂ] 𝓢(V d, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : V d => ((inner ℝ x (axis i) : ℝ) : ℂ))

/-- Coordinate differentiation operator `∂_i F = ∂_{axis i} F` on `𝓢(V d, ℂ)`. -/
def coordDeriv (i : Fin d) : 𝓢(V d, ℂ) →L[ℂ] 𝓢(V d, ℂ) :=
  LineDeriv.lineDerivOpCLM ℂ 𝓢(V d, ℂ) (axis i)

theorem coordMul_apply (i : Fin d) (F : 𝓢(V d, ℂ)) (Z : V d) :
    coordMul i F Z = ((inner ℝ Z (axis i) : ℝ) : ℂ) * F Z := by
  have htg : (fun x : V d => ((inner ℝ x (axis i) : ℝ) : ℂ)).HasTemperateGrowth :=
    Complex.ofRealCLM.hasTemperateGrowth.comp ((innerSL ℝ).flip (axis i)).hasTemperateGrowth
  rw [coordMul, SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul]

theorem coordDeriv_apply (i : Fin d) (F : 𝓢(V d, ℂ)) (Z : V d) :
    coordDeriv i F Z = fderiv ℝ F Z (axis i) := by
  change ∂_{axis i} F Z = _
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]

/-- `L²(ℝ^d)` norm of a Schwartz function. -/
def normL2S (F : 𝓢(V d, ℂ)) : ℝ := Real.sqrt (∫ Z : V d, ‖F Z‖ ^ 2)

theorem normL2S_nonneg (F : 𝓢(V d, ℂ)) : 0 ≤ normL2S F := Real.sqrt_nonneg _

theorem normL2S_sq (F : 𝓢(V d, ℂ)) : normL2S F ^ 2 = ∫ Z : V d, ‖F Z‖ ^ 2 :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

theorem normL2S_zero : normL2S (0 : 𝓢(V d, ℂ)) = 0 := by
  simp [normL2S]

theorem normL2S_smul (c : ℂ) (F : 𝓢(V d, ℂ)) : normL2S (c • F) = ‖c‖ * normL2S F := by
  unfold normL2S
  have h : (∫ Z : V d, ‖(c • F) Z‖ ^ 2) = ‖c‖ ^ 2 * ∫ Z : V d, ‖F Z‖ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun Z => ?_)
    simp [mul_pow]
  rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg c)]

theorem normL2S_add (F G : 𝓢(V d, ℂ)) : normL2S (F + G) ≤ normL2S F + normL2S G := by
  have hnorm_lp : ∀ H : 𝓢(V d, ℂ), normL2S H = ‖(H.memLp 2 (by norm_num) volume).toLp H‖ := fun H => by
    have hsq : ‖(H.memLp 2 (by norm_num) volume).toLp H‖ ^ 2 = ∫ Z : V d, ‖H Z‖ ^ 2 := by
      have h1 : ‖(H.memLp 2 (by norm_num) volume).toLp H‖ ^ 2 =
          (inner ℂ ((H.memLp 2 (by norm_num) volume).toLp H) ((H.memLp 2 (by norm_num) volume).toLp H)).re := by
        rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [h1, MeasureTheory.L2.inner_def]
      have hint := MeasureTheory.L2.integrable_inner (𝕜 := ℂ)
        ((H.memLp 2 (by norm_num) volume).toLp H) ((H.memLp 2 (by norm_num) volume).toLp H)
      rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint]
      refine integral_congr_ae ((H.memLp 2 (by norm_num) volume).coeFn_toLp.mono fun Z hZ => ?_)
      dsimp only
      rw [hZ, Complex.reCLM_apply, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
        ← Complex.ofReal_pow, Complex.ofReal_re]
    unfold normL2S
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hadd : ((F + G).memLp 2 (by norm_num) volume).toLp (F + G) =
      (F.memLp 2 (by norm_num) volume).toLp F + (G.memLp 2 (by norm_num) volume).toLp G := by
    apply Lp.ext
    filter_upwards [((F + G).memLp 2 (by norm_num) volume).coeFn_toLp,
      (F.memLp 2 (by norm_num) volume).coeFn_toLp, (G.memLp 2 (by norm_num) volume).coeFn_toLp,
      Lp.coeFn_add ((F.memLp 2 (by norm_num) volume).toLp F) ((G.memLp 2 (by norm_num) volume).toLp G)] with Z h1 h2 h3 h4
    rw [h1, h4, Pi.add_apply, h2, h3]; rfl
  rw [hnorm_lp (F + G), hnorm_lp F, hnorm_lp G, hadd]
  exact norm_add_le _ _

theorem normL2S_sub (F G : 𝓢(V d, ℂ)) : normL2S (F - G) ≤ normL2S F + normL2S G := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ G]
  have := normL2S_add F ((-1 : ℂ) • G)
  rwa [normL2S_smul, norm_neg, norm_one, one_mul] at this

theorem normL2S_freeEvol (τ : ℝ) (F : 𝓢(V d, ℂ)) : normL2S (freeEvol τ F) = normL2S F := by
  unfold normL2S
  rw [norm_L2_sq_freeEvol]

/-- Recursive `L²` Schwartz seminorm of order `k`:
- `schwartzL2 0 F = ‖F‖_{L²}`
- `schwartzL2 (k + 1) F = schwartzL2 k F + ∑ i, schwartzL2 k (X_i F) + ∑ i, schwartzL2 k (∂_i F)`. -/
def schwartzL2 : ℕ → 𝓢(V d, ℂ) → ℝ
  | 0, F => normL2S F
  | k + 1, F =>
      schwartzL2 k F + (∑ i : Fin d, schwartzL2 k (coordMul i F)) +
        (∑ i : Fin d, schwartzL2 k (coordDeriv i F))

theorem schwartzL2_nonneg (k : ℕ) (F : 𝓢(V d, ℂ)) : 0 ≤ schwartzL2 k F := by
  induction k generalizing F with
  | zero => exact normL2S_nonneg F
  | succ k ih =>
    unfold schwartzL2
    exact add_nonneg (add_nonneg (ih F) (Finset.sum_nonneg fun i _ => ih _))
      (Finset.sum_nonneg fun i _ => ih _)

theorem schwartzL2_smul (k : ℕ) (c : ℂ) (F : 𝓢(V d, ℂ)) :
    schwartzL2 k (c • F) = ‖c‖ * schwartzL2 k F := by
  induction k generalizing F with
  | zero => exact normL2S_smul c F
  | succ k ih =>
    simp only [schwartzL2, map_smul, ih, ← Finset.mul_sum]
    ring

theorem schwartzL2_add (k : ℕ) (F G : 𝓢(V d, ℂ)) :
    schwartzL2 k (F + G) ≤ schwartzL2 k F + schwartzL2 k G := by
  induction k generalizing F G with
  | zero => exact normL2S_add F G
  | succ k ih =>
    simp only [schwartzL2, map_add]
    have h1 := ih F G
    have h2 : (∑ i : Fin d, schwartzL2 k (coordMul i F + coordMul i G)) ≤
        (∑ i : Fin d, schwartzL2 k (coordMul i F)) + ∑ i : Fin d, schwartzL2 k (coordMul i G) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => ih _ _
    have h3 : (∑ i : Fin d, schwartzL2 k (coordDeriv i F + coordDeriv i G)) ≤
        (∑ i : Fin d, schwartzL2 k (coordDeriv i F)) + ∑ i : Fin d, schwartzL2 k (coordDeriv i G) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => ih _ _
    linarith

theorem schwartzL2_sub (k : ℕ) (F G : 𝓢(V d, ℂ)) :
    schwartzL2 k (F - G) ≤ schwartzL2 k F + schwartzL2 k G := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ G]
  have := schwartzL2_add k F ((-1 : ℂ) • G)
  rwa [schwartzL2_smul, norm_neg, norm_one, one_mul] at this

theorem schwartzL2_finset_sum {ι : Type*} (s : Finset ι) (k : ℕ) (f : ι → 𝓢(V d, ℂ)) :
    schwartzL2 k (∑ i ∈ s, f i) ≤ ∑ i ∈ s, schwartzL2 k (f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : schwartzL2 k (0 : 𝓢(V d, ℂ)) = 0 := by
      have := schwartzL2_smul k (0 : ℂ) (0 : 𝓢(V d, ℂ))
      simpa using this
    rw [h0]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (schwartzL2_add k _ _).trans (add_le_add le_rfl ih)

theorem schwartzL2_mono {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (F : 𝓢(V d, ℂ)) :
    schwartzL2 k₁ F ≤ schwartzL2 k₂ F := by
  induction hle with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine ih.trans ?_
    rw [schwartzL2]
    have h1 : 0 ≤ ∑ i : Fin d, schwartzL2 m (coordMul i F) := Finset.sum_nonneg fun _ _ => schwartzL2_nonneg _ _
    have h2 : 0 ≤ ∑ i : Fin d, schwartzL2 m (coordDeriv i F) := Finset.sum_nonneg fun _ _ => schwartzL2_nonneg _ _
    linarith

theorem schwartzL2_coordMul_le (k : ℕ) (i : Fin d) (F : 𝓢(V d, ℂ)) :
    schwartzL2 k (coordMul i F) ≤ schwartzL2 (k + 1) F := by
  rw [schwartzL2]
  have h1 := Finset.single_le_sum (f := fun j : Fin d => schwartzL2 k (coordMul j F))
    (fun j _ => schwartzL2_nonneg k _) (Finset.mem_univ i)
  have h0 := schwartzL2_nonneg k F
  have h2 : 0 ≤ ∑ j : Fin d, schwartzL2 k (coordDeriv j F) := Finset.sum_nonneg fun _ _ => schwartzL2_nonneg _ _
  linarith

theorem schwartzL2_coordDeriv_le (k : ℕ) (i : Fin d) (F : 𝓢(V d, ℂ)) :
    schwartzL2 k (coordDeriv i F) ≤ schwartzL2 (k + 1) F := by
  rw [schwartzL2]
  have h1 := Finset.single_le_sum (f := fun j : Fin d => schwartzL2 k (coordDeriv j F))
    (fun j _ => schwartzL2_nonneg k _) (Finset.mem_univ i)
  have h0 := schwartzL2_nonneg k F
  have h2 : 0 ≤ ∑ j : Fin d, schwartzL2 k (coordMul j F) := Finset.sum_nonneg fun _ _ => schwartzL2_nonneg _ _
  linarith

/-- **Section 11.2 Order-Preserving Free-Evolution Seminorm Bound**:
`schwartzL2 k (freeEvol τ F) ≤ (1 + 2 |τ|)^k * schwartzL2 k F` for all `k, τ, F`! -/
theorem schwartzL2_freeEvol (k : ℕ) (τ : ℝ) (F : 𝓢(V d, ℂ)) :
    schwartzL2 k (freeEvol τ F) ≤ (1 + 2 * |τ|) ^ k * schwartzL2 k F := by
  induction k generalizing F with
  | zero => simp [schwartzL2, normL2S_freeEvol]
  | succ k ih =>
    rw [schwartzL2, schwartzL2]
    have h0 := ih F
    have hD : (∑ i : Fin d, schwartzL2 k (coordDeriv i (freeEvol τ F))) ≤
        (1 + 2 * |τ|) ^ k * ∑ i : Fin d, schwartzL2 k (coordDeriv i F) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      change schwartzL2 k (∂_{axis i} (freeEvol τ F)) ≤ _
      rw [lineDerivOp_freeEvol]
      exact ih (coordDeriv i F)
    have hX : (∑ i : Fin d, schwartzL2 k (coordMul i (freeEvol τ F))) ≤
        (1 + 2 * |τ|) ^ k * ((∑ i : Fin d, schwartzL2 k (coordMul i F)) +
          2 * |τ| * ∑ i : Fin d, schwartzL2 k (coordDeriv i F)) := by
      rw [mul_add, Finset.mul_sum, ← mul_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hcomm : coordMul i (freeEvol τ F) =
          freeEvol τ (coordMul i F - (2 * Complex.I * τ) • coordDeriv i F) :=
        mul_inner_freeEvol τ (axis i) F
      rw [hcomm]
      have h1 := ih (coordMul i F - (2 * Complex.I * τ) • coordDeriv i F)
      have h2 := schwartzL2_sub k (coordMul i F) ((2 * Complex.I * τ) • coordDeriv i F)
      rw [schwartzL2_smul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 (pow_nonneg (by positivity : (0 : ℝ) ≤ 1 + 2 * |τ|) k)
      linarith
    have hpos_p : 0 ≤ (1 + 2 * |τ|) ^ k := by positivity
    have hF0 := schwartzL2_nonneg k F
    have hX0 : 0 ≤ ∑ i : Fin d, schwartzL2 k (coordMul i F) := Finset.sum_nonneg fun _ _ => schwartzL2_nonneg _ _
    have hD0 : 0 ≤ ∑ i : Fin d, schwartzL2 k (coordDeriv i F) := Finset.sum_nonneg fun _ _ => schwartzL2_nonneg _ _
    have h2t : 0 ≤ 2 * |τ| := by positivity
    have hcomb : schwartzL2 k (freeEvol τ F) + ∑ i : Fin d, schwartzL2 k (coordMul i (freeEvol τ F)) +
          ∑ i : Fin d, schwartzL2 k (coordDeriv i (freeEvol τ F)) ≤
        (1 + 2 * |τ|) ^ k * (schwartzL2 k F + ∑ i : Fin d, schwartzL2 k (coordMul i F) +
          (1 + 2 * |τ|) * ∑ i : Fin d, schwartzL2 k (coordDeriv i F)) := by
      linarith [h0, hX, hD]
    refine hcomb.trans ?_
    rw [pow_succ, mul_assoc ((1 + 2 * |τ|) ^ k)]
    refine mul_le_mul_of_nonneg_left ?_ hpos_p
    have h1 : 0 ≤ (2 * |τ|) * (schwartzL2 k F + ∑ i : Fin d, schwartzL2 k (coordMul i F)) :=
      mul_nonneg h2t (add_nonneg hF0 hX0)
    linarith

/-- **Section 11.2 Order-Preserving Quadratic-Phase Seminorm Bound**:
For ANY symmetric real quadratic phase `Q(Z) = ∑ i j, M i j * Z_i * Z_j` with `|M i j| ≤ C_M`,
multiplication by `exp(i Q(Z))` preserves every `schwartzL2 k` order with factor
`(1 + 2 * d * C_M)^k`! -/
theorem schwartzL2_quadPhase (M : Fin d → Fin d → ℝ) {C_M : ℝ} (hC : 0 ≤ C_M)
    (hM : ∀ i j, |M i j| ≤ C_M) (k : ℕ) (F : 𝓢(V d, ℂ)) :
    let E : V d → ℂ := fun Z =>
      Complex.exp (Complex.I * ((∑ i : Fin d, ∑ j : Fin d, M i j * inner ℝ Z (axis i) * inner ℝ Z (axis j) : ℝ) : ℂ))
    schwartzL2 k (SchwartzMap.smulLeftCLM ℂ E F) ≤ (1 + 2 * (d : ℝ) * C_M) ^ k * schwartzL2 k F := by
  intro E
  have hQ_tg : Function.HasTemperateGrowth
      (fun Z : V d => ∑ i : Fin d, ∑ j : Fin d, M i j * inner ℝ Z (axis i) * inner ℝ Z (axis j)) := by
    refine Function.HasTemperateGrowth.sum fun i _ => Function.HasTemperateGrowth.sum fun j _ => ?_
    exact ((Function.HasTemperateGrowth.const (M i j)).mul
      ((innerSL ℝ).flip (axis i)).hasTemperateGrowth).mul ((innerSL ℝ).flip (axis j)).hasTemperateGrowth
  have hE_tg : E.HasTemperateGrowth := hasTemperateGrowth_cexp_I_comp hQ_tg
  have hE_norm : ∀ Z : V d, ‖E Z‖ = 1 := fun Z => by
    dsimp only [E]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  have hE_fderiv : ∀ (i : Fin d) (Z : V d),
      fderiv ℝ E Z (axis i) =
        (Complex.I * ∑ j : Fin d, (((M i j + M j i) : ℝ) : ℂ) * ((inner ℝ Z (axis j) : ℝ) : ℂ)) * E Z := by
    intro i Z
    have hterm_fd : ∀ a b : Fin d,
        HasFDerivAt (fun x : V d => M a b * inner ℝ x (axis a) * inner ℝ x (axis b))
          ((M a b * inner ℝ Z (axis b)) • ((innerSL ℝ).flip (axis a)) +
           (M a b * inner ℝ Z (axis a)) • ((innerSL ℝ).flip (axis b))) Z := fun a b => by
      have ha : HasFDerivAt (fun x : V d => inner ℝ x (axis a)) ((innerSL ℝ).flip (axis a)) Z :=
        ((innerSL ℝ).flip (axis a)).hasFDerivAt
      have hb : HasFDerivAt (fun x : V d => inner ℝ x (axis b)) ((innerSL ℝ).flip (axis b)) Z :=
        ((innerSL ℝ).flip (axis b)).hasFDerivAt
      have h1 := (ha.const_mul (M a b)).mul hb
      refine h1.congr_fderiv ?_
      ext w
      simp
      ring
    have hsum_fd : HasFDerivAt
        (fun x : V d => ∑ a : Fin d, ∑ b : Fin d, M a b * inner ℝ x (axis a) * inner ℝ x (axis b))
        (∑ a : Fin d, ∑ b : Fin d,
          ((M a b * inner ℝ Z (axis b)) • ((innerSL ℝ).flip (axis a)) +
           (M a b * inner ℝ Z (axis a)) • ((innerSL ℝ).flip (axis b)))) Z :=
      HasFDerivAt.fun_sum fun a _ => HasFDerivAt.fun_sum fun b _ => hterm_fd a b
    have hcexp := ((Complex.ofRealCLM.hasFDerivAt.comp Z hsum_fd).const_mul Complex.I).cexp
    have hE_eq : E = fun x => Complex.exp (Complex.I *
        ((Complex.ofRealCLM ∘ fun x => ∑ a : Fin d, ∑ b : Fin d, M a b * inner ℝ x (axis a) * inner ℝ x (axis b)) x)) := rfl
    rw [hE_eq, hcexp.fderiv]
    simp
    have hdelta : ∀ a : Fin d, inner ℝ (axis a) (axis i) = if a = i then 1 else 0 := fun a => by
      by_cases h : a = i
      · subst h; simp [axis]
      · simp [axis, h, EuclideanSpace.inner_single_right]
    have hsum_val : (∑ a : Fin d, ∑ b : Fin d,
          (M a b * inner ℝ Z (axis b) * inner ℝ (axis a) (axis i) +
           M a b * inner ℝ Z (axis a) * inner ℝ (axis b) (axis i))) =
        ∑ j : Fin d, (M i j + M j i) * inner ℝ Z (axis j) := by
      simp_rw [hdelta, Finset.sum_add_distrib]
      have hs1 : (∑ a : Fin d, ∑ b : Fin d, M a b * inner ℝ Z (axis b) * (if a = i then 1 else 0)) =
          ∑ j : Fin d, M i j * inner ℝ Z (axis j) := by
        have : ∀ a : Fin d, (∑ b : Fin d, M a b * inner ℝ Z (axis b) * (if a = i then 1 else 0)) =
            if a = i then ∑ b : Fin d, M i b * inner ℝ Z (axis b) else 0 := fun a => by
          split_ifs with h
          · subst h; simp
          · simp
        simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hs2 : (∑ a : Fin d, ∑ b : Fin d, M a b * inner ℝ Z (axis a) * (if b = i then 1 else 0)) =
          ∑ j : Fin d, M j i * inner ℝ Z (axis j) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hs1, hs2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hsumC : (∑ a : Fin d, ∑ b : Fin d,
          ((M a b : ℂ) * (inner ℝ Z (axis b) : ℂ) * (inner ℝ (axis a) (axis i) : ℂ) +
           (M a b : ℂ) * (inner ℝ Z (axis a) : ℂ) * (inner ℝ (axis b) (axis i) : ℂ))) =
        ∑ j : Fin d, ((M i j : ℂ) + (M j i : ℂ)) * (inner ℝ Z (axis j) : ℂ) := by
      have hC := congrArg (fun r : ℝ => (r : ℂ)) hsum_val
      push_cast at hC
      exact hC
    have hin_sl : ∀ a : Fin d, ((innerSL ℝ) (axis a)) (axis i) = inner ℝ (axis a) (axis i) := fun a => by
      rw [innerSL_apply_apply, real_inner_comm]
    simp_rw [hin_sl]
    rw [hsumC]
    ring
  induction k generalizing F with
  | zero =>
    simp only [pow_zero, one_mul, schwartzL2, normL2S]
    refine le_of_eq (congrArg Real.sqrt (integral_congr_ae (Eventually.of_forall fun Z => ?_)))
    dsimp only
    rw [SchwartzMap.smulLeftCLM_apply_apply hE_tg, smul_eq_mul, norm_mul, hE_norm Z, one_mul]
  | succ k ih =>
    rw [schwartzL2, schwartzL2]
    have h0 := ih F
    have hX : (∑ i : Fin d, schwartzL2 k (coordMul i (SchwartzMap.smulLeftCLM ℂ E F))) ≤
        (1 + 2 * (d : ℝ) * C_M) ^ k * ∑ i : Fin d, schwartzL2 k (coordMul i F) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hcomm : coordMul i (SchwartzMap.smulLeftCLM ℂ E F) =
          SchwartzMap.smulLeftCLM ℂ E (coordMul i F) := by
        ext Z
        rw [coordMul_apply, SchwartzMap.smulLeftCLM_apply_apply hE_tg,
          SchwartzMap.smulLeftCLM_apply_apply hE_tg, coordMul_apply, smul_eq_mul, smul_eq_mul]
        ring
      rw [hcomm]
      exact ih (coordMul i F)
    have hD : (∑ i : Fin d, schwartzL2 k (coordDeriv i (SchwartzMap.smulLeftCLM ℂ E F))) ≤
        (1 + 2 * (d : ℝ) * C_M) ^ k * ((∑ i : Fin d, schwartzL2 k (coordDeriv i F)) +
          2 * (d : ℝ) * C_M * ∑ j : Fin d, schwartzL2 k (coordMul j F)) := by
      have hstep : ∀ i : Fin d, schwartzL2 k (coordDeriv i (SchwartzMap.smulLeftCLM ℂ E F)) ≤
          (1 + 2 * (d : ℝ) * C_M) ^ k *
            (schwartzL2 k (coordDeriv i F) + 2 * C_M * ∑ j : Fin d, schwartzL2 k (coordMul j F)) := by
        intro i
        have hcomm : coordDeriv i (SchwartzMap.smulLeftCLM ℂ E F) =
            SchwartzMap.smulLeftCLM ℂ E
              (coordDeriv i F + ∑ j : Fin d, (Complex.I * (((M i j + M j i) : ℝ) : ℂ)) • coordMul j F) := by
          change ∂_{axis i} (SchwartzMap.smulLeftCLM ℂ E F) = _
          rw [lineDerivOp_smulLeftCLM hE_tg (axis i) F]
          ext Z
          have hdg_tg : (fun x : V d => fderiv ℝ E x (axis i)).HasTemperateGrowth :=
            (ContinuousLinearMap.apply ℝ ℂ (axis i)).hasTemperateGrowth.comp (hasTemperateGrowth_fderiv hE_tg)
          rw [add_apply, SchwartzMap.smulLeftCLM_apply_apply hdg_tg,
            SchwartzMap.smulLeftCLM_apply_apply hE_tg, SchwartzMap.smulLeftCLM_apply_apply hE_tg,
            add_apply, sum_apply, hE_fderiv i Z]
          simp only [smul_apply, coordMul_apply, smul_eq_mul]
          change (Complex.I * ∑ j : Fin d, (((M i j + M j i : ℝ) : ℂ) * ((inner ℝ Z (axis j) : ℝ) : ℂ))) * E Z * F Z +
              E Z * coordDeriv i F Z =
            E Z * (coordDeriv i F Z + ∑ j : Fin d, Complex.I * ((M i j + M j i : ℝ) : ℂ) * (((inner ℝ Z (axis j) : ℝ) : ℂ) * F Z))
          rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, add_comm]
          congr 1
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hcomm]
        refine (ih _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        refine (schwartzL2_add k _ _).trans (add_le_add le_rfl ((schwartzL2_finset_sum _ k _).trans ?_))
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [schwartzL2_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        have h2C : |M i j + M j i| ≤ 2 * C_M :=
          (abs_add_le _ _).trans (by linarith [hM i j, hM j i])
        exact mul_le_mul_of_nonneg_right h2C (schwartzL2_nonneg k _)
      calc
        (∑ i : Fin d, schwartzL2 k (coordDeriv i (SchwartzMap.smulLeftCLM ℂ E F)))
            ≤ ∑ i : Fin d, (1 + 2 * (d : ℝ) * C_M) ^ k *
                (schwartzL2 k (coordDeriv i F) + 2 * C_M * ∑ j : Fin d, schwartzL2 k (coordMul j F)) :=
              Finset.sum_le_sum fun i _ => hstep i
        _ = (1 + 2 * (d : ℝ) * C_M) ^ k *
              ((∑ i : Fin d, schwartzL2 k (coordDeriv i F)) +
                (d : ℝ) * (2 * C_M * ∑ j : Fin d, schwartzL2 k (coordMul j F))) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]
        _ = (1 + 2 * (d : ℝ) * C_M) ^ k * ((∑ i : Fin d, schwartzL2 k (coordDeriv i F)) +
              2 * (d : ℝ) * C_M * ∑ j : Fin d, schwartzL2 k (coordMul j F)) := by ring
    have hpos_p : 0 ≤ (1 + 2 * (d : ℝ) * C_M) ^ k := by positivity
    have hF0 := schwartzL2_nonneg k F
    have hX0 : 0 ≤ ∑ i : Fin d, schwartzL2 k (coordMul i F) := Finset.sum_nonneg fun _ _ => schwartzL2_nonneg _ _
    have hD0 : 0 ≤ ∑ i : Fin d, schwartzL2 k (coordDeriv i F) := Finset.sum_nonneg fun _ _ => schwartzL2_nonneg _ _
    have hdC : 0 ≤ 2 * (d : ℝ) * C_M := by positivity
    have hcomb : schwartzL2 k (SchwartzMap.smulLeftCLM ℂ E F) +
          ∑ i : Fin d, schwartzL2 k (coordMul i (SchwartzMap.smulLeftCLM ℂ E F)) +
          ∑ i : Fin d, schwartzL2 k (coordDeriv i (SchwartzMap.smulLeftCLM ℂ E F)) ≤
        (1 + 2 * (d : ℝ) * C_M) ^ k * (schwartzL2 k F +
          (1 + 2 * (d : ℝ) * C_M) * ∑ i : Fin d, schwartzL2 k (coordMul i F) +
          ∑ i : Fin d, schwartzL2 k (coordDeriv i F)) := by linarith [h0, hX, hD]
    refine hcomb.trans ?_
    rw [pow_succ, mul_assoc ((1 + 2 * (d : ℝ) * C_M) ^ k)]
    refine mul_le_mul_of_nonneg_left ?_ hpos_p
    have h1 : 0 ≤ (2 * (d : ℝ) * C_M) * (schwartzL2 k F + ∑ i : Fin d, schwartzL2 k (coordDeriv i F)) :=
      mul_nonneg hdC (add_nonneg hF0 hD0)
    linarith

/-- **Section 11.2 Order-Preserving Linear Change-of-Variables Seminorm Bound**:
For ANY continuous linear equivalence `A : V d ≃L[ℝ] V d`,
`schwartzL2 k (compCLMOfContinuousLinearEquiv ℂ A F) ≤ |det A|^{-1/2} * (1 + d * max ‖A‖ ‖A⁻¹‖)^k * schwartzL2 k F`! -/
theorem schwartzL2_compCLE (A : V d ≃L[ℝ] V d) (k : ℕ) (F : 𝓢(V d, ℂ)) :
    let R : ℝ := max ‖(A : V d →L[ℝ] V d)‖ ‖(A.symm : V d →L[ℝ] V d)‖
    schwartzL2 k (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A F) ≤
      Real.sqrt |(LinearMap.det (A.toLinearEquiv : V d →ₗ[ℝ] V d))⁻¹| *
        (1 + (d : ℝ) * R) ^ k * schwartzL2 k F := by
  intro R
  have hR0 : 0 ≤ R := le_trans (norm_nonneg _) (le_max_left _ _)
  have hA_le : ‖(A : V d →L[ℝ] V d)‖ ≤ R := le_max_left _ _
  have hAi_le : ‖(A.symm : V d →L[ℝ] V d)‖ ≤ R := le_max_right _ _
  have hcomp_eq : ∀ H : 𝓢(V d, ℂ),
      normL2S (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A H) =
        Real.sqrt |(LinearMap.det (A.toLinearEquiv : V d →ₗ[ℝ] V d))⁻¹| * normL2S H := fun H => by
    unfold normL2S
    have hdet_ne : LinearMap.det (A.toLinearEquiv : V d →ₗ[ℝ] V d) ≠ 0 := by
      have hmul : LinearMap.det (A.toLinearEquiv : V d →ₗ[ℝ] V d) *
          LinearMap.det (A.symm.toLinearEquiv : V d →ₗ[ℝ] V d) = 1 := by
        rw [← map_mul]
        have hid : (A.toLinearEquiv : V d →ₗ[ℝ] V d) * (A.symm.toLinearEquiv : V d →ₗ[ℝ] V d) = 1 :=
          LinearMap.ext fun x => A.apply_symm_apply x
        rw [hid, map_one]
      exact left_ne_zero_of_mul_eq_one hmul
    have hmap := MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (V d)) hdet_ne
    have hcov : (∫ Z : V d, ‖H (A Z)‖ ^ 2) =
        |(LinearMap.det (A.toLinearEquiv : V d →ₗ[ℝ] V d))⁻¹| * ∫ Z : V d, ‖H Z‖ ^ 2 := by
      have h1 := integral_map (μ := (volume : Measure (V d))) A.continuous.measurable.aemeasurable
        (H.continuous.norm.pow 2).aestronglyMeasurable
      change (∫ x : V d, ‖H x‖ ^ 2 ∂Measure.map (A.toLinearEquiv : V d →ₗ[ℝ] V d) volume) =
        ∫ Z : V d, ‖H (A Z)‖ ^ 2 at h1
      rw [← h1, hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]
    have hfun : (fun Z : V d => ‖(SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A H) Z‖ ^ 2) =
        fun Z => ‖H (A Z)‖ ^ 2 := rfl
    rw [hfun, hcov, Real.sqrt_mul (abs_nonneg _)]
  induction k generalizing F with
  | zero =>
    simp only [pow_zero, mul_one, schwartzL2]
    exact le_of_eq (hcomp_eq F)
  | succ k ih =>
    rw [schwartzL2, schwartzL2]
    let Cdet : ℝ := Real.sqrt |(LinearMap.det (A.toLinearEquiv : V d →ₗ[ℝ] V d))⁻¹|
    have hCdet0 : 0 ≤ Cdet := Real.sqrt_nonneg _
    have h0 := ih F
    have hbasis_exp : ∀ w : V d, w = ∑ j : Fin d, inner ℝ w (axis j) • axis j := fun w => by
      ext m
      have h1 : (∑ j : Fin d, inner ℝ w (axis j) • axis j) m =
          ∑ j : Fin d, (inner ℝ w (axis j) • axis j) m := by
        simp
      rw [h1]
      have h2 : ∀ j : Fin d, (inner ℝ w (axis j) • axis j) m = if j = m then w m else 0 := fun j => by
        rw [PiLp.smul_apply, smul_eq_mul, axis, EuclideanSpace.inner_single_right, one_mul,
          conj_trivial]
        have hsing : (EuclideanSpace.single j (1 : ℝ)) m = if m = j then 1 else 0 := by
          simp [EuclideanSpace.single, PiLp.single_apply]
        rw [hsing]
        by_cases h : m = j
        · subst h; simp
        · simp [h, Ne.symm h]
      simp_rw [h2, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    -- coordMul i (F ∘ A) = (∑ j, ⟨A.symm (axis j), axis i⟩ • coordMul j F) ∘ A
    have hX : (∑ i : Fin d, schwartzL2 k (coordMul i (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A F))) ≤
        Cdet * (1 + (d : ℝ) * R) ^ k * ((d : ℝ) * R * ∑ j : Fin d, schwartzL2 k (coordMul j F)) := by
      have hstep : ∀ i : Fin d,
          schwartzL2 k (coordMul i (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A F)) ≤
            Cdet * (1 + (d : ℝ) * R) ^ k * (R * ∑ j : Fin d, schwartzL2 k (coordMul j F)) := by
        intro i
        have hcomm : coordMul i (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A F) =
            SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A
              (∑ j : Fin d, ((inner ℝ (A.symm (axis j)) (axis i) : ℝ) : ℂ) • coordMul j F) := by
          ext Z
          rw [coordMul_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
            SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, sum_apply]
          simp only [smul_apply, coordMul_apply, smul_eq_mul]
          have hZ_exp : Z = ∑ j : Fin d, inner ℝ (A Z) (axis j) • A.symm (axis j) := by
            calc Z = A.symm (A Z) := (A.symm_apply_apply Z).symm
              _ = A.symm (∑ j : Fin d, inner ℝ (A Z) (axis j) • axis j) :=
                    congrArg A.symm (hbasis_exp (A Z))
              _ = ∑ j : Fin d, inner ℝ (A Z) (axis j) • A.symm (axis j) := by
                    rw [map_sum]; refine Finset.sum_congr rfl fun j _ => map_smul _ _ _
          have hin_exp : inner ℝ Z (axis i) =
              ∑ j : Fin d, inner ℝ (A.symm (axis j)) (axis i) * inner ℝ (A Z) (axis j) := by
            conv_lhs => rw [hZ_exp]
            rw [sum_inner]
            refine Finset.sum_congr rfl fun j _ => by rw [real_inner_smul_left]; ring
          rw [hin_exp]
          push_cast
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hcomm]
        refine (ih _).trans (mul_le_mul_of_nonneg_left ((schwartzL2_finset_sum _ k _).trans ?_) (by positivity))
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [schwartzL2_smul, Complex.norm_real, Real.norm_eq_abs]
        have hcoef : |inner ℝ (A.symm (axis j)) (axis i)| ≤ R := by
          calc |inner ℝ (A.symm (axis j)) (axis i)|
              ≤ ‖A.symm (axis j)‖ * ‖axis i‖ := abs_real_inner_le_norm _ _
            _ ≤ ‖(A.symm : V d →L[ℝ] V d)‖ * ‖axis j‖ * ‖axis i‖ :=
                mul_le_mul_of_nonneg_right ((A.symm : V d →L[ℝ] V d).le_opNorm _) (norm_nonneg _)
            _ = ‖(A.symm : V d →L[ℝ] V d)‖ := by simp [axis]
            _ ≤ R := hAi_le
        exact mul_le_mul_of_nonneg_right hcoef (schwartzL2_nonneg k _)
      calc
        (∑ i : Fin d, schwartzL2 k (coordMul i (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A F)))
            ≤ ∑ _i : Fin d, Cdet * (1 + (d : ℝ) * R) ^ k * (R * ∑ j : Fin d, schwartzL2 k (coordMul j F)) :=
              Finset.sum_le_sum fun i _ => hstep i
        _ = Cdet * (1 + (d : ℝ) * R) ^ k * ((d : ℝ) * R * ∑ j : Fin d, schwartzL2 k (coordMul j F)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    -- coordDeriv i (F ∘ A) = (∑ j, ⟨A (axis i), axis j⟩ • coordDeriv j F) ∘ A
    have hD : (∑ i : Fin d, schwartzL2 k (coordDeriv i (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A F))) ≤
        Cdet * (1 + (d : ℝ) * R) ^ k * ((d : ℝ) * R * ∑ j : Fin d, schwartzL2 k (coordDeriv j F)) := by
      have hstep : ∀ i : Fin d,
          schwartzL2 k (coordDeriv i (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A F)) ≤
            Cdet * (1 + (d : ℝ) * R) ^ k * (R * ∑ j : Fin d, schwartzL2 k (coordDeriv j F)) := by
        intro i
        have hcomm : coordDeriv i (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A F) =
            SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A
              (∑ j : Fin d, ((inner ℝ (A (axis i)) (axis j) : ℝ) : ℂ) • coordDeriv j F) := by
          change ∂_{axis i} (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A F) = _
          rw [SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv]
          congr 1
          ext Z
          rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, sum_apply]
          simp only [smul_apply, coordDeriv_apply]
          conv_lhs => rw [hbasis_exp (A (axis i))]
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, Complex.real_smul, smul_eq_mul]
        rw [hcomm]
        refine (ih _).trans (mul_le_mul_of_nonneg_left ((schwartzL2_finset_sum _ k _).trans ?_) (by positivity))
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [schwartzL2_smul, Complex.norm_real, Real.norm_eq_abs]
        have hcoef : |inner ℝ (A (axis i)) (axis j)| ≤ R := by
          calc |inner ℝ (A (axis i)) (axis j)|
              ≤ ‖A (axis i)‖ * ‖axis j‖ := abs_real_inner_le_norm _ _
            _ ≤ ‖(A : V d →L[ℝ] V d)‖ * ‖axis i‖ * ‖axis j‖ :=
                mul_le_mul_of_nonneg_right ((A : V d →L[ℝ] V d).le_opNorm _) (norm_nonneg _)
            _ = ‖(A : V d →L[ℝ] V d)‖ := by simp [axis]
            _ ≤ R := hA_le
        exact mul_le_mul_of_nonneg_right hcoef (schwartzL2_nonneg k _)
      calc
        (∑ i : Fin d, schwartzL2 k (coordDeriv i (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A F)))
            ≤ ∑ _i : Fin d, Cdet * (1 + (d : ℝ) * R) ^ k * (R * ∑ j : Fin d, schwartzL2 k (coordDeriv j F)) :=
              Finset.sum_le_sum fun i _ => hstep i
        _ = Cdet * (1 + (d : ℝ) * R) ^ k * ((d : ℝ) * R * ∑ j : Fin d, schwartzL2 k (coordDeriv j F)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hpos_p : 0 ≤ Cdet * (1 + (d : ℝ) * R) ^ k := by positivity
    have hF0 := schwartzL2_nonneg k F
    have hX0 : 0 ≤ ∑ i : Fin d, schwartzL2 k (coordMul i F) := Finset.sum_nonneg fun _ _ => schwartzL2_nonneg _ _
    have hD0 : 0 ≤ ∑ i : Fin d, schwartzL2 k (coordDeriv i F) := Finset.sum_nonneg fun _ _ => schwartzL2_nonneg _ _
    have hdR0 : 0 ≤ (d : ℝ) * R := mul_nonneg (Nat.cast_nonneg d) hR0
    have hcomb : schwartzL2 k (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A F) +
          ∑ i : Fin d, schwartzL2 k (coordMul i (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A F)) +
          ∑ i : Fin d, schwartzL2 k (coordDeriv i (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A F)) ≤
        Cdet * (1 + (d : ℝ) * R) ^ k * (schwartzL2 k F +
          (d : ℝ) * R * ∑ i : Fin d, schwartzL2 k (coordMul i F) +
          (d : ℝ) * R * ∑ i : Fin d, schwartzL2 k (coordDeriv i F)) := by
      linarith [h0, hX, hD]
    refine hcomb.trans ?_
    have hrhs_eq : Cdet * (1 + (d : ℝ) * R) ^ (k + 1) *
          (schwartzL2 k F + ∑ i : Fin d, schwartzL2 k (coordMul i F) +
            ∑ i : Fin d, schwartzL2 k (coordDeriv i F)) =
        Cdet * (1 + (d : ℝ) * R) ^ k * ((1 + (d : ℝ) * R) *
          (schwartzL2 k F + ∑ i : Fin d, schwartzL2 k (coordMul i F) +
            ∑ i : Fin d, schwartzL2 k (coordDeriv i F))) := by rw [pow_succ']; ring
    rw [hrhs_eq]
    refine mul_le_mul_of_nonneg_left ?_ hpos_p
    have h1 : 0 ≤ (d : ℝ) * R * schwartzL2 k F := mul_nonneg hdR0 hF0
    linarith

/-- **Sobolev Embedding via Fourier Inversion**:
`‖F Z‖ ≤ π^(d/2) * schwartzL2 d F` for every `F : 𝓢(V d, ℂ)` and `Z : V d`! -/
theorem sup_le_schwartzL2 (F : 𝓢(V d, ℂ)) (Z : V d) :
    ‖F Z‖ ≤ Real.pi ^ ((d : ℝ) / 2) * schwartzL2 d F := by
  -- Step 1: By induction on s : Finset (Fin d), ∫ ξ, (∏ i ∈ s, (1 + (ξ i)^2)) * ‖𝓕 F ξ‖^2 ≤ (schwartzL2 s.card F)^2
  have hprod_L2 : ∀ (s : Finset (Fin d)) (H : 𝓢(V d, ℂ)),
      Integrable (fun ξ : V d => (∏ i ∈ s, (1 + (ξ i) ^ 2)) * ‖𝓕 H ξ‖ ^ 2) volume ∧
      (∫ ξ : V d, (∏ i ∈ s, (1 + (ξ i) ^ 2)) * ‖𝓕 H ξ‖ ^ 2) ≤ schwartzL2 s.card H ^ 2 := by
    intro s
    classical
    induction s using Finset.induction with
    | empty =>
      intro H
      simp only [Finset.prod_empty, one_mul, Finset.card_empty, schwartzL2]
      refine ⟨((𝓕 H).memLp 2 (by norm_num)).norm.integrable_sq, ?_⟩
      rw [SchwartzMap.integral_norm_sq_fourier H, normL2S_sq]
    | insert a s ha ih =>
      intro H
      have h1 := ih H
      have h2 := ih (coordDeriv a H)
      have hfourier_D : ∀ ξ : V d, (ξ a) ^ 2 * ‖𝓕 H ξ‖ ^ 2 ≤ ‖𝓕 (coordDeriv a H) ξ‖ ^ 2 := fun ξ => by
        change (ξ a) ^ 2 * ‖𝓕 H ξ‖ ^ 2 ≤ ‖𝓕 (∂_{axis a} H) ξ‖ ^ 2
        have hin_tg : (fun x : V d => inner ℝ x (axis a)).HasTemperateGrowth :=
          ((innerSL ℝ).flip (axis a)).hasTemperateGrowth
        rw [SchwartzMap.fourier_lineDerivOp_eq, smul_apply,
          SchwartzMap.smulLeftCLM_apply_apply hin_tg, smul_eq_mul, Complex.real_smul, norm_mul, norm_mul,
          norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_real, Real.norm_eq_abs]
        have hax : inner ℝ ξ (axis a) = ξ a := by simp [axis, EuclideanSpace.inner_single_right]
        rw [hax, mul_pow, mul_pow, mul_pow, sq_abs]
        have h4pi : (1 : ℝ) ≤ 2 ^ 2 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
        calc (ξ a) ^ 2 * ‖𝓕 H ξ‖ ^ 2
            = 1 * ((ξ a) ^ 2 * ‖𝓕 H ξ‖ ^ 2) := (one_mul _).symm
          _ ≤ (2 ^ 2 * Real.pi ^ 2) * ((ξ a) ^ 2 * ‖𝓕 H ξ‖ ^ 2) :=
              mul_le_mul_of_nonneg_right h4pi (by positivity)
      have hpt : ∀ ξ : V d,
          (∏ i ∈ insert a s, (1 + (ξ i) ^ 2)) * ‖𝓕 H ξ‖ ^ 2 ≤
            (∏ i ∈ s, (1 + (ξ i) ^ 2)) * ‖𝓕 H ξ‖ ^ 2 +
            (∏ i ∈ s, (1 + (ξ i) ^ 2)) * ‖𝓕 (coordDeriv a H) ξ‖ ^ 2 := fun ξ => by
        rw [Finset.prod_insert ha, add_mul, one_mul, add_mul]
        have hprod_nn : 0 ≤ ∏ i ∈ s, (1 + (ξ i) ^ 2) := Finset.prod_nonneg fun _ _ => by positivity
        have hstep := mul_le_mul_of_nonneg_left (hfourier_D ξ) hprod_nn
        linarith
      have hcont : Continuous (fun ξ : V d => (∏ i ∈ insert a s, (1 + (ξ i) ^ 2)) * ‖𝓕 H ξ‖ ^ 2) := by
        have hprod_c : Continuous (fun ξ : V d => ∏ i ∈ insert a s, (1 + (ξ i) ^ 2)) := by
          have : ∀ t : Finset (Fin d), Continuous (fun ξ : V d => ∏ i ∈ t, (1 + (ξ i) ^ 2)) := fun t => by
            induction t using Finset.induction with
            | empty => simpa using continuous_const
            | insert b t hb iht =>
              have heq : (fun ξ : V d => ∏ i ∈ insert b t, (1 + (ξ i) ^ 2)) =
                  fun ξ => (1 + (ξ b) ^ 2) * ∏ i ∈ t, (1 + (ξ i) ^ 2) := by
                ext ξ; exact Finset.prod_insert hb
              rw [heq]
              exact (continuous_const.add ((EuclideanSpace.proj b).continuous.pow 2)).mul iht
          exact this (insert a s)
        exact hprod_c.mul ((𝓕 H).continuous.norm.pow 2)
      have hint : Integrable (fun ξ : V d => (∏ i ∈ insert a s, (1 + (ξ i) ^ 2)) * ‖𝓕 H ξ‖ ^ 2) volume := by
        refine (h1.1.add h2.1).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (sq_nonneg _))]
        exact hpt ξ
      refine ⟨hint, ?_⟩
      rw [Finset.card_insert_of_notMem ha]
      have hle_sum : (∫ ξ : V d, (∏ i ∈ insert a s, (1 + (ξ i) ^ 2)) * ‖𝓕 H ξ‖ ^ 2) ≤
          schwartzL2 s.card H ^ 2 + schwartzL2 s.card (coordDeriv a H) ^ 2 := by
        refine (integral_mono hint (h1.1.add h2.1) hpt).trans ?_
        have hadd : (∫ ξ : V d, (∏ i ∈ s, (1 + (ξ i) ^ 2)) * ‖𝓕 H ξ‖ ^ 2 +
              (∏ i ∈ s, (1 + (ξ i) ^ 2)) * ‖𝓕 (coordDeriv a H) ξ‖ ^ 2) =
            (∫ ξ : V d, (∏ i ∈ s, (1 + (ξ i) ^ 2)) * ‖𝓕 H ξ‖ ^ 2) +
            (∫ ξ : V d, (∏ i ∈ s, (1 + (ξ i) ^ 2)) * ‖𝓕 (coordDeriv a H) ξ‖ ^ 2) :=
          integral_add h1.1 h2.1
        change (∫ ξ : V d, (∏ i ∈ s, (1 + (ξ i) ^ 2)) * ‖𝓕 H ξ‖ ^ 2 +
              (∏ i ∈ s, (1 + (ξ i) ^ 2)) * ‖𝓕 (coordDeriv a H) ξ‖ ^ 2) ≤ _
        rw [hadd]
        exact add_le_add h1.2 h2.2
      have hsum_le : schwartzL2 s.card H + schwartzL2 s.card (coordDeriv a H) ≤ schwartzL2 (s.card + 1) H := by
        rw [schwartzL2]
        have hda := Finset.single_le_sum (f := fun j : Fin d => schwartzL2 s.card (coordDeriv j H))
          (fun j _ => schwartzL2_nonneg _ _) (Finset.mem_univ a)
        have hx0 : 0 ≤ ∑ j : Fin d, schwartzL2 s.card (coordMul j H) :=
          Finset.sum_nonneg fun _ _ => schwartzL2_nonneg _ _
        linarith
      have h0a := schwartzL2_nonneg s.card H
      have h0b := schwartzL2_nonneg s.card (coordDeriv a H)
      have hsq_le : schwartzL2 s.card H ^ 2 + schwartzL2 s.card (coordDeriv a H) ^ 2 ≤
          (schwartzL2 s.card H + schwartzL2 s.card (coordDeriv a H)) ^ 2 := by nlinarith
      exact hle_sum.trans (hsq_le.trans (pow_le_pow_left₀ (by positivity) hsum_le 2))
  -- Step 2: Integral of w(ξ)⁻¹ = ∏ i, (1 + (ξ i)^2)⁻¹ is π^d
  have hinv_int : Integrable (fun ξ : V d => ∏ i : Fin d, (1 + (ξ i) ^ 2)⁻¹) volume ∧
      (∫ ξ : V d, ∏ i : Fin d, (1 + (ξ i) ^ 2)⁻¹) = Real.pi ^ d := by
    let e : MeasurableEquiv (V d) (Fin d → ℝ) := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
    have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp (Fin d)
    have hprod_int : Integrable (fun x : Fin d → ℝ => ∏ i : Fin d, (1 + (x i) ^ 2)⁻¹) volume :=
      Integrable.fintype_prod (f := fun (_ : Fin d) (r : ℝ) => (1 + r ^ 2)⁻¹)
        (fun _ => integrable_inv_one_add_sq)
    have heq : (fun ξ : V d => ∏ i : Fin d, (1 + (ξ i) ^ 2)⁻¹) =
        (fun x : Fin d → ℝ => ∏ i : Fin d, (1 + (x i) ^ 2)⁻¹) ∘ e := rfl
    refine ⟨heq ▸ hmp.integrable_comp_of_integrable hprod_int, ?_⟩
    have hcomp_eq : (∫ ξ : V d, ∏ i : Fin d, (1 + (ξ i) ^ 2)⁻¹) =
        ∫ x : Fin d → ℝ, ∏ i : Fin d, (1 + (x i) ^ 2)⁻¹ :=
      hmp.integral_comp' (g := fun x : Fin d → ℝ => ∏ i : Fin d, (1 + (x i) ^ 2)⁻¹)
    rw [hcomp_eq,
      MeasureTheory.integral_fintype_prod_volume_eq_prod (f := fun (_ : Fin d) (r : ℝ) => (1 + r ^ 2)⁻¹)]
    simp_rw [integral_univ_inv_one_add_sq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- Step 3: Fourier inversion + Cauchy-Schwarz
  have hinv_eq : F Z = 𝓕⁻ (𝓕 F) Z := by rw [FourierTransform.fourierInv_fourier_eq]
  have hnorm_le : ‖F Z‖ ≤ ∫ ξ : V d, ‖𝓕 F ξ‖ := by
    rw [hinv_eq, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]
  obtain ⟨hW_int, hW_le⟩ := hprod_L2 Finset.univ F
  rw [Finset.card_univ, Fintype.card_fin] at hW_le
  -- AM-GM / Cauchy-Schwarz via t > 0 optimization: for any t > 0,
  -- ‖𝓕 F ξ‖ ≤ (t/2) * (∏ (1 + ξ_i^2)⁻¹) + (1/(2t)) * (∏ (1 + ξ_i^2)) * ‖𝓕 F ξ‖^2
  have hcs_sq : (∫ ξ : V d, ‖𝓕 F ξ‖) ^ 2 ≤ Real.pi ^ d * schwartzL2 d F ^ 2 := by
    by_cases hS0 : schwartzL2 d F = 0
    · rw [hS0, zero_pow (by decide : 2 ≠ 0)] at hW_le ⊢
      rw [mul_zero]
      have hae0 : ∀ᵐ ξ : V d, (∏ i : Fin d, (1 + (ξ i) ^ 2)) * ‖𝓕 F ξ‖ ^ 2 = 0 :=
        (integral_eq_zero_iff_of_nonneg (fun ξ => mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (sq_nonneg _))
          hW_int).mp (le_antisymm hW_le (integral_nonneg fun ξ => mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (sq_nonneg _)))
      have hF0 : (∫ ξ : V d, ‖𝓕 F ξ‖) = 0 := by
        refine integral_eq_zero_of_ae (hae0.mono fun ξ hξ => ?_)
        have hpos : (0 : ℝ) < ∏ i : Fin d, (1 + (ξ i) ^ 2) := Finset.prod_pos fun _ _ => by positivity
        rcases mul_eq_zero.mp hξ with h1 | h2
        · linarith
        · exact sq_eq_zero_iff.mp h2
      rw [hF0]; norm_num
    · have hS_pos : 0 < schwartzL2 d F := lt_of_le_of_ne (schwartzL2_nonneg d F) (Ne.symm hS0)
      let t : ℝ := schwartzL2 d F / Real.pi ^ ((d : ℝ) / 2)
      have ht_pos : 0 < t := by positivity
      have hpt : ∀ ξ : V d, ‖𝓕 F ξ‖ ≤
          (t / 2) * (∏ i : Fin d, (1 + (ξ i) ^ 2)⁻¹) +
          (1 / (2 * t)) * ((∏ i : Fin d, (1 + (ξ i) ^ 2)) * ‖𝓕 F ξ‖ ^ 2) := fun ξ => by
        let w : ℝ := ∏ i : Fin d, (1 + (ξ i) ^ 2)
        have hw_pos : 0 < w := Finset.prod_pos fun _ _ => by positivity
        have hwinv : (∏ i : Fin d, (1 + (ξ i) ^ 2)⁻¹) = w⁻¹ := Finset.prod_inv_distrib _
        rw [hwinv]
        have hsq : 0 ≤ (Real.sqrt (t / w) - Real.sqrt (w / t) * ‖𝓕 F ξ‖) ^ 2 := sq_nonneg _
        have h1 : Real.sqrt (t / w) ^ 2 = t / w := Real.sq_sqrt (by positivity)
        have h2 : (Real.sqrt (w / t) * ‖𝓕 F ξ‖) ^ 2 = (w / t) * ‖𝓕 F ξ‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
        have h3 : Real.sqrt (t / w) * (Real.sqrt (w / t) * ‖𝓕 F ξ‖) = ‖𝓕 F ξ‖ := by
          rw [← mul_assoc, ← Real.sqrt_mul (by positivity),
            show (t / w) * (w / t) = 1 by field_simp [ht_pos.ne', hw_pos.ne'], Real.sqrt_one, one_mul]
        have h4 : 2 * ‖𝓕 F ξ‖ ≤ t / w + (w / t) * ‖𝓕 F ξ‖ ^ 2 := by nlinarith
        have h5 : (t / 2) * w⁻¹ = (t / w) / 2 := by ring
        have h6 : (1 / (2 * t)) * (w * ‖𝓕 F ξ‖ ^ 2) = ((w / t) * ‖𝓕 F ξ‖ ^ 2) / 2 := by ring
        linarith
      have hbound : (∫ ξ : V d, ‖𝓕 F ξ‖) ≤
          (t / 2) * (∫ ξ : V d, ∏ i : Fin d, (1 + (ξ i) ^ 2)⁻¹) +
          (1 / (2 * t)) * (∫ ξ : V d, (∏ i : Fin d, (1 + (ξ i) ^ 2)) * ‖𝓕 F ξ‖ ^ 2) := by
        have h0 := integral_mono (𝓕 F).integrable.norm
          ((hinv_int.1.const_mul (t / 2)).add (hW_int.const_mul (1 / (2 * t)))) hpt
        have hadd := integral_add (hinv_int.1.const_mul (t / 2)) (hW_int.const_mul (1 / (2 * t)))
        rw [integral_const_mul, integral_const_mul] at hadd
        exact h0.trans_eq hadd
      rw [hinv_int.2] at hbound
      have hle_t : (∫ ξ : V d, ‖𝓕 F ξ‖) ≤ Real.pi ^ ((d : ℝ) / 2) * schwartzL2 d F := by
        have h1 := hbound.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hW_le (by positivity)))
        have hpi_sq : Real.pi ^ ((d : ℝ) / 2) * Real.pi ^ ((d : ℝ) / 2) = Real.pi ^ d := by
          rw [← Real.rpow_add Real.pi_pos, show (d : ℝ) / 2 + (d : ℝ) / 2 = (d : ℝ) by ring, Real.rpow_natCast]
        have hval : (t / 2) * Real.pi ^ d + (1 / (2 * t)) * schwartzL2 d F ^ 2 =
            Real.pi ^ ((d : ℝ) / 2) * schwartzL2 d F := by
          dsimp only [t]
          have hpi_ne : Real.pi ^ ((d : ℝ) / 2) ≠ 0 := by positivity
          field_simp [hS_pos.ne', hpi_ne]
          rw [← hpi_sq]
          ring
        linarith
      have hnn : 0 ≤ ∫ ξ : V d, ‖𝓕 F ξ‖ := integral_nonneg fun _ => norm_nonneg _
      have hrhs_sq : (Real.pi ^ ((d : ℝ) / 2) * schwartzL2 d F) ^ 2 = Real.pi ^ d * schwartzL2 d F ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast (Real.pi ^ _), ← Real.rpow_mul Real.pi_pos.le]
        norm_num
      rw [← hrhs_sq]
      exact pow_le_pow_left₀ hnn hle_t 2
  have hnn : 0 ≤ ∫ ξ : V d, ‖𝓕 F ξ‖ := integral_nonneg fun _ => norm_nonneg _
  have hpi_sq : (Real.pi ^ ((d : ℝ) / 2) * schwartzL2 d F) ^ 2 = Real.pi ^ d * schwartzL2 d F ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast (Real.pi ^ _), ← Real.rpow_mul Real.pi_pos.le]
    norm_num
  have hle_int : (∫ ξ : V d, ‖𝓕 F ξ‖) ≤ Real.pi ^ ((d : ℝ) / 2) * schwartzL2 d F := by
    have hsq_le : (∫ ξ : V d, ‖𝓕 F ξ‖) ^ 2 ≤ (Real.pi ^ ((d : ℝ) / 2) * schwartzL2 d F) ^ 2 := by
      rwa [hpi_sq]
    have hrhs_nn : 0 ≤ Real.pi ^ ((d : ℝ) / 2) * schwartzL2 d F :=
      mul_nonneg (Real.rpow_nonneg Real.pi_pos.le _) (schwartzL2_nonneg d F)
    rw [← Real.sqrt_sq hnn, ← Real.sqrt_sq hrhs_nn]
    exact Real.sqrt_le_sqrt hsq_le
  exact hnorm_le.trans hle_int

/-- Weighted sup-norm bound: `(1 + ‖Z‖)^m * ‖F Z‖ ≤ C_{d, m} * schwartzL2 (m + d) F`. -/
theorem weighted_sup_le_schwartzL2 (m : ℕ) (F : 𝓢(V d, ℂ)) (Z : V d) :
    (1 + ‖Z‖) ^ m * ‖F Z‖ ≤ (1 + (d : ℝ)) ^ m * Real.pi ^ ((d : ℝ) / 2) * schwartzL2 (m + d) F := by
  induction m generalizing F with
  | zero => simp [sup_le_schwartzL2 F Z]
  | succ m ih =>
    have hnorm_le_sum : ‖Z‖ ≤ ∑ i : Fin d, |inner ℝ Z (axis i)| := by
      have h1 : ‖Z‖ ^ 2 ≤ (∑ i : Fin d, |inner ℝ Z (axis i)|) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hax : ∀ i : Fin d, ‖Z i‖ ^ 2 = |inner ℝ Z (axis i)| ^ 2 := fun i => by
          simp [axis, EuclideanSpace.inner_single_right]
        simp_rw [hax]
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
      nlinarith [norm_nonneg Z, Finset.sum_nonneg (s := Finset.univ) fun (i : Fin d) _ => abs_nonneg (inner ℝ Z (axis i))]
    have hstep : (1 + ‖Z‖) * ((1 + ‖Z‖) ^ m * ‖F Z‖) ≤
        (1 + ‖Z‖) ^ m * ‖F Z‖ + ∑ i : Fin d, (1 + ‖Z‖) ^ m * ‖coordMul i F Z‖ := by
      have hcoord : ∀ i : Fin d, ‖coordMul i F Z‖ = |inner ℝ Z (axis i)| * ‖F Z‖ := fun i => by
        rw [coordMul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      simp_rw [hcoord]
      have hsum_eq : (∑ i : Fin d, (1 + ‖Z‖) ^ m * (|inner ℝ Z (axis i)| * ‖F Z‖)) =
          (∑ i : Fin d, |inner ℝ Z (axis i)|) * ((1 + ‖Z‖) ^ m * ‖F Z‖) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsum_eq, add_mul, one_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hnorm_le_sum
        (mul_nonneg (pow_nonneg (by positivity) m) (norm_nonneg _)))
    have hbound : (1 + ‖Z‖) ^ m * ‖F Z‖ + ∑ i : Fin d, (1 + ‖Z‖) ^ m * ‖coordMul i F Z‖ ≤
        (1 + (d : ℝ)) ^ m * Real.pi ^ ((d : ℝ) / 2) *
          (schwartzL2 (m + d) F + ∑ i : Fin d, schwartzL2 (m + d) (coordMul i F)) := by
      rw [mul_add, Finset.mul_sum]
      exact add_le_add (ih F) (Finset.sum_le_sum fun i _ => ih (coordMul i F))
    have hsem_le : schwartzL2 (m + d) F + ∑ i : Fin d, schwartzL2 (m + d) (coordMul i F) ≤
        (1 + (d : ℝ)) * schwartzL2 (m + 1 + d) F := by
      have h0 : schwartzL2 (m + d) F ≤ schwartzL2 (m + d + 1) F := schwartzL2_mono (Nat.le_succ _) F
      have hsum : (∑ i : Fin d, schwartzL2 (m + d) (coordMul i F)) ≤ (d : ℝ) * schwartzL2 (m + d + 1) F := by
        calc (∑ i : Fin d, schwartzL2 (m + d) (coordMul i F))
            ≤ ∑ _i : Fin d, schwartzL2 (m + d + 1) F :=
              Finset.sum_le_sum fun i _ => schwartzL2_coordMul_le (m + d) i F
          _ = (d : ℝ) * schwartzL2 (m + d + 1) F := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [show m + 1 + d = m + d + 1 by omega]
      linarith
    calc
      (1 + ‖Z‖) ^ (m + 1) * ‖F Z‖
          = (1 + ‖Z‖) * ((1 + ‖Z‖) ^ m * ‖F Z‖) := by rw [pow_succ']; ring
      _ ≤ (1 + ‖Z‖) ^ m * ‖F Z‖ + ∑ i : Fin d, (1 + ‖Z‖) ^ m * ‖coordMul i F Z‖ := hstep
      _ ≤ (1 + (d : ℝ)) ^ m * Real.pi ^ ((d : ℝ) / 2) *
            (schwartzL2 (m + d) F + ∑ i : Fin d, schwartzL2 (m + d) (coordMul i F)) := hbound
      _ ≤ (1 + (d : ℝ)) ^ m * Real.pi ^ ((d : ℝ) / 2) *
            ((1 + (d : ℝ)) * schwartzL2 (m + 1 + d) F) :=
            mul_le_mul_of_nonneg_left hsem_le (by positivity)
      _ = (1 + (d : ℝ)) ^ (m + 1) * Real.pi ^ ((d : ℝ) / 2) * schwartzL2 (m + 1 + d) F := by
            rw [pow_succ']; ring

/-! ## Section 4: Exact semiclassical free wave `eq:free`, PDE, flight shift & `corr0` match -/

/-- Exact semiclassical free Schrödinger packet `eq:free` centered at `(y, p)` at reference time `t₀`
with Schwartz profile `F`:
`u(t, x) = (√h)^{-d/2} exp(i (⟨p, x - y⟩ - ‖p‖² (t - t₀)) / h) (𝒰(t - t₀) F)((x - y - 2 (t - t₀) p) / √h)`. -/
def freeWave (h : ℝ) (y p : V d) (t₀ : ℝ) (F : 𝓢(V d, ℂ)) (t : ℝ) : Func d := fun x =>
  ((Real.sqrt h ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
    Complex.exp (Complex.I * (((inner ℝ p (x - y) - ‖p‖ ^ 2 * (t - t₀)) / h : ℝ) : ℂ)) *
    freeEvol (t - t₀) F ((Real.sqrt h)⁻¹ • (x - y - (2 * (t - t₀)) • p))

/-- At `t = t₀` and `F = gaussSchwartz`, `freeWave` equals `packet h y p` identically. -/
theorem freeWave_self_gauss (h : ℝ) (y p : V d) (t₀ : ℝ) :
    freeWave h y p t₀ gaussSchwartz t₀ = packet h y p := by
  ext x
  unfold freeWave packet
  simp [freeEvol_zero]

/-- Smoothness in space `x` of `freeWave`. -/
theorem freeWave_contDiff_space (h : ℝ) (y p : V d) (t₀ : ℝ) (F : 𝓢(V d, ℂ)) (t : ℝ) :
    ContDiff ℝ ∞ (freeWave h y p t₀ F t) := by
  unfold freeWave
  have hlin : ContDiff ℝ ∞ (fun x : V d => (Real.sqrt h)⁻¹ • (x - y - (2 * (t - t₀)) • p)) :=
    ((contDiff_id.sub contDiff_const).sub contDiff_const).const_smul _
  have hph : ContDiff ℝ ∞ (fun x : V d => (inner ℝ p (x - y) - ‖p‖ ^ 2 * (t - t₀)) / h) :=
    ((((innerSL ℝ p).contDiff).comp (contDiff_id.sub contDiff_const)).sub contDiff_const).div_const h
  exact (contDiff_const.mul ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hph)).cexp)).mul
    (((freeEvol (t - t₀) F).smooth ⊤).comp hlin)

/-- Exact flight shift identity: shifting the reference time from `t₀` to `t₀ + s` along the
free ray `y ↦ y + 2 s p` evolves the profile by `freeEvol s` up to a constant unimodular phase! -/
theorem freeWave_shift (h : ℝ) (y p : V d) (t₀ s : ℝ) (F : 𝓢(V d, ℂ)) (t : ℝ) (x : V d) :
    freeWave h y p t₀ F t x =
      Complex.exp (Complex.I * ((‖p‖ ^ 2 * s / h : ℝ) : ℂ)) *
        freeWave h (y + (2 * s) • p) p (t₀ + s) (freeEvol s F) t x := by
  unfold freeWave
  have ht : t - t₀ = (t - (t₀ + s)) + s := by ring
  have hx : x - y - (2 * (t - t₀)) • p = x - (y + (2 * s) • p) - (2 * (t - (t₀ + s))) • p := by
    ext k
    simp
    ring
  rw [ht, freeEvol_add, ← ht, hx]
  have hph : inner ℝ p (x - y) - ‖p‖ ^ 2 * (t - t₀) =
      ‖p‖ ^ 2 * s + (inner ℝ p (x - (y + (2 * s) • p)) - ‖p‖ ^ 2 * (t - (t₀ + s))) := by
    have hin : inner ℝ p (x - (y + (2 * s) • p)) = inner ℝ p (x - y) - 2 * s * ‖p‖ ^ 2 := by
      rw [show x - (y + (2 * s) • p) = (x - y) - (2 * s) • p by abel,
        inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    rw [hin]; ring
  rw [hph, add_div]
  push_cast
  rw [mul_add, Complex.exp_add]
  ring

/-- Exact free Schrödinger PDE: `i h ∂_t u + h² Δ u = 0` everywhere on `ℝ^d`! -/
theorem hasDerivAt_freeWave {h : ℝ} (hh : 0 < h) (y p : V d) (t₀ : ℝ) (F : 𝓢(V d, ℂ))
    (t : ℝ) (x : V d) :
    HasDerivAt (fun s : ℝ => freeWave h y p t₀ F s x)
      (Complex.I * (h : ℂ) * lap (freeWave h y p t₀ F t) x) t := by
  let δ : ℝ := Real.sqrt h
  have hδ : 0 < δ := Real.sqrt_pos.mpr hh
  have hδ2 : δ ^ 2 = h := Real.sq_sqrt hh.le
  let c₀ : ℂ := ((δ ^ (-(d : ℝ) / 2) : ℝ) : ℂ)
  let Z : ℝ → V d := fun s => δ⁻¹ • (x - y - (2 * (s - t₀)) • p)
  let Φ : ℝ → ℂ := fun s =>
    Complex.exp (Complex.I * (((inner ℝ p (x - y) - ‖p‖ ^ 2 * (s - t₀)) / h : ℝ) : ℂ))
  let G : ℝ → ℂ := fun s => freeEvol (s - t₀) F (Z s)
  -- Derivative of Φ(s)
  have hΦ_d : HasDerivAt Φ ((-Complex.I * ((‖p‖ ^ 2 / h : ℝ) : ℂ)) * Φ t) t := by
    have hlin : HasDerivAt (fun s : ℝ => (inner ℝ p (x - y) - ‖p‖ ^ 2 * (s - t₀)) / h)
        (-(‖p‖ ^ 2 / h)) t := by
      have h1 := ((hasDerivAt_id t).sub_const t₀).const_mul (‖p‖ ^ 2) |>.const_sub (inner ℝ p (x - y)) |>.div_const h
      refine h1.congr_deriv ?_; ring
    have h2 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hlin).const_mul Complex.I
    have h3 := h2.cexp
    refine h3.congr_deriv ?_
    simp only [Complex.ofRealCLM_apply, Function.comp_apply, Φ]; push_cast; ring
  -- Derivative of G(s) = freeEvol (s - t₀) F (Z s) by splitting s ↦ freeEvol (s - t₀) F (Z t)
  -- and s ↦ freeEvol (t - t₀) F (Z s) using total differentiability!
  -- Actually compute directly via the Fourier integral representation!
  have hG_eq : ∀ s : ℝ, G s =
      ∫ ξ : V d, Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ (Z s) : ℝ) : ℂ)) *
        (freePhase (s - t₀) ξ * 𝓕 F ξ) := fun s => by
    dsimp only [G]
    rw [freeEvol_apply, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [SchwartzMap.smulLeftCLM_apply_apply (freePhase_hasTemperateGrowth _), smul_eq_mul,
      Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    congr 2; push_cast; rw [real_inner_comm]; ring
  have hZ_d : ∀ s : ℝ, HasDerivAt Z ((-(2 * δ⁻¹)) • p) s := fun s => by
    dsimp only [Z]
    have h1 : HasDerivAt (fun r : ℝ => (2 * (r - t₀)) • p) ((2 : ℝ) • p) s := by
      have := (((hasDerivAt_id s).sub_const t₀).const_mul 2).smul_const p
      simpa using this
    have h2 := (h1.const_sub (x - y)).const_smul δ⁻¹
    refine h2.congr_deriv ?_
    rw [smul_neg, smul_smul, neg_smul, mul_comm]
  have hG_d : HasDerivAt G
      (Complex.I * lap (fun z => freeEvol (t - t₀) F z) (Z t) -
        ((2 * δ⁻¹ : ℝ) : ℂ) * fderiv ℝ (freeEvol (t - t₀) F) (Z t) p) t := by
    -- Differentiate the Fourier integral representation of G(s)
    let K : ℝ → V d → ℂ := fun s ξ =>
      Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ (Z s) : ℝ) : ℂ)) *
        (freePhase (s - t₀) ξ * 𝓕 F ξ)
    let K' : ℝ → V d → ℂ := fun s ξ =>
      Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ (Z s) : ℝ) : ℂ)) *
        (((-4 * Real.pi * Complex.I * δ⁻¹ * (inner ℝ ξ p : ℂ)) +
          (-4 * Real.pi ^ 2 * Complex.I * (‖ξ‖ ^ 2 : ℂ))) * freePhase (s - t₀) ξ * 𝓕 F ξ)
    have hK_deriv : ∀ ξ s, HasDerivAt (fun r => K r ξ) (K' s ξ) s := fun ξ s => by
      dsimp only [K, K']
      have harg1 : HasDerivAt (fun r : ℝ => Complex.I * ((2 * Real.pi * inner ℝ ξ (Z r) : ℝ) : ℂ))
          (-4 * Real.pi * Complex.I * δ⁻¹ * (inner ℝ ξ p : ℂ)) s := by
        have h1 : HasDerivAt (fun r : ℝ => 2 * Real.pi * inner ℝ ξ (Z r))
            (2 * Real.pi * inner ℝ ξ ((-(2 * δ⁻¹)) • p)) s :=
          ((innerSL ℝ ξ).hasFDerivAt.comp_hasDerivAt s (hZ_d s)).const_mul (2 * Real.pi)
        have h2 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h1).const_mul Complex.I
        refine h2.congr_deriv ?_
        simp only [Complex.ofRealCLM_apply, inner_smul_right]; push_cast; ring
      have harg2 : HasDerivAt (fun r : ℝ => freePhase (r - t₀) ξ)
          ((-4 * Real.pi ^ 2 * Complex.I * (‖ξ‖ ^ 2 : ℂ)) * freePhase (s - t₀) ξ) s := by
        unfold freePhase
        have h1 : HasDerivAt (fun r : ℝ => -(4 * Real.pi ^ 2 * (r - t₀) * ‖ξ‖ ^ 2))
            (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)) s := by
          have := ((((hasDerivAt_id s).sub_const t₀).const_mul (4 * Real.pi ^ 2)).mul_const (‖ξ‖ ^ 2)).neg
          refine this.congr_deriv ?_; ring
        have h2 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h1).const_mul Complex.I
        refine h2.cexp.congr_deriv ?_
        simp only [Function.comp_apply, Complex.ofRealCLM_apply]
        push_cast
        ring
      have hprod := (harg1.cexp).mul (harg2.mul_const (𝓕 F ξ))
      refine hprod.congr_deriv ?_; ring
    have hdom_int : Integrable (fun ξ : V d =>
        (4 * Real.pi * δ⁻¹ * ‖p‖ * (‖ξ‖ ^ 1 * ‖𝓕 F ξ‖)) +
        (4 * Real.pi ^ 2 * (‖ξ‖ ^ 2 * ‖𝓕 F ξ‖))) volume :=
      (((𝓕 F).integrable_pow_mul volume 1).const_mul _).add
        (((𝓕 F).integrable_pow_mul volume 2).const_mul _)
    have hleib := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := Ioo (t - 1) (t + 1)) (F := K) (F' := K') (x₀ := t)
      (Ioo_mem_nhds (by linarith) (by linarith))
      (Eventually.of_forall fun s => (by unfold K freePhase Z; fun_prop : Continuous fun ξ => K s ξ).aestronglyMeasurable)
      (by
        refine (𝓕 F).integrable.norm.mono'
          (by unfold K freePhase Z; fun_prop : Continuous fun ξ => K t ξ).aestronglyMeasurable
          (Eventually.of_forall fun ξ => ?_)
        dsimp only [K]
        rw [norm_mul, norm_mul, show Complex.I * ((2 * Real.pi * inner ℝ ξ (Z t) : ℝ) : ℂ) =
            ((2 * Real.pi * inner ℝ ξ (Z t) : ℝ) : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, one_mul, norm_freePhase, one_mul])
      ((by dsimp only [K']; unfold freePhase Z; fun_prop : Continuous fun ξ => K' t ξ).aestronglyMeasurable)
      (Eventually.of_forall fun ξ s _ => by
        dsimp only [K']
        rw [norm_mul, norm_mul, norm_mul,
          show Complex.I * ((2 * Real.pi * inner ℝ ξ (Z s) : ℝ) : ℂ) =
            ((2 * Real.pi * inner ℝ ξ (Z s) : ℝ) : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, one_mul, norm_freePhase, mul_one]
        refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)).trans ?_
        rw [add_mul]
        refine add_le_add ?_ ?_
        · rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat,
            Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg Real.pi_pos.le,
            Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le), Complex.norm_real,
            Real.norm_eq_abs, pow_one]
          have hcs := abs_real_inner_le_norm ξ p
          calc 4 * Real.pi * δ⁻¹ * |inner ℝ ξ p| * ‖𝓕 F ξ‖
              ≤ 4 * Real.pi * δ⁻¹ * (‖ξ‖ * ‖p‖) * ‖𝓕 F ξ‖ := by gcongr
            _ = 4 * Real.pi * δ⁻¹ * ‖p‖ * (‖ξ‖ * ‖𝓕 F ξ‖) := by ring
        · rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_pow, Complex.norm_ofNat,
            Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg Real.pi_pos.le,
            norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
          exact le_of_eq (by ring))
      hdom_int
      (Eventually.of_forall fun ξ s _ => hK_deriv ξ s)
    -- Identify ∫ ξ, K' t ξ = i * lap (freeEvol (t - t₀) F) (Z t) - 2 δ⁻¹ * fderiv ... p
    have hK'_eq : (∫ ξ : V d, K' t ξ) =
        Complex.I * lap (fun z => freeEvol (t - t₀) F z) (Z t) -
          ((2 * δ⁻¹ : ℝ) : ℂ) * fderiv ℝ (freeEvol (t - t₀) F) (Z t) p := by
      -- Part 1: lap term from hasDerivAt_freeEvol
      have hpart1 : (∫ ξ : V d, Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ (Z t) : ℝ) : ℂ)) *
            ((-4 * Real.pi ^ 2 * Complex.I * (‖ξ‖ ^ 2 : ℂ)) * freePhase (t - t₀) ξ * 𝓕 F ξ)) =
          Complex.I * lap (fun z => freeEvol (t - t₀) F z) (Z t) := by
        -- Directly from lineDerivOp_fourierInv_eq twice, matching hasDerivAt_freeEvol
        have hd1 := hasDerivAt_freeEvol F (Z t) (t - t₀)
        have hd2 : HasDerivAt (fun s : ℝ => freeEvol s F (Z t))
            (∫ ξ : V d, Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ (Z t) : ℝ) : ℂ)) *
              ((-4 * Real.pi ^ 2 * Complex.I * (‖ξ‖ ^ 2 : ℂ)) * freePhase (t - t₀) ξ * 𝓕 F ξ)) (t - t₀) := by
          have hv : ∀ s : ℝ, freeEvol s F (Z t) =
              ∫ ξ : V d, Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ (Z t) : ℝ) : ℂ)) *
                (freePhase s ξ * 𝓕 F ξ) := fun s => by
            rw [freeEvol_apply, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
            refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
            dsimp only
            rw [SchwartzMap.smulLeftCLM_apply_apply (freePhase_hasTemperateGrowth s), smul_eq_mul,
              Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
            congr 2; push_cast; rw [real_inner_comm]; ring
          simp_rw [hv]
          let J : ℝ → V d → ℂ := fun s ξ =>
            Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ (Z t) : ℝ) : ℂ)) *
              (freePhase s ξ * 𝓕 F ξ)
          let J' : ℝ → V d → ℂ := fun s ξ =>
            Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ (Z t) : ℝ) : ℂ)) *
              ((-4 * Real.pi ^ 2 * Complex.I * (‖ξ‖ ^ 2 : ℂ)) * freePhase s ξ * 𝓕 F ξ)
          exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
            (s := Ioo (t - t₀ - 1) (t - t₀ + 1)) (F := J) (F' := J') (x₀ := t - t₀)
            (bound := fun ξ : V d => 4 * Real.pi ^ 2 * (‖ξ‖ ^ 2 * ‖𝓕 F ξ‖))
            (Ioo_mem_nhds (by linarith) (by linarith))
            (Eventually.of_forall fun s =>
              (by dsimp only [J]; unfold freePhase; fun_prop : Continuous fun ξ => J s ξ).aestronglyMeasurable)
            ((𝓕 F).integrable.norm.mono'
              (by dsimp only [J]; unfold freePhase; fun_prop : Continuous fun ξ => J (t - t₀) ξ).aestronglyMeasurable
              (Eventually.of_forall fun ξ => by
                dsimp only [J]
                rw [norm_mul, norm_mul, show Complex.I * ((2 * Real.pi * inner ℝ ξ (Z t) : ℝ) : ℂ) =
                    ((2 * Real.pi * inner ℝ ξ (Z t) : ℝ) : ℂ) * Complex.I by ring,
                  Complex.norm_exp_ofReal_mul_I, one_mul, norm_freePhase, one_mul]))
            ((by dsimp only [J']; unfold freePhase; fun_prop : Continuous fun ξ => J' (t - t₀) ξ).aestronglyMeasurable)
            (Eventually.of_forall fun ξ s _ => by
              dsimp only [J']
              rw [norm_mul, norm_mul, norm_mul,
                show Complex.I * ((2 * Real.pi * inner ℝ ξ (Z t) : ℝ) : ℂ) =
                  ((2 * Real.pi * inner ℝ ξ (Z t) : ℝ) : ℂ) * Complex.I by ring,
                Complex.norm_exp_ofReal_mul_I, one_mul, norm_freePhase, mul_one, norm_mul, norm_mul,
                norm_mul, norm_neg, norm_pow, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
                mul_one, Real.norm_of_nonneg Real.pi_pos.le, norm_pow, Complex.norm_real,
                Real.norm_of_nonneg (norm_nonneg _)]
              exact le_of_eq (by ring))
            (((𝓕 F).integrable_pow_mul volume 2).const_mul _)
            (Eventually.of_forall fun ξ s _ => by
              dsimp only [J, J']
              unfold freePhase
              have h1 : HasDerivAt (fun r : ℝ => -(4 * Real.pi ^ 2 * r * ‖ξ‖ ^ 2))
                  (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)) s := by
                have := (((hasDerivAt_id s).const_mul (4 * Real.pi ^ 2)).mul_const (‖ξ‖ ^ 2)).neg
                refine this.congr_deriv ?_; ring
              have h2 := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h1).const_mul Complex.I).cexp
              have h3 := (h2.mul_const (𝓕 F ξ)).const_mul
                (Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ (Z t) : ℝ) : ℂ)))
              exact h3.congr_deriv (by simp only [Complex.ofRealCLM_apply, Function.comp_apply]; push_cast; ring))).2
        exact hd2.unique hd1
      -- Part 2: fderiv term via lineDerivOp_fourierInv_eq
      have hpart2 : (∫ ξ : V d, Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ (Z t) : ℝ) : ℂ)) *
            ((-4 * Real.pi * Complex.I * δ⁻¹ * (inner ℝ ξ p : ℂ)) * freePhase (t - t₀) ξ * 𝓕 F ξ)) =
          -((2 * δ⁻¹ : ℝ) : ℂ) * fderiv ℝ (freeEvol (t - t₀) F) (Z t) p := by
        have hin_tg : (fun ξ : V d => inner ℝ ξ p).HasTemperateGrowth :=
          ((innerSL ℝ).flip p).hasTemperateGrowth
        have hfd : fderiv ℝ (freeEvol (t - t₀) F) (Z t) p =
            ∫ ξ : V d, Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ (Z t) : ℝ) : ℂ)) *
              ((2 * Real.pi * Complex.I * (inner ℝ ξ p : ℂ)) * freePhase (t - t₀) ξ * 𝓕 F ξ) := by
          rw [← SchwartzMap.lineDerivOp_apply_eq_fderiv, freeEvol_apply,
            SchwartzMap.lineDerivOp_fourierInv_eq, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
          refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
          dsimp only
          have harg : (𝐞 (inner ℝ ξ (Z t)) : ℂ) =
              Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ (Z t) : ℝ) : ℂ)) := by
            rw [Real.fourierChar_apply]; congr 1; push_cast; ring
          rw [Circle.smul_def, harg]
          simp only [smul_apply, SchwartzMap.smulLeftCLM_apply_apply hin_tg,
            SchwartzMap.smulLeftCLM_apply_apply (freePhase_hasTemperateGrowth _),
            smul_eq_mul, Complex.real_smul]
          ring
        rw [hfd, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        dsimp only
        push_cast; ring
      have hint1 : Integrable (fun ξ : V d =>
          Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ (Z t) : ℝ) : ℂ)) *
            ((-4 * Real.pi ^ 2 * Complex.I * (‖ξ‖ ^ 2 : ℂ)) * freePhase (t - t₀) ξ * 𝓕 F ξ)) volume := by
        refine (((𝓕 F).integrable_pow_mul volume 2).const_mul (4 * Real.pi ^ 2)).mono'
          (by unfold freePhase; fun_prop : Continuous fun ξ => _).aestronglyMeasurable
          (Eventually.of_forall fun ξ => by
            rw [norm_mul, norm_mul, norm_mul,
              show Complex.I * ((2 * Real.pi * inner ℝ ξ (Z t) : ℝ) : ℂ) =
                ((2 * Real.pi * inner ℝ ξ (Z t) : ℝ) : ℂ) * Complex.I by ring,
              Complex.norm_exp_ofReal_mul_I, one_mul, norm_freePhase, mul_one, norm_mul, norm_mul,
              norm_mul, norm_neg, norm_pow, norm_pow, Complex.norm_ofNat, Complex.norm_real,
              Complex.norm_I, mul_one, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_real,
              Real.norm_of_nonneg (norm_nonneg _)]
            exact le_of_eq (by ring))
      have hint2 : Integrable (fun ξ : V d =>
          Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ (Z t) : ℝ) : ℂ)) *
            ((-4 * Real.pi * Complex.I * δ⁻¹ * (inner ℝ ξ p : ℂ)) * freePhase (t - t₀) ξ * 𝓕 F ξ)) volume := by
        refine (((𝓕 F).integrable_pow_mul volume 1).const_mul (4 * Real.pi * δ⁻¹ * ‖p‖)).mono'
          (by unfold freePhase; fun_prop : Continuous fun ξ => _).aestronglyMeasurable
          (Eventually.of_forall fun ξ => by
            rw [norm_mul, norm_mul, norm_mul,
              show Complex.I * ((2 * Real.pi * inner ℝ ξ (Z t) : ℝ) : ℂ) =
                ((2 * Real.pi * inner ℝ ξ (Z t) : ℝ) : ℂ) * Complex.I by ring,
              Complex.norm_exp_ofReal_mul_I, one_mul, norm_freePhase, mul_one, norm_mul, norm_mul,
              norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
              mul_one, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_real,
              Real.norm_of_nonneg (inv_nonneg.mpr hδ.le), Complex.norm_real, Real.norm_eq_abs, pow_one]
            have hcs := abs_real_inner_le_norm ξ p
            calc 4 * Real.pi * δ⁻¹ * |inner ℝ ξ p| * ‖𝓕 F ξ‖
                ≤ 4 * Real.pi * δ⁻¹ * (‖ξ‖ * ‖p‖) * ‖𝓕 F ξ‖ := by gcongr
              _ = 4 * Real.pi * δ⁻¹ * ‖p‖ * (‖ξ‖ * ‖𝓕 F ξ‖) := by ring)
      have hsplit : (fun ξ : V d => K' t ξ) =
          fun ξ =>
            Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ (Z t) : ℝ) : ℂ)) *
              ((-4 * Real.pi * Complex.I * δ⁻¹ * (inner ℝ ξ p : ℂ)) * freePhase (t - t₀) ξ * 𝓕 F ξ) +
            Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ (Z t) : ℝ) : ℂ)) *
              ((-4 * Real.pi ^ 2 * Complex.I * (‖ξ‖ ^ 2 : ℂ)) * freePhase (t - t₀) ξ * 𝓕 F ξ) := by
        ext ξ; dsimp only [K']; ring
      rw [hsplit, integral_add hint2 hint1, hpart1, hpart2]
      ring
    have hres := hleib.2
    rw [hK'_eq] at hres
    exact hres.congr_of_eventuallyEq (Eventually.of_forall fun s => hG_eq s)
  -- Now compute spatial Laplacian of freeWave h y p t₀ F t at x!
  have hlap_wave : lap (freeWave h y p t₀ F t) x =
      c₀ * Φ t * (-(‖p‖ ^ 2 / h ^ 2 : ℂ) * G t +
        (2 * Complex.I / (h * δ) : ℂ) * fderiv ℝ (freeEvol (t - t₀) F) (Z t) p +
        (h⁻¹ : ℂ) * lap (fun z => freeEvol (t - t₀) F z) (Z t)) := by
    rw [lap_eq_sum_partialAt (freeWave_contDiff_space h y p t₀ F t) x]
    let H : 𝓢(V d, ℂ) := freeEvol (t - t₀) F
    let ψ : V d → ℂ := fun q =>
      Complex.exp (Complex.I * (((inner ℝ p (q - y) - ‖p‖ ^ 2 * (t - t₀)) / h : ℝ) : ℂ))
    let ζ : V d → V d := fun q => δ⁻¹ • (q - y - (2 * (t - t₀)) • p)
    have hψ_part : ∀ (i : Fin d) (q : V d),
        partialAt i ψ q = (Complex.I * (((inner ℝ p (axis i)) / h : ℝ) : ℂ)) * ψ q := fun i q => by
      unfold partialAt
      have h1 : HasFDerivAt (fun r : V d => (inner ℝ p (r - y) - ‖p‖ ^ 2 * (t - t₀)) / h)
          (h⁻¹ • innerSL ℝ p) q := by
        have hfun : (fun r : V d => (inner ℝ p (r - y) - ‖p‖ ^ 2 * (t - t₀)) / h) =
            fun r => h⁻¹ * (inner ℝ p (r - y) - ‖p‖ ^ 2 * (t - t₀)) := by ext r; ring
        rw [hfun]
        have := (((innerSL ℝ p).hasFDerivAt.comp q ((hasFDerivAt_id q).sub_const y)).sub_const
          (‖p‖ ^ 2 * (t - t₀))).const_mul h⁻¹
        refine this.congr_fderiv ?_
        ext w; simp [innerSL_apply_apply]
      have h2 := ((Complex.ofRealCLM.hasFDerivAt.comp q h1).const_mul Complex.I).cexp
      change fderiv ℝ (fun r => Complex.exp (Complex.I *
        ((Complex.ofRealCLM ∘ fun r => (inner ℝ p (r - y) - ‖p‖ ^ 2 * (t - t₀)) / h) r))) q (axis i) = _
      rw [h2.fderiv]
      simp [Complex.ofRealCLM_apply, innerSL_apply_apply, ψ]
      ring
    have hζ_fd : ∀ q : V d, HasFDerivAt ζ (δ⁻¹ • ContinuousLinearMap.id ℝ (V d)) q := fun q => by
      exact ((((hasFDerivAt_id q).sub_const y).sub_const _).const_smul δ⁻¹).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => rfl)
    have hH_part : ∀ (i : Fin d) (q : V d),
        partialAt i (fun r => H (ζ r)) q = (δ⁻¹ : ℂ) * (coordDeriv i H (ζ q)) := fun i q => by
      unfold partialAt
      have h1 := ((H.smooth ⊤).differentiable (by simp) (ζ q)).hasFDerivAt.comp q (hζ_fd q)
      change fderiv ℝ (⇑H ∘ ζ) q (axis i) = _
      rw [h1.fderiv]
      simp [Complex.real_smul, coordDeriv_apply]
    have hwave_eq : freeWave h y p t₀ F t = fun q => c₀ * (ψ q * H (ζ q)) := by
      ext q; unfold freeWave; dsimp only [c₀, ψ, H, ζ]; ring
    have hpart1 : ∀ (i : Fin d) (q : V d),
        partialAt i (freeWave h y p t₀ F t) q =
          c₀ * ((Complex.I * (((inner ℝ p (axis i)) / h : ℝ) : ℂ)) * ψ q * H (ζ q) +
            (δ⁻¹ : ℂ) * ψ q * coordDeriv i H (ζ q)) := fun i q => by
      rw [hwave_eq]
      unfold partialAt
      have hdψ : DifferentiableAt ℝ ψ q := by
        have hcd : ContDiff ℝ ∞ ψ := by
          unfold ψ
          exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ((((innerSL ℝ p).contDiff.comp
            (contDiff_id.sub contDiff_const)).sub contDiff_const).div_const h))).cexp
        exact hcd.differentiable (by simp) q
      have hdH : DifferentiableAt ℝ (fun r => H (ζ r)) q :=
        ((H.smooth ⊤).differentiable (by simp) (ζ q)).comp q (hζ_fd q).differentiableAt
      have hmul := (hdψ.hasFDerivAt.mul hdH.hasFDerivAt).const_mul c₀
      change fderiv ℝ (fun q => c₀ * ((ψ * fun r => H (ζ r)) q)) q (axis i) = _
      rw [hmul.fderiv]
      simp
      rw [show fderiv ℝ (fun r => H (ζ r)) q (axis i) = partialAt i (fun r => H (ζ r)) q from rfl,
        show fderiv ℝ ψ q (axis i) = partialAt i ψ q from rfl, hψ_part i q, hH_part i q]
      push_cast
      ring
    have hpart2 : ∀ i : Fin d,
        partialAt i (partialAt i (freeWave h y p t₀ F t)) x =
          c₀ * Φ t * (-( (((inner ℝ p (axis i)) / h : ℝ) : ℂ) ^ 2 ) * H (Z t) +
            (2 * Complex.I * (((inner ℝ p (axis i)) / h : ℝ) : ℂ) * (δ⁻¹ : ℂ)) * coordDeriv i H (Z t) +
            ((δ⁻¹ : ℂ) ^ 2) * coordDeriv i (coordDeriv i H) (Z t)) := fun i => by
      have hf1 : partialAt i (freeWave h y p t₀ F t) = fun q =>
          c₀ * ((Complex.I * (((inner ℝ p (axis i)) / h : ℝ) : ℂ)) * (ψ q * H (ζ q)) +
            (δ⁻¹ : ℂ) * (ψ q * coordDeriv i H (ζ q))) := by
        ext q; rw [hpart1 i q]; ring
      rw [hf1]
      unfold partialAt
      have hdψ : DifferentiableAt ℝ ψ x := by
        have hcd : ContDiff ℝ ∞ ψ := by
          unfold ψ
          exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ((((innerSL ℝ p).contDiff.comp
            (contDiff_id.sub contDiff_const)).sub contDiff_const).div_const h))).cexp
        exact hcd.differentiable (by simp) x
      have hdH : DifferentiableAt ℝ (fun r => H (ζ r)) x :=
        ((H.smooth ⊤).differentiable (by simp) (ζ x)).comp x (hζ_fd x).differentiableAt
      have hdHD : DifferentiableAt ℝ (fun r => coordDeriv i H (ζ r)) x :=
        (((coordDeriv i H).smooth ⊤).differentiable (by simp) (ζ x)).comp x (hζ_fd x).differentiableAt
      have h1 := (hdψ.hasFDerivAt.mul hdH.hasFDerivAt).const_mul
        (Complex.I * (((inner ℝ p (axis i)) / h : ℝ) : ℂ))
      have h2 := (hdψ.hasFDerivAt.mul hdHD.hasFDerivAt).const_mul (δ⁻¹ : ℂ)
      have h3 := (h1.add h2).const_mul c₀
      change fderiv ℝ (fun q => c₀ * (((fun q => (Complex.I * (((inner ℝ p (axis i)) / h : ℝ) : ℂ)) *
        ((ψ * fun r => H (ζ r)) q)) + fun q => (δ⁻¹ : ℂ) * ((ψ * fun r => coordDeriv i H (ζ r)) q)) q)) x (axis i) = _
      rw [h3.fderiv]
      simp
      have hHD_part : partialAt i (fun r => coordDeriv i H (ζ r)) x =
          (δ⁻¹ : ℂ) * coordDeriv i (coordDeriv i H) (ζ x) := by
        unfold partialAt
        have hc := (((coordDeriv i H).smooth ⊤).differentiable (by simp) (ζ x)).hasFDerivAt.comp x (hζ_fd x)
        change fderiv ℝ (⇑(coordDeriv i H) ∘ ζ) x (axis i) = _
        rw [hc.fderiv]
        simp [Complex.real_smul, coordDeriv_apply]
      rw [show fderiv ℝ (fun r => H (ζ r)) x (axis i) = partialAt i (fun r => H (ζ r)) x from rfl,
        show fderiv ℝ ψ x (axis i) = partialAt i ψ x from rfl,
        show fderiv ℝ (fun r => coordDeriv i H (ζ r)) x (axis i) = partialAt i (fun r => coordDeriv i H (ζ r)) x from rfl,
        hψ_part i x, hH_part i x, hHD_part]
      have hψx : ψ x = Φ t := rfl
      have hζx : ζ x = Z t := rfl
      rw [hψx, hζx]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      push_cast
      rw [← inv_pow]
      linear_combination (c₀ * Φ t * (((inner ℝ p (axis i) : ℂ) / (h : ℂ)) ^ 2) * H (Z t)) * hI2
    simp_rw [hpart2]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    -- Sum 1: -(‖p‖^2 / h^2) * G t
    have hs1 : (∑ i : Fin d, -((((inner ℝ p (axis i)) / h : ℝ) : ℂ) ^ 2) * H (Z t)) =
        -(‖p‖ ^ 2 / h ^ 2 : ℂ) * G t := by
      rw [← Finset.sum_mul, Finset.sum_neg_distrib]
      have hsum_p : (∑ i : Fin d, (((inner ℝ p (axis i)) / h : ℝ) : ℂ) ^ 2) = (‖p‖ ^ 2 / h ^ 2 : ℂ) := by
        have hR : (∑ i : Fin d, (inner ℝ p (axis i) / h) ^ 2) = ‖p‖ ^ 2 / h ^ 2 := by
          simp_rw [div_pow, ← Finset.sum_div, EuclideanSpace.norm_sq_eq]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [axis, EuclideanSpace.inner_single_right]
        have hC := congrArg (fun r : ℝ => (r : ℂ)) hR
        push_cast at hC
        simp_rw [Complex.ofReal_div]
        exact hC
      rw [hsum_p]
    -- Sum 2: (2i / (h δ)) * fderiv H (Z t) p
    have hs2 : (∑ i : Fin d, (2 * Complex.I * (((inner ℝ p (axis i)) / h : ℝ) : ℂ) * (δ⁻¹ : ℂ)) *
          coordDeriv i H (Z t)) =
        (2 * Complex.I / (h * δ) : ℂ) * fderiv ℝ H (Z t) p := by
      have hp_exp : p = ∑ i : Fin d, inner ℝ p (axis i) • axis i := by
        ext m
        have h1 : (∑ j : Fin d, inner ℝ p (axis j) • axis j) m =
            ∑ j : Fin d, (inner ℝ p (axis j) • axis j) m := by simp
        rw [h1]
        have h2 : ∀ j : Fin d, (inner ℝ p (axis j) • axis j) m = if j = m then p m else 0 := fun j => by
          rw [PiLp.smul_apply, smul_eq_mul, axis, EuclideanSpace.inner_single_right, one_mul, conj_trivial]
          have hsing : (EuclideanSpace.single j (1 : ℝ)) m = if m = j then 1 else 0 := by
            simp [EuclideanSpace.single, PiLp.single_apply]
          rw [hsing]
          by_cases h : m = j
          · subst h; simp
          · simp [h, Ne.symm h]
        simp_rw [h2, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      conv_rhs => rw [hp_exp]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(fderiv ℝ H (Z t)).map_smul, Complex.real_smul, coordDeriv_apply]
      push_cast; ring
    -- Sum 3: h⁻¹ * lap H (Z t)
    have hs3 : (∑ i : Fin d, ((δ⁻¹ : ℂ) ^ 2) * coordDeriv i (coordDeriv i H) (Z t)) =
        (h⁻¹ : ℂ) * lap (fun z => H z) (Z t) := by
      rw [← Finset.mul_sum, lap_eq_sum_partialAt (H.smooth ⊤) (Z t)]
      have hinv2 : ((δ⁻¹ : ℂ) ^ 2) = (h⁻¹ : ℂ) := by
        rw [inv_pow, ← Complex.ofReal_pow, hδ2]
      rw [hinv2]
      congr 1
    rw [hs1, hs2, hs3]
  -- Combine product rule for `c₀ * Φ s * G s` and match `i h * lap`!
  have hprod : HasDerivAt (fun s : ℝ => c₀ * Φ s * G s)
      (c₀ * (((-Complex.I * ((‖p‖ ^ 2 / h : ℝ) : ℂ)) * Φ t) * G t +
        Φ t * (Complex.I * lap (fun z => freeEvol (t - t₀) F z) (Z t) -
          ((2 * δ⁻¹ : ℝ) : ℂ) * fderiv ℝ (freeEvol (t - t₀) F) (Z t) p))) t := by
    have h1 := (hΦ_d.mul hG_d).const_mul c₀
    have heq : (fun s : ℝ => c₀ * Φ s * G s) = fun s => c₀ * (Φ s * G s) := by ext s; ring
    rw [heq]
    exact h1
  have hfun_eq : (fun s : ℝ => freeWave h y p t₀ F s x) = fun s => c₀ * Φ s * G s := rfl
  rw [hfun_eq, hlap_wave]
  refine hprod.congr_deriv ?_
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hδC : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  push_cast
  field_simp [hhC, hδC]
  linear_combination
    -(2 * c₀ * Φ t * (h : ℂ) * fderiv ℝ (freeEvol (t - t₀) F) (Z t) p) * hI2

/-- Exact free autocorrelation identity:
`∫ x : V d, conj (packet h x₀ p x) * freeWave h x₀ p 0 gaussSchwartz t x = corr0 h p t`! -/
theorem inner_packet_freeWave_gauss {h : ℝ} (hh : 0 < h) (x₀ p : V d) (t : ℝ) :
    (∫ x : V d, conj (packet h x₀ p x) * freeWave h x₀ p 0 gaussSchwartz t x) = corr0 h p t := by
  let δ : ℝ := Real.sqrt h
  have hδ : 0 < δ := Real.sqrt_pos.mpr hh
  have hδ2 : δ ^ 2 = h := Real.sq_sqrt hh.le
  -- Change variable x = x₀ + δ • Z:
  -- conj (packet h x₀ p (x₀ + δ Z)) * freeWave h x₀ p 0 gaussSchwartz t (x₀ + δ Z)
  -- = δ^(-d) * exp(-i ‖p‖² t / h) * conj(gauss Z) * freeEvol t gaussSchwartz (Z - (2 t / δ) • p)
  have hcov : (∫ x : V d, conj (packet h x₀ p x) * freeWave h x₀ p 0 gaussSchwartz t x) =
      Complex.exp (-Complex.I * ((t * ‖p‖ ^ 2 / h : ℝ) : ℂ)) *
        ∫ Z : V d, inner ℂ (gaussSchwartz Z) (freeEvol t gaussSchwartz (Z - (2 * t / δ) • p)) := by
    have hshift := MeasureTheory.integral_add_left_eq_self (μ := volume)
      (fun u : V d => conj (packet h x₀ p u) * freeWave h x₀ p 0 gaussSchwartz t u) x₀
    rw [← hshift]
    have hscale := Measure.integral_comp_smul (μ := (volume : Measure (V d)))
      (fun u : V d => conj (packet h x₀ p (x₀ + u)) * freeWave h x₀ p 0 gaussSchwartz t (x₀ + u)) δ
    rw [finrank_euclideanSpace_fin, abs_inv, abs_of_pos (pow_pos hδ d)] at hscale
    have hinv_scale : (∫ u : V d, conj (packet h x₀ p (x₀ + u)) *
          freeWave h x₀ p 0 gaussSchwartz t (x₀ + u)) =
        (δ ^ d : ℝ) • ∫ Z : V d, conj (packet h x₀ p (x₀ + δ • Z)) *
          freeWave h x₀ p 0 gaussSchwartz t (x₀ + δ • Z) := by
      rw [hscale, smul_smul, mul_inv_cancel₀ (pow_pos hδ d).ne', one_smul]
    rw [hinv_scale, Complex.real_smul, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun Z => ?_)
    unfold packet freeWave
    simp only [add_sub_cancel_left, sub_zero, map_mul, Complex.conj_ofReal]
    have hZ1 : δ⁻¹ • (δ • Z) = Z := by rw [smul_smul, inv_mul_cancel₀ hδ.ne', one_smul]
    have hZ2 : δ⁻¹ • (δ • Z - (2 * t) • p) = Z - (2 * t / δ) • p := by
      rw [smul_sub, hZ1, smul_smul]; congr 2; ring
    change ((δ ^ d : ℝ) : ℂ) *
        ((((δ ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * conj (Complex.exp (Complex.I * ((inner ℝ p (δ • Z) / h : ℝ) : ℂ))) *
          (gauss (δ⁻¹ • (δ • Z)) : ℂ)) *
        (((δ ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (((inner ℝ p (δ • Z) - ‖p‖ ^ 2 * t) / h : ℝ) : ℂ)) *
          freeEvol t gaussSchwartz (δ⁻¹ • (δ • Z - (2 * t) • p)))) = _
    rw [hZ1, hZ2, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    have hpow_d : ((δ ^ d : ℝ) : ℂ) * ((δ ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * ((δ ^ (-(d : ℝ) / 2) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.rpow_natCast δ d,
        ← Real.rpow_add hδ, ← Real.rpow_add hδ,
        show (d : ℝ) + -(d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one]
    have hexp_mul : Complex.exp (-Complex.I * ((inner ℝ p (δ • Z) / h : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (((inner ℝ p (δ • Z) - ‖p‖ ^ 2 * t) / h : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * ((t * ‖p‖ ^ 2 / h : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hin_eq : inner ℂ (gaussSchwartz Z) (freeEvol t gaussSchwartz (Z - (2 * t / δ) • p)) =
        (gauss Z : ℂ) * freeEvol t gaussSchwartz (Z - (2 * t / δ) • p) := by
      rw [RCLike.inner_apply, gaussSchwartz_apply, Complex.conj_ofReal, mul_comm]
    rw [hin_eq]
    calc
      ((δ ^ d : ℝ) : ℂ) *
          ((((δ ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (-Complex.I * ((inner ℝ p (δ • Z) / h : ℝ) : ℂ)) * (gauss Z : ℂ)) *
          (((δ ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (((inner ℝ p (δ • Z) - ‖p‖ ^ 2 * t) / h : ℝ) : ℂ)) *
            freeEvol t gaussSchwartz (Z - (2 * t / δ) • p)))
          = (((δ ^ d : ℝ) : ℂ) * ((δ ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * ((δ ^ (-(d : ℝ) / 2) : ℝ) : ℂ)) *
              (Complex.exp (-Complex.I * ((inner ℝ p (δ • Z) / h : ℝ) : ℂ)) *
               Complex.exp (Complex.I * (((inner ℝ p (δ • Z) - ‖p‖ ^ 2 * t) / h : ℝ) : ℂ))) *
              ((gauss Z : ℂ) * freeEvol t gaussSchwartz (Z - (2 * t / δ) • p)) := by ring
      _ = Complex.exp (-Complex.I * ((t * ‖p‖ ^ 2 / h : ℝ) : ℂ)) *
            ((gauss Z : ℂ) * freeEvol t gaussSchwartz (Z - (2 * t / δ) • p)) := by
            rw [hpow_d, hexp_mul, one_mul]
  rw [hcov]
  -- Evaluate the Z-integral via Plancherel (expanding freeEvol t gaussSchwartz via 𝓕⁻ and Fubini)!
  let a : V d := (2 * t / δ) • p
  have hpl : (∫ Z : V d, inner ℂ (gaussSchwartz Z) (freeEvol t gaussSchwartz (Z - a))) =
      ∫ ξ : V d, ‖𝓕 (gaussSchwartz (d := d)) ξ‖ ^ 2 *
        Complex.exp (-Complex.I * ((2 * Real.pi * inner ℝ ξ a : ℝ) : ℂ)) * freePhase t ξ := by
    -- Write freeEvol t gaussSchwartz (Z - a) as Fourier inverse integral and swap integrals
    have hfe : ∀ Z : V d, freeEvol t gaussSchwartz (Z - a) =
        ∫ ξ : V d, Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ (Z - a) : ℝ) : ℂ)) *
          (freePhase t ξ * 𝓕 gaussSchwartz ξ) := fun Z => by
      rw [freeEvol_apply, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [SchwartzMap.smulLeftCLM_apply_apply (freePhase_hasTemperateGrowth t), smul_eq_mul,
        Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
      congr 2; push_cast; rw [real_inner_comm]; ring
    have hprod_int : Integrable (fun q : V d × V d =>
        conj (gaussSchwartz q.1) *
          (Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ q.2 (q.1 - a) : ℝ) : ℂ)) *
            (freePhase t q.2 * 𝓕 gaussSchwartz q.2))) (volume.prod volume) := by
      have hdom : Integrable (fun q : V d × V d => ‖gaussSchwartz q.1‖ * ‖𝓕 gaussSchwartz q.2‖)
          (volume.prod volume) :=
        gaussSchwartz.integrable.norm.mul_prod (𝓕 gaussSchwartz).integrable.norm
      refine hdom.mono' (by unfold freePhase; fun_prop : Continuous fun q : V d × V d => _).aestronglyMeasurable
        (Eventually.of_forall fun q => ?_)
      rw [norm_mul, Complex.norm_conj, norm_mul, norm_mul,
        show Complex.I * ((2 * Real.pi * inner ℝ q.2 (q.1 - a) : ℝ) : ℂ) =
          ((2 * Real.pi * inner ℝ q.2 (q.1 - a) : ℝ) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, norm_freePhase, one_mul]
    have h1 : (∫ Z : V d, inner ℂ (gaussSchwartz Z) (freeEvol t gaussSchwartz (Z - a))) =
        ∫ Z : V d, ∫ ξ : V d, conj (gaussSchwartz Z) *
          (Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ (Z - a) : ℝ) : ℂ)) *
            (freePhase t ξ * 𝓕 gaussSchwartz ξ)) := by
      refine integral_congr_ae (Eventually.of_forall fun Z => ?_)
      dsimp only
      rw [RCLike.inner_apply, mul_comm, hfe Z, ← integral_const_mul]
    rw [h1, MeasureTheory.integral_integral_swap hprod_int]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    have hsplit : (fun Z : V d => conj (gaussSchwartz Z) *
          (Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ (Z - a) : ℝ) : ℂ)) *
            (freePhase t ξ * 𝓕 gaussSchwartz ξ))) =
        fun Z => (Complex.exp (-Complex.I * ((2 * Real.pi * inner ℝ ξ a : ℝ) : ℂ)) *
            freePhase t ξ * 𝓕 gaussSchwartz ξ) *
          (Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ Z : ℝ) : ℂ)) * conj (gaussSchwartz Z)) := by
      ext Z
      have hexp : Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ (Z - a) : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * ((2 * Real.pi * inner ℝ ξ a : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ Z : ℝ) : ℂ)) := by
        rw [← Complex.exp_add, inner_sub_right]; congr 1; push_cast; ring
      rw [hexp]; ring
    rw [hsplit, integral_const_mul]
    have hconj_F : (∫ Z : V d, Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ Z : ℝ) : ℂ)) *
          conj (gaussSchwartz Z)) = conj (𝓕 gaussSchwartz ξ) := by
      rw [SchwartzMap.fourier_coe, Real.fourier_eq, ← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun Z => ?_)
      dsimp only
      rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, map_mul, ← Complex.exp_conj]
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      congr 2; push_cast; rw [real_inner_comm]; ring
    rw [hconj_F]
    have hnormsq : 𝓕 (gaussSchwartz (d := d)) ξ * conj (𝓕 gaussSchwartz ξ) =
        ((‖𝓕 (gaussSchwartz (d := d)) ξ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc
      Complex.exp (-Complex.I * ((2 * Real.pi * inner ℝ ξ a : ℝ) : ℂ)) * freePhase t ξ *
          𝓕 gaussSchwartz ξ * conj (𝓕 gaussSchwartz ξ)
          = (𝓕 gaussSchwartz ξ * conj (𝓕 gaussSchwartz ξ)) *
              Complex.exp (-Complex.I * ((2 * Real.pi * inner ℝ ξ a : ℝ) : ℂ)) * freePhase t ξ := by ring
      _ = ((‖𝓕 (gaussSchwartz (d := d)) ξ‖ : ℂ) ^ 2) *
            Complex.exp (-Complex.I * ((2 * Real.pi * inner ℝ ξ a : ℝ) : ℂ)) * freePhase t ξ := by
            rw [hnormsq, Complex.ofReal_pow]
  rw [hpl, ← integral_const_mul]
  -- Substitute ζ = (2π) • ξ!
  unfold corr0
  have hcov2 := Measure.integral_comp_smul (μ := (volume : Measure (V d)))
    (fun ζ : V d => ((gauss ζ : ℂ) ^ 2) * Complex.exp (-Complex.I * ((t * ‖p + δ • ζ‖ ^ 2 / h : ℝ) : ℂ)))
    (2 * Real.pi)
  rw [finrank_euclideanSpace_fin, abs_inv,
    abs_of_pos (pow_pos (by positivity : (0 : ℝ) < 2 * Real.pi) d)] at hcov2
  have hcorr_eq : (∫ ζ : V d, ((gauss ζ : ℂ) ^ 2) *
        Complex.exp (-Complex.I * ((t * ‖p + δ • ζ‖ ^ 2 / h : ℝ) : ℂ))) =
      (((2 * Real.pi) ^ d : ℝ) : ℂ) * ∫ ξ : V d, ((gauss ((2 * Real.pi) • ξ) : ℂ) ^ 2) *
        Complex.exp (-Complex.I * ((t * ‖p + δ • ((2 * Real.pi) • ξ)‖ ^ 2 / h : ℝ) : ℂ)) := by
    have h1 := congrArg (((2 * Real.pi) ^ d : ℝ) • ·) hcov2
    rw [smul_smul, mul_inv_cancel₀ (pow_pos (by positivity : (0 : ℝ) < 2 * Real.pi) d).ne', one_smul,
      Complex.real_smul] at h1
    exact h1.symm
  rw [hcorr_eq, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only
  have hnorm_sq_fg : ((‖𝓕 (gaussSchwartz (d := d)) ξ‖ : ℂ) ^ 2) =
      (((2 * Real.pi) ^ d : ℝ) : ℂ) * ((gauss ((2 * Real.pi) • ξ) : ℂ) ^ 2) := by
    rw [fourier_gaussSchwartz ξ, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (gauss_pos _).le),
      ← Complex.ofReal_pow, mul_pow,
      ← Real.rpow_natCast ((2 * Real.pi) ^ _), ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      show ((d : ℝ) / 2) * (2 : ℕ) = (d : ℝ) by norm_num, Real.rpow_natCast,
      Complex.ofReal_mul, Complex.ofReal_pow (gauss ((2 * Real.pi) • ξ)) 2]
  rw [hnorm_sq_fg]
  unfold freePhase
  have hcomb : Complex.exp (-Complex.I * ((t * ‖p‖ ^ 2 / h : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((2 * Real.pi * inner ℝ ξ a : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((t * ‖p + δ • ((2 * Real.pi) • ξ)‖ ^ 2 / h : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hnorm_exp : ‖p + δ • ((2 * Real.pi) • ξ)‖ ^ 2 =
        ‖p‖ ^ 2 + 2 * δ * (2 * Real.pi) * inner ℝ p ξ + h * (4 * Real.pi ^ 2) * ‖ξ‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hδ.le,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        inner_smul_right, inner_smul_right, mul_pow, mul_pow, hδ2]
      ring
    rw [hnorm_exp]
    dsimp only [a]
    rw [inner_smul_right, real_inner_comm ξ p]
    have hδC : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
    have hδ2C : (δ : ℂ) ^ 2 = (h : ℂ) := by exact_mod_cast hδ2
    push_cast
    rw [← hδ2C]
    field_simp [hδC]
    ring
  calc
    Complex.exp (-Complex.I * ((t * ‖p‖ ^ 2 / h : ℝ) : ℂ)) *
        ((((2 * Real.pi) ^ d : ℝ) : ℂ) * (gauss ((2 * Real.pi) • ξ) : ℂ) ^ 2 *
          Complex.exp (-Complex.I * ((2 * Real.pi * inner ℝ ξ a : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) : ℂ)))
        = (((2 * Real.pi) ^ d : ℝ) : ℂ) * ((gauss ((2 * Real.pi) • ξ) : ℂ) ^ 2 *
            (Complex.exp (-Complex.I * ((t * ‖p‖ ^ 2 / h : ℝ) : ℂ)) *
             Complex.exp (-Complex.I * ((2 * Real.pi * inner ℝ ξ a : ℝ) : ℂ)) *
             Complex.exp (Complex.I * ((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) : ℂ)))) := by ring
    _ = (((2 * Real.pi) ^ d : ℝ) : ℂ) * ((gauss ((2 * Real.pi) • ξ) : ℂ) ^ 2 *
          Complex.exp (-Complex.I * ((t * ‖p + δ • ((2 * Real.pi) • ξ)‖ ^ 2 / h : ℝ) : ℂ))) := by
          rw [hcomb]

/-! ## Section 5: Phase-space overlap decay (Section 11.3, line 1668) -/

/-- Weighted `L²` norm in position space bounded by `schwartzL2 m F`. -/
theorem weighted_L2_le_schwartzL2 (m : ℕ) (F : 𝓢(V d, ℂ)) :
    Integrable (fun Z : V d => ((1 + ‖Z‖) ^ m * ‖F Z‖) ^ 2) volume ∧
    Real.sqrt (∫ Z : V d, ((1 + ‖Z‖) ^ m * ‖F Z‖) ^ 2) ≤ (1 + (d : ℝ)) ^ m * schwartzL2 m F := by
  induction m generalizing F with
  | zero =>
    simp only [pow_zero, one_mul, schwartzL2, normL2S]
    exact ⟨(F.memLp 2 (by norm_num)).norm.integrable_sq, le_rfl⟩
  | succ m ih =>
    have hnorm_le_sum : ∀ Z : V d, ‖Z‖ ≤ ∑ i : Fin d, |inner ℝ Z (axis i)| := fun Z => by
      have h1 : ‖Z‖ ^ 2 ≤ (∑ i : Fin d, |inner ℝ Z (axis i)|) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hax : ∀ i : Fin d, ‖Z i‖ ^ 2 = |inner ℝ Z (axis i)| ^ 2 := fun i => by
          simp [axis, EuclideanSpace.inner_single_right]
        simp_rw [hax]
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
      nlinarith [norm_nonneg Z, Finset.sum_nonneg (s := Finset.univ) fun (i : Fin d) _ => abs_nonneg (inner ℝ Z (axis i))]
    have hpt : ∀ Z : V d, (1 + ‖Z‖) ^ (m + 1) * ‖F Z‖ ≤
        (1 + ‖Z‖) ^ m * ‖F Z‖ + ∑ i : Fin d, (1 + ‖Z‖) ^ m * ‖coordMul i F Z‖ := fun Z => by
      have hcoord : ∀ i : Fin d, ‖coordMul i F Z‖ = |inner ℝ Z (axis i)| * ‖F Z‖ := fun i => by
        rw [coordMul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      simp_rw [hcoord]
      have hsum_eq : (∑ i : Fin d, (1 + ‖Z‖) ^ m * (|inner ℝ Z (axis i)| * ‖F Z‖)) =
          (∑ i : Fin d, |inner ℝ Z (axis i)|) * ((1 + ‖Z‖) ^ m * ‖F Z‖) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [pow_succ', hsum_eq]
      nlinarith [hnorm_le_sum Z, show (0 : ℝ) ≤ (1 + ‖Z‖) ^ m * ‖F Z‖ by positivity]
    -- Use Minkowski in `Lp ℝ 2 volume`!
    have hmem0 : MemLp (fun Z : V d => (1 + ‖Z‖) ^ m * ‖F Z‖) 2 volume := by
      refine memLp_two_iff_integrable_sq (by fun_prop : Continuous fun Z : V d => (1 + ‖Z‖) ^ m * ‖F Z‖).aestronglyMeasurable |>.mpr (ih F).1
    have hmem_i : ∀ i : Fin d, MemLp (fun Z : V d => (1 + ‖Z‖) ^ m * ‖coordMul i F Z‖) 2 volume := fun i =>
      memLp_two_iff_integrable_sq (by fun_prop : Continuous fun Z : V d => (1 + ‖Z‖) ^ m * ‖coordMul i F Z‖).aestronglyMeasurable |>.mpr (ih (coordMul i F)).1
    let g_dom : V d → ℝ := fun Z => (1 + ‖Z‖) ^ m * ‖F Z‖ + ∑ i : Fin d, (1 + ‖Z‖) ^ m * ‖coordMul i F Z‖
    have hmem_sum : ∀ s : Finset (Fin d),
        MemLp (fun Z : V d => ∑ i ∈ s, (1 + ‖Z‖) ^ m * ‖coordMul i F Z‖) 2 volume := by
      intro s; classical
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ihs =>
        have : (fun Z : V d => ∑ i ∈ insert a s, (1 + ‖Z‖) ^ m * ‖coordMul i F Z‖) =
            (fun Z : V d => (1 + ‖Z‖) ^ m * ‖coordMul a F Z‖) +
            fun Z : V d => ∑ i ∈ s, (1 + ‖Z‖) ^ m * ‖coordMul i F Z‖ := by
          ext Z; simp [Finset.sum_insert ha]
        rw [this]; exact (hmem_i a).add ihs
    have hmem_dom : MemLp g_dom 2 volume := hmem0.add (hmem_sum Finset.univ)
    have hmem_lhs : MemLp (fun Z : V d => (1 + ‖Z‖) ^ (m + 1) * ‖F Z‖) 2 volume := by
      refine hmem_dom.mono' (by fun_prop : Continuous fun Z : V d => (1 + ‖Z‖) ^ (m + 1) * ‖F Z‖).aestronglyMeasurable
        (Eventually.of_forall fun Z => by rw [Real.norm_of_nonneg (by positivity)]; exact hpt Z)
    have hint_lhs : Integrable (fun Z : V d => ((1 + ‖Z‖) ^ (m + 1) * ‖F Z‖) ^ 2) volume :=
      (memLp_two_iff_integrable_sq hmem_lhs.aestronglyMeasurable).mp hmem_lhs
    refine ⟨hint_lhs, ?_⟩
    have hnorm_lp : ∀ {f : V d → ℝ} (hf : MemLp f 2 volume),
        Real.sqrt (∫ Z : V d, f Z ^ 2) = ‖hf.toLp f‖ := fun {f} hf => by
      have hsq : ‖hf.toLp f‖ ^ 2 = ∫ Z : V d, f Z ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
        refine integral_congr_ae (hf.coeFn_toLp.mono fun Z hZ => ?_)
        dsimp only
        rw [hZ, RCLike.inner_apply, conj_trivial, sq]
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hle_dom : ‖hmem_lhs.toLp _‖ ≤ ‖hmem_dom.toLp _‖ := by
      rw [← hnorm_lp hmem_lhs, ← hnorm_lp hmem_dom]
      refine Real.sqrt_le_sqrt (integral_mono hint_lhs ((memLp_two_iff_integrable_sq hmem_dom.aestronglyMeasurable).mp hmem_dom) fun Z => ?_)
      exact pow_le_pow_left₀ (by positivity) (hpt Z) 2
    have hdom_split : hmem_dom.toLp g_dom = hmem0.toLp _ + ∑ i : Fin d, (hmem_i i).toLp _ := by
      apply Lp.ext
      have hsum_ae : (⇑(∑ i : Fin d, (hmem_i i).toLp _) : V d → ℝ) =ᵐ[volume]
          fun Z => ∑ i : Fin d, (1 + ‖Z‖) ^ m * ‖coordMul i F Z‖ := by
        induction (Finset.univ : Finset (Fin d)) using Finset.induction with
        | empty =>
          simp only [Finset.sum_empty]
          exact (Lp.coeFn_zero ℝ 2 (volume : Measure (V d))).mono fun _ h => h
        | insert a s ha ihs =>
          rw [Finset.sum_insert ha]
          filter_upwards [Lp.coeFn_add ((hmem_i a).toLp _) (∑ i ∈ s, (hmem_i i).toLp _),
            (hmem_i a).coeFn_toLp, ihs] with Z h1 h2 h3
          rw [h1, Pi.add_apply, h2, h3, Finset.sum_insert ha]
      filter_upwards [hmem_dom.coeFn_toLp, Lp.coeFn_add (hmem0.toLp _) (∑ i : Fin d, (hmem_i i).toLp _),
        hmem0.coeFn_toLp, hsum_ae] with Z h1 h2 h3 h4
      rw [h1, h2, Pi.add_apply, h3, h4]
    rw [hnorm_lp hmem_lhs]
    calc
      ‖hmem_lhs.toLp _‖ ≤ ‖hmem_dom.toLp _‖ := hle_dom
      _ = ‖hmem0.toLp _ + ∑ i : Fin d, (hmem_i i).toLp _‖ := by rw [hdom_split]
      _ ≤ ‖hmem0.toLp _‖ + ∑ i : Fin d, ‖(hmem_i i).toLp _‖ :=
            (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
      _ = Real.sqrt (∫ Z : V d, ((1 + ‖Z‖) ^ m * ‖F Z‖) ^ 2) +
            ∑ i : Fin d, Real.sqrt (∫ Z : V d, ((1 + ‖Z‖) ^ m * ‖coordMul i F Z‖) ^ 2) := by
            rw [← hnorm_lp hmem0]; congr 1; exact Finset.sum_congr rfl fun i _ => (hnorm_lp (hmem_i i)).symm
      _ ≤ (1 + (d : ℝ)) ^ m * schwartzL2 m F +
            ∑ i : Fin d, (1 + (d : ℝ)) ^ m * schwartzL2 m (coordMul i F) :=
            add_le_add (ih F).2 (Finset.sum_le_sum fun i _ => (ih (coordMul i F)).2)
      _ = (1 + (d : ℝ)) ^ m * (schwartzL2 m F + ∑ i : Fin d, schwartzL2 m (coordMul i F)) := by
            rw [← Finset.mul_sum, ← mul_add]
      _ ≤ (1 + (d : ℝ)) ^ m * ((1 + (d : ℝ)) * schwartzL2 (m + 1) F) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have h0 : schwartzL2 m F ≤ schwartzL2 (m + 1) F := schwartzL2_mono (Nat.le_succ m) F
            have hs : (∑ i : Fin d, schwartzL2 m (coordMul i F)) ≤ (d : ℝ) * schwartzL2 (m + 1) F := by
              calc (∑ i : Fin d, schwartzL2 m (coordMul i F))
                  ≤ ∑ _i : Fin d, schwartzL2 (m + 1) F :=
                    Finset.sum_le_sum fun i _ => schwartzL2_coordMul_le m i F
                _ = (d : ℝ) * schwartzL2 (m + 1) F := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            linarith
      _ = (1 + (d : ℝ)) ^ (m + 1) * schwartzL2 (m + 1) F := by rw [pow_succ']; ring

/-- Weighted `L²` norm in Fourier space bounded by `schwartzL2 m F`. -/
theorem fourier_weighted_L2_le_schwartzL2 (m : ℕ) (F : 𝓢(V d, ℂ)) :
    Integrable (fun ξ : V d => ((1 + ‖ξ‖) ^ m * ‖𝓕 F ξ‖) ^ 2) volume ∧
    Real.sqrt (∫ ξ : V d, ((1 + ‖ξ‖) ^ m * ‖𝓕 F ξ‖) ^ 2) ≤ (1 + (d : ℝ)) ^ m * schwartzL2 m F := by
  induction m generalizing F with
  | zero =>
    simp only [pow_zero, one_mul, schwartzL2, normL2S]
    refine ⟨((𝓕 F).memLp 2 (by norm_num)).norm.integrable_sq, ?_⟩
    rw [SchwartzMap.integral_norm_sq_fourier F]
  | succ m ih =>
    have hnorm_le_sum : ∀ ξ : V d, ‖ξ‖ ≤ ∑ i : Fin d, |inner ℝ ξ (axis i)| := fun ξ => by
      have h1 : ‖ξ‖ ^ 2 ≤ (∑ i : Fin d, |inner ℝ ξ (axis i)|) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hax : ∀ i : Fin d, ‖ξ i‖ ^ 2 = |inner ℝ ξ (axis i)| ^ 2 := fun i => by
          simp [axis, EuclideanSpace.inner_single_right]
        simp_rw [hax]
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
      nlinarith [norm_nonneg ξ, Finset.sum_nonneg (s := Finset.univ) fun (i : Fin d) _ => abs_nonneg (inner ℝ ξ (axis i))]
    have hfourier_D : ∀ (i : Fin d) (ξ : V d), |inner ℝ ξ (axis i)| * ‖𝓕 F ξ‖ ≤ ‖𝓕 (coordDeriv i F) ξ‖ := fun i ξ => by
      change |inner ℝ ξ (axis i)| * ‖𝓕 F ξ‖ ≤ ‖𝓕 (∂_{axis i} F) ξ‖
      have hin_tg : (fun x : V d => inner ℝ x (axis i)).HasTemperateGrowth :=
        ((innerSL ℝ).flip (axis i)).hasTemperateGrowth
      rw [SchwartzMap.fourier_lineDerivOp_eq, smul_apply,
        SchwartzMap.smulLeftCLM_apply_apply hin_tg, smul_eq_mul, Complex.real_smul, norm_mul, norm_mul,
        norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_real, Real.norm_eq_abs]
      have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      calc |inner ℝ ξ (axis i)| * ‖𝓕 F ξ‖
          = 1 * (|inner ℝ ξ (axis i)| * ‖𝓕 F ξ‖) := (one_mul _).symm
        _ ≤ (2 * Real.pi) * (|inner ℝ ξ (axis i)| * ‖𝓕 F ξ‖) :=
            mul_le_mul_of_nonneg_right h2pi (by positivity)
    have hpt : ∀ ξ : V d, (1 + ‖ξ‖) ^ (m + 1) * ‖𝓕 F ξ‖ ≤
        (1 + ‖ξ‖) ^ m * ‖𝓕 F ξ‖ + ∑ i : Fin d, (1 + ‖ξ‖) ^ m * ‖𝓕 (coordDeriv i F) ξ‖ := fun ξ => by
      have h1 : (∑ i : Fin d, |inner ℝ ξ (axis i)|) * ((1 + ‖ξ‖) ^ m * ‖𝓕 F ξ‖) ≤
          ∑ i : Fin d, (1 + ‖ξ‖) ^ m * ‖𝓕 (coordDeriv i F) ξ‖ := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ => ?_
        have := mul_le_mul_of_nonneg_left (hfourier_D i ξ) (pow_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖ξ‖) m)
        linarith
      rw [pow_succ']
      nlinarith [hnorm_le_sum ξ, show (0 : ℝ) ≤ (1 + ‖ξ‖) ^ m * ‖𝓕 F ξ‖ by positivity]
    have hmem0 : MemLp (fun ξ : V d => (1 + ‖ξ‖) ^ m * ‖𝓕 F ξ‖) 2 volume :=
      memLp_two_iff_integrable_sq (by fun_prop : Continuous fun ξ : V d => (1 + ‖ξ‖) ^ m * ‖𝓕 F ξ‖).aestronglyMeasurable |>.mpr (ih F).1
    have hmem_i : ∀ i : Fin d, MemLp (fun ξ : V d => (1 + ‖ξ‖) ^ m * ‖𝓕 (coordDeriv i F) ξ‖) 2 volume := fun i =>
      memLp_two_iff_integrable_sq (by fun_prop : Continuous fun ξ : V d => (1 + ‖ξ‖) ^ m * ‖𝓕 (coordDeriv i F) ξ‖).aestronglyMeasurable |>.mpr (ih (coordDeriv i F)).1
    let g_dom : V d → ℝ := fun ξ => (1 + ‖ξ‖) ^ m * ‖𝓕 F ξ‖ + ∑ i : Fin d, (1 + ‖ξ‖) ^ m * ‖𝓕 (coordDeriv i F) ξ‖
    have hmem_sum : ∀ s : Finset (Fin d),
        MemLp (fun ξ : V d => ∑ i ∈ s, (1 + ‖ξ‖) ^ m * ‖𝓕 (coordDeriv i F) ξ‖) 2 volume := by
      intro s; classical
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ihs =>
        have : (fun ξ : V d => ∑ i ∈ insert a s, (1 + ‖ξ‖) ^ m * ‖𝓕 (coordDeriv i F) ξ‖) =
            (fun ξ : V d => (1 + ‖ξ‖) ^ m * ‖𝓕 (coordDeriv a F) ξ‖) +
            fun ξ : V d => ∑ i ∈ s, (1 + ‖ξ‖) ^ m * ‖𝓕 (coordDeriv i F) ξ‖ := by
          ext ξ; simp [Finset.sum_insert ha]
        rw [this]; exact (hmem_i a).add ihs
    have hmem_dom : MemLp g_dom 2 volume := hmem0.add (hmem_sum Finset.univ)
    have hmem_lhs : MemLp (fun ξ : V d => (1 + ‖ξ‖) ^ (m + 1) * ‖𝓕 F ξ‖) 2 volume :=
      hmem_dom.mono' (by fun_prop : Continuous fun ξ : V d => (1 + ‖ξ‖) ^ (m + 1) * ‖𝓕 F ξ‖).aestronglyMeasurable
        (Eventually.of_forall fun ξ => by rw [Real.norm_of_nonneg (by positivity)]; exact hpt ξ)
    have hint_lhs : Integrable (fun ξ : V d => ((1 + ‖ξ‖) ^ (m + 1) * ‖𝓕 F ξ‖) ^ 2) volume :=
      (memLp_two_iff_integrable_sq hmem_lhs.aestronglyMeasurable).mp hmem_lhs
    refine ⟨hint_lhs, ?_⟩
    have hnorm_lp : ∀ {f : V d → ℝ} (hf : MemLp f 2 volume),
        Real.sqrt (∫ ξ : V d, f ξ ^ 2) = ‖hf.toLp f‖ := fun {f} hf => by
      have hsq : ‖hf.toLp f‖ ^ 2 = ∫ ξ : V d, f ξ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
        refine integral_congr_ae (hf.coeFn_toLp.mono fun ξ hξ => ?_)
        dsimp only
        rw [hξ, RCLike.inner_apply, conj_trivial, sq]
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hle_dom : ‖hmem_lhs.toLp _‖ ≤ ‖hmem_dom.toLp _‖ := by
      rw [← hnorm_lp hmem_lhs, ← hnorm_lp hmem_dom]
      refine Real.sqrt_le_sqrt (integral_mono hint_lhs ((memLp_two_iff_integrable_sq hmem_dom.aestronglyMeasurable).mp hmem_dom) fun ξ => ?_)
      exact pow_le_pow_left₀ (by positivity) (hpt ξ) 2
    have hdom_split : hmem_dom.toLp g_dom = hmem0.toLp _ + ∑ i : Fin d, (hmem_i i).toLp _ := by
      apply Lp.ext
      have hsum_ae : (⇑(∑ i : Fin d, (hmem_i i).toLp _) : V d → ℝ) =ᵐ[volume]
          fun ξ => ∑ i : Fin d, (1 + ‖ξ‖) ^ m * ‖𝓕 (coordDeriv i F) ξ‖ := by
        induction (Finset.univ : Finset (Fin d)) using Finset.induction with
        | empty =>
          simp only [Finset.sum_empty]
          exact (Lp.coeFn_zero ℝ 2 (volume : Measure (V d))).mono fun _ h => h
        | insert a s ha ihs =>
          rw [Finset.sum_insert ha]
          filter_upwards [Lp.coeFn_add ((hmem_i a).toLp _) (∑ i ∈ s, (hmem_i i).toLp _),
            (hmem_i a).coeFn_toLp, ihs] with ξ h1 h2 h3
          rw [h1, Pi.add_apply, h2, h3, Finset.sum_insert ha]
      filter_upwards [hmem_dom.coeFn_toLp, Lp.coeFn_add (hmem0.toLp _) (∑ i : Fin d, (hmem_i i).toLp _),
        hmem0.coeFn_toLp, hsum_ae] with ξ h1 h2 h3 h4
      rw [h1, h2, Pi.add_apply, h3, h4]
    rw [hnorm_lp hmem_lhs]
    calc
      ‖hmem_lhs.toLp _‖ ≤ ‖hmem_dom.toLp _‖ := hle_dom
      _ = ‖hmem0.toLp _ + ∑ i : Fin d, (hmem_i i).toLp _‖ := by rw [hdom_split]
      _ ≤ ‖hmem0.toLp _‖ + ∑ i : Fin d, ‖(hmem_i i).toLp _‖ :=
            (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
      _ = Real.sqrt (∫ ξ : V d, ((1 + ‖ξ‖) ^ m * ‖𝓕 F ξ‖) ^ 2) +
            ∑ i : Fin d, Real.sqrt (∫ ξ : V d, ((1 + ‖ξ‖) ^ m * ‖𝓕 (coordDeriv i F) ξ‖) ^ 2) := by
            rw [← hnorm_lp hmem0]; congr 1; exact Finset.sum_congr rfl fun i _ => (hnorm_lp (hmem_i i)).symm
      _ ≤ (1 + (d : ℝ)) ^ m * schwartzL2 m F +
            ∑ i : Fin d, (1 + (d : ℝ)) ^ m * schwartzL2 m (coordDeriv i F) :=
            add_le_add (ih F).2 (Finset.sum_le_sum fun i _ => (ih (coordDeriv i F)).2)
      _ = (1 + (d : ℝ)) ^ m * (schwartzL2 m F + ∑ i : Fin d, schwartzL2 m (coordDeriv i F)) := by
            rw [← Finset.mul_sum, ← mul_add]
      _ ≤ (1 + (d : ℝ)) ^ m * ((1 + (d : ℝ)) * schwartzL2 (m + 1) F) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have h0 : schwartzL2 m F ≤ schwartzL2 (m + 1) F := schwartzL2_mono (Nat.le_succ m) F
            have hs : (∑ i : Fin d, schwartzL2 m (coordDeriv i F)) ≤ (d : ℝ) * schwartzL2 (m + 1) F := by
              calc (∑ i : Fin d, schwartzL2 m (coordDeriv i F))
                  ≤ ∑ _i : Fin d, schwartzL2 (m + 1) F :=
                    Finset.sum_le_sum fun i _ => schwartzL2_coordDeriv_le m i F
                _ = (d : ℝ) * schwartzL2 (m + 1) F := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            linarith
      _ = (1 + (d : ℝ)) ^ (m + 1) * schwartzL2 (m + 1) F := by rw [pow_succ']; ring

/-- **Section 11.3 Phase-Space Overlap Decay (line 1668)**:
For any two semiclassical Gaussian-scale packets centered at `(x₁, p₁)` and `(x₂, p₂)` with
Schwartz profiles `F₁, F₂ : 𝓢(V d, ℂ)` and scale `δ = √h > 0`, their whole-space `L²` inner
product decays faster than any power `m` of `(1 + (‖x₁ - x₂‖ + ‖p₁ - p₂‖) / √h)`! -/
theorem packet_overlap_decay (m : ℕ) {h : ℝ} (hh : 0 < h)
    (x₁ p₁ x₂ p₂ : V d) (F₁ F₂ : 𝓢(V d, ℂ)) :
    let δ : ℝ := Real.sqrt h
    ‖∫ x : V d,
        conj (((δ ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * ((inner ℝ p₁ (x - x₁) / h : ℝ) : ℂ)) *
          F₁ (δ⁻¹ • (x - x₁))) *
        (((δ ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * ((inner ℝ p₂ (x - x₂) / h : ℝ) : ℂ)) *
          F₂ (δ⁻¹ • (x - x₂)))‖ ≤
      ((4 * Real.pi * (1 + (d : ℝ)) ^ 2) ^ m /
        (1 + (‖x₁ - x₂‖ + ‖p₁ - p₂‖) / δ) ^ m) * schwartzL2 m F₁ * schwartzL2 m F₂ := by
  intro δ
  have hδ : 0 < δ := Real.sqrt_pos.mpr hh
  have hδ2 : δ ^ 2 = h := Real.sq_sqrt hh.le
  let s : V d := δ⁻¹ • (x₁ - x₂)
  let q : V d := δ⁻¹ • (p₂ - p₁)
  -- Change variables x = x₁ + δ Z
  have hcov : ‖∫ x : V d,
        conj (((δ ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * ((inner ℝ p₁ (x - x₁) / h : ℝ) : ℂ)) *
          F₁ (δ⁻¹ • (x - x₁))) *
        (((δ ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * ((inner ℝ p₂ (x - x₂) / h : ℝ) : ℂ)) *
          F₂ (δ⁻¹ • (x - x₂)))‖ =
      ‖∫ Z : V d, Complex.exp (Complex.I * ((inner ℝ q Z : ℝ) : ℂ)) * conj (F₁ Z) * F₂ (Z + s)‖ := by
    have hshift := MeasureTheory.integral_add_left_eq_self (μ := volume)
      (fun u : V d =>
        conj (((δ ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * ((inner ℝ p₁ (u - x₁) / h : ℝ) : ℂ)) *
          F₁ (δ⁻¹ • (u - x₁))) *
        (((δ ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * ((inner ℝ p₂ (u - x₂) / h : ℝ) : ℂ)) *
          F₂ (δ⁻¹ • (u - x₂)))) x₁
    rw [← hshift]
    have hscale := Measure.integral_comp_smul (μ := (volume : Measure (V d)))
      (fun u : V d =>
        conj (((δ ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * ((inner ℝ p₁ (x₁ + u - x₁) / h : ℝ) : ℂ)) *
          F₁ (δ⁻¹ • (x₁ + u - x₁))) *
        (((δ ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * ((inner ℝ p₂ (x₁ + u - x₂) / h : ℝ) : ℂ)) *
          F₂ (δ⁻¹ • (x₁ + u - x₂)))) δ
    rw [finrank_euclideanSpace_fin, abs_inv, abs_of_pos (pow_pos hδ d)] at hscale
    have hinv_scale : (∫ u : V d,
        conj (((δ ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * ((inner ℝ p₁ (x₁ + u - x₁) / h : ℝ) : ℂ)) *
          F₁ (δ⁻¹ • (x₁ + u - x₁))) *
        (((δ ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * ((inner ℝ p₂ (x₁ + u - x₂) / h : ℝ) : ℂ)) *
          F₂ (δ⁻¹ • (x₁ + u - x₂)))) =
        Complex.exp (Complex.I * ((inner ℝ p₂ (x₁ - x₂) / h : ℝ) : ℂ)) *
          ∫ Z : V d, Complex.exp (Complex.I * ((inner ℝ q Z : ℝ) : ℂ)) * conj (F₁ Z) * F₂ (Z + s) := by
      have h2 : (∫ u : V d,
          conj (((δ ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * ((inner ℝ p₁ (x₁ + u - x₁) / h : ℝ) : ℂ)) *
            F₁ (δ⁻¹ • (x₁ + u - x₁))) *
          (((δ ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * ((inner ℝ p₂ (x₁ + u - x₂) / h : ℝ) : ℂ)) *
            F₂ (δ⁻¹ • (x₁ + u - x₂)))) =
          ((δ ^ d : ℝ) : ℂ) * ∫ Z : V d,
            conj (((δ ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * ((inner ℝ p₁ (x₁ + δ • Z - x₁) / h : ℝ) : ℂ)) *
              F₁ (δ⁻¹ • (x₁ + δ • Z - x₁))) *
            (((δ ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * ((inner ℝ p₂ (x₁ + δ • Z - x₂) / h : ℝ) : ℂ)) *
              F₂ (δ⁻¹ • (x₁ + δ • Z - x₂))) := by
        have := congrArg (fun v : ℂ => (δ ^ d : ℝ) • v) hscale
        rw [smul_smul, mul_inv_cancel₀ (pow_pos hδ d).ne', one_smul, Complex.real_smul] at this
        exact this.symm
      rw [h2, ← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun Z => ?_)
      dsimp only
      have hZ1 : δ⁻¹ • (x₁ + δ • Z - x₁) = Z := by
        rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hδ.ne', one_smul]
      have hZ2 : δ⁻¹ • (x₁ + δ • Z - x₂) = Z + s := by
        rw [show x₁ + δ • Z - x₂ = δ • Z + (x₁ - x₂) by abel, smul_add, smul_smul,
          inv_mul_cancel₀ hδ.ne', one_smul]
      rw [hZ1, hZ2, add_sub_cancel_left]
      simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
      have hpow_d : ((δ ^ d : ℝ) : ℂ) * ((δ ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * ((δ ^ (-(d : ℝ) / 2) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.rpow_natCast δ d,
          ← Real.rpow_add hδ, ← Real.rpow_add hδ,
          show (d : ℝ) + -(d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one]
      have hexp : Complex.exp (-Complex.I * ((inner ℝ p₁ (δ • Z) / h : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((inner ℝ p₂ (x₁ + δ • Z - x₂) / h : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((inner ℝ p₂ (x₁ - x₂) / h : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((inner ℝ q Z : ℝ) : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        have hlin : inner ℝ p₂ (x₁ + δ • Z - x₂) = inner ℝ p₂ (x₁ - x₂) + δ * inner ℝ p₂ Z := by
          rw [show x₁ + δ • Z - x₂ = (x₁ - x₂) + δ • Z by abel, inner_add_right, inner_smul_right]
        have hq_in : inner ℝ q Z = δ⁻¹ * (inner ℝ p₂ Z - inner ℝ p₁ Z) := by
          dsimp only [q]; rw [inner_smul_left, inner_sub_left]; simp
        rw [hlin, inner_smul_right, hq_in]
        have hδC : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
        have hδ2C : (δ : ℂ) ^ 2 = (h : ℂ) := by exact_mod_cast hδ2
        push_cast
        rw [← hδ2C]
        field_simp [hδC]
        ring
      calc
        ((δ ^ d : ℝ) : ℂ) *
            ((((δ ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (-Complex.I * ((inner ℝ p₁ (δ • Z) / h : ℝ) : ℂ)) * conj (F₁ Z)) *
             (((δ ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * ((inner ℝ p₂ (x₁ + δ • Z - x₂) / h : ℝ) : ℂ)) * F₂ (Z + s)))
            = (((δ ^ d : ℝ) : ℂ) * ((δ ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * ((δ ^ (-(d : ℝ) / 2) : ℝ) : ℂ)) *
                (Complex.exp (-Complex.I * ((inner ℝ p₁ (δ • Z) / h : ℝ) : ℂ)) *
                 Complex.exp (Complex.I * ((inner ℝ p₂ (x₁ + δ • Z - x₂) / h : ℝ) : ℂ))) *
                (conj (F₁ Z) * F₂ (Z + s)) := by ring
        _ = Complex.exp (Complex.I * ((inner ℝ p₂ (x₁ - x₂) / h : ℝ) : ℂ)) *
              (Complex.exp (Complex.I * ((inner ℝ q Z : ℝ) : ℂ)) * conj (F₁ Z) * F₂ (Z + s)) := by
              rw [hpow_d, hexp]; ring
    rw [hinv_scale, norm_mul,
      show Complex.I * ((inner ℝ p₂ (x₁ - x₂) / h : ℝ) : ℂ) =
        ((inner ℝ p₂ (x₁ - x₂) / h : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [hcov]
  let Ival : ℝ := ‖∫ Z : V d, Complex.exp (Complex.I * ((inner ℝ q Z : ℝ) : ℂ)) * conj (F₁ Z) * F₂ (Z + s)‖
  -- Cauchy-Schwarz helper for nonnegative L² functions
  have hcs_L2 : ∀ {f g : V d → ℝ}, (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) →
      Integrable (fun x => f x ^ 2) volume → Integrable (fun x => g x ^ 2) volume →
      Integrable (fun x => f x * g x) volume →
      (∫ x, f x * g x) ≤ Real.sqrt (∫ x, f x ^ 2) * Real.sqrt (∫ x, g x ^ 2) := by
    intro f g hf0 hg0 hf2 hg2 hfg
    set A := Real.sqrt (∫ x, f x ^ 2)
    set B := Real.sqrt (∫ x, g x ^ 2)
    by_cases hA : A = 0
    · have h0 : (∫ x, f x ^ 2) = 0 := by
        have hsq := Real.sq_sqrt (integral_nonneg (μ := (volume : Measure (V d))) fun x => sq_nonneg (f x))
        have hA0 : Real.sqrt (∫ x, f x ^ 2) = 0 := hA
        rw [hA0] at hsq; linarith
      have hae : ∀ᵐ x : V d, f x ^ 2 = 0 :=
        (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (f x)) hf2).mp h0
      have hint0 : (∫ x, f x * g x) = 0 := integral_eq_zero_of_ae (hae.mono fun x hx => by
        dsimp only at hx ⊢
        rw [sq_eq_zero_iff.mp hx, zero_mul]; rfl)
      rw [hint0]; positivity
    · by_cases hB : B = 0
      · have h0 : (∫ x, g x ^ 2) = 0 := by
          have hsq := Real.sq_sqrt (integral_nonneg (μ := (volume : Measure (V d))) fun x => sq_nonneg (g x))
          have hB0 : Real.sqrt (∫ x, g x ^ 2) = 0 := hB
          rw [hB0] at hsq; linarith
        have hae : ∀ᵐ x : V d, g x ^ 2 = 0 :=
          (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (g x)) hg2).mp h0
        have hint0 : (∫ x, f x * g x) = 0 := integral_eq_zero_of_ae (hae.mono fun x hx => by
          dsimp only at hx ⊢
          rw [sq_eq_zero_iff.mp hx, mul_zero]; rfl)
        rw [hint0]; positivity
      · have hApos : 0 < A := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hA)
        have hBpos : 0 < B := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hB)
        have hpt : ∀ x : V d, f x * g x ≤ (B / (2 * A)) * f x ^ 2 + (A / (2 * B)) * g x ^ 2 := fun x => by
          have hsq : 0 ≤ (Real.sqrt (B / A) * f x - Real.sqrt (A / B) * g x) ^ 2 := sq_nonneg _
          have h1 : (Real.sqrt (B / A) * f x) ^ 2 = (B / A) * f x ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
          have h2 : (Real.sqrt (A / B) * g x) ^ 2 = (A / B) * g x ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
          have h3 : Real.sqrt (B / A) * Real.sqrt (A / B) = 1 := by
            rw [← Real.sqrt_mul (by positivity), show (B / A) * (A / B) = 1 by field_simp [hApos.ne', hBpos.ne'],
              Real.sqrt_one]
          have h4 : 2 * (f x * g x) ≤ (B / A) * f x ^ 2 + (A / B) * g x ^ 2 := by nlinarith
          linarith [show (B / (2 * A)) * f x ^ 2 = ((B / A) * f x ^ 2) / 2 by ring,
            show (A / (2 * B)) * g x ^ 2 = ((A / B) * g x ^ 2) / 2 by ring]
        have hbound := integral_mono hfg ((hf2.const_mul (B / (2 * A))).add (hg2.const_mul (A / (2 * B)))) hpt
        have hadd : (∫ x : V d, (B / (2 * A)) * f x ^ 2 + (A / (2 * B)) * g x ^ 2) =
            (B / (2 * A)) * (∫ x, f x ^ 2) + (A / (2 * B)) * (∫ x, g x ^ 2) := by
          rw [integral_add (hf2.const_mul _) (hg2.const_mul _), integral_const_mul, integral_const_mul]
        change (∫ x : V d, f x * g x) ≤ (∫ x : V d, (B / (2 * A)) * f x ^ 2 + (A / (2 * B)) * g x ^ 2) at hbound
        rw [hadd] at hbound
        have hA2 : (∫ x, f x ^ 2) = A ^ 2 := (Real.sq_sqrt (integral_nonneg fun x => sq_nonneg (f x))).symm
        have hB2 : (∫ x, g x ^ 2) = B ^ 2 := (Real.sq_sqrt (integral_nonneg fun x => sq_nonneg (g x))).symm
        rw [hA2, hB2] at hbound
        have hval : (B / (2 * A)) * A ^ 2 + (A / (2 * B)) * B ^ 2 = A * B := by
          field_simp [hApos.ne', hBpos.ne']; ring
        linarith
  -- Bound 1 (Spatial separation): (1 + ‖s‖)^m * Ival ≤ (1 + d)^(2m) * schwartzL2 m F₁ * schwartzL2 m F₂
  have hspatial : (1 + ‖s‖) ^ m * Ival ≤ ((1 + (d : ℝ)) ^ 2) ^ m * schwartzL2 m F₁ * schwartzL2 m F₂ := by
    have htri : ∀ Z : V d, (1 + ‖s‖) ^ m ≤ (1 + ‖Z‖) ^ m * (1 + ‖Z + s‖) ^ m := fun Z => by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ m
      have hns : ‖s‖ ≤ ‖Z + s‖ + ‖Z‖ := by
        have := norm_sub_le (Z + s) Z; simpa using this
      nlinarith [norm_nonneg Z, norm_nonneg (Z + s)]
    obtain ⟨h1_int, h1_le⟩ := weighted_L2_le_schwartzL2 m F₁
    obtain ⟨h2_int, h2_le⟩ := weighted_L2_le_schwartzL2 m F₂
    have h2_shift_int : Integrable (fun Z : V d => ((1 + ‖Z + s‖) ^ m * ‖F₂ (Z + s)‖) ^ 2) volume :=
      h2_int.comp_add_right s
    have h2_shift_eq : (∫ Z : V d, ((1 + ‖Z + s‖) ^ m * ‖F₂ (Z + s)‖) ^ 2) =
        ∫ Z : V d, ((1 + ‖Z‖) ^ m * ‖F₂ Z‖) ^ 2 :=
      integral_add_right_eq_self (μ := volume) (fun Z : V d => ((1 + ‖Z‖) ^ m * ‖F₂ Z‖) ^ 2) s
    have hprod_int : Integrable (fun Z : V d => ((1 + ‖Z‖) ^ m * ‖F₁ Z‖) * ((1 + ‖Z + s‖) ^ m * ‖F₂ (Z + s)‖)) volume := by
      refine ((h1_int.add h2_shift_int).const_mul (1 / 2)).mono'
        (by fun_prop : Continuous fun Z : V d => _).aestronglyMeasurable (Eventually.of_forall fun Z => ?_)
      dsimp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (by positivity)]
      nlinarith [sq_nonneg ((1 + ‖Z‖) ^ m * ‖F₁ Z‖ - (1 + ‖Z + s‖) ^ m * ‖F₂ (Z + s)‖)]
    have hint_orig : Integrable (fun Z : V d => ‖Complex.exp (Complex.I * ((inner ℝ q Z : ℝ) : ℂ)) *
        conj (F₁ Z) * F₂ (Z + s)‖) volume := by
      refine hprod_int.mono' (by fun_prop : Continuous fun Z : V d => _).aestronglyMeasurable
        (Eventually.of_forall fun Z => ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_mul,
        show Complex.I * ((inner ℝ q Z : ℝ) : ℂ) = ((inner ℝ q Z : ℝ) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_conj]
      have h1 : (1 : ℝ) ≤ (1 + ‖Z‖) ^ m := one_le_pow₀ (by linarith [norm_nonneg Z])
      have h2 : (1 : ℝ) ≤ (1 + ‖Z + s‖) ^ m := one_le_pow₀ (by linarith [norm_nonneg (Z + s)])
      calc ‖F₁ Z‖ * ‖F₂ (Z + s)‖
          = (1 * ‖F₁ Z‖) * (1 * ‖F₂ (Z + s)‖) := by ring
        _ ≤ ((1 + ‖Z‖) ^ m * ‖F₁ Z‖) * ((1 + ‖Z + s‖) ^ m * ‖F₂ (Z + s)‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
              (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) (by positivity) (by positivity)
    calc
      (1 + ‖s‖) ^ m * Ival
          ≤ (1 + ‖s‖) ^ m * ∫ Z : V d, ‖Complex.exp (Complex.I * ((inner ℝ q Z : ℝ) : ℂ)) *
              conj (F₁ Z) * F₂ (Z + s)‖ :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
      _ = ∫ Z : V d, (1 + ‖s‖) ^ m * ‖Complex.exp (Complex.I * ((inner ℝ q Z : ℝ) : ℂ)) *
            conj (F₁ Z) * F₂ (Z + s)‖ := (integral_const_mul _ _).symm
      _ ≤ ∫ Z : V d, ((1 + ‖Z‖) ^ m * ‖F₁ Z‖) * ((1 + ‖Z + s‖) ^ m * ‖F₂ (Z + s)‖) := by
            refine integral_mono (hint_orig.const_mul _) hprod_int fun Z => ?_
            rw [norm_mul, norm_mul, show Complex.I * ((inner ℝ q Z : ℝ) : ℂ) =
                ((inner ℝ q Z : ℝ) : ℂ) * Complex.I by ring,
              Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_conj]
            have h := mul_le_mul_of_nonneg_right (htri Z) (mul_nonneg (norm_nonneg (F₁ Z)) (norm_nonneg (F₂ (Z + s))))
            linarith
      _ ≤ Real.sqrt (∫ Z : V d, ((1 + ‖Z‖) ^ m * ‖F₁ Z‖) ^ 2) *
            Real.sqrt (∫ Z : V d, ((1 + ‖Z + s‖) ^ m * ‖F₂ (Z + s)‖) ^ 2) :=
            hcs_L2 (fun _ => by positivity) (fun _ => by positivity) h1_int h2_shift_int hprod_int
      _ = Real.sqrt (∫ Z : V d, ((1 + ‖Z‖) ^ m * ‖F₁ Z‖) ^ 2) *
            Real.sqrt (∫ Z : V d, ((1 + ‖Z‖) ^ m * ‖F₂ Z‖) ^ 2) := by rw [h2_shift_eq]
      _ ≤ ((1 + (d : ℝ)) ^ m * schwartzL2 m F₁) * ((1 + (d : ℝ)) ^ m * schwartzL2 m F₂) :=
            mul_le_mul h1_le h2_le (Real.sqrt_nonneg _)
              (mul_nonneg (pow_nonneg (by positivity) m) (schwartzL2_nonneg m F₁))
      _ = ((1 + (d : ℝ)) ^ 2) ^ m * schwartzL2 m F₁ * schwartzL2 m F₂ := by
            rw [pow_right_comm]; ring
  -- Bound 2 (Momentum separation via Plancherel):
  -- (1 + ‖q‖ / (2π))^m * Ival ≤ (1 + d)^(2m) * schwartzL2 m F₁ * schwartzL2 m F₂
  have hmomentum : (1 + ‖(2 * Real.pi)⁻¹ • q‖) ^ m * Ival ≤
      ((1 + (d : ℝ)) ^ 2) ^ m * schwartzL2 m F₁ * schwartzL2 m F₂ := by
    let q' : V d := (2 * Real.pi)⁻¹ • q
    -- Expand F₂ (Z + s) via Fourier inversion and Fubini to rewrite integral in Fourier space!
    have hpl_eq : (∫ Z : V d, Complex.exp (Complex.I * ((inner ℝ q Z : ℝ) : ℂ)) * conj (F₁ Z) * F₂ (Z + s)) =
        ∫ ξ : V d, Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ s : ℝ) : ℂ)) *
          conj (𝓕 F₁ (ξ + q')) * 𝓕 F₂ ξ := by
      have hF2 : ∀ Z : V d, F₂ (Z + s) =
          ∫ ξ : V d, Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ (Z + s) : ℝ) : ℂ)) * 𝓕 F₂ ξ := fun Z => by
        have hinv : F₂ (Z + s) = 𝓕⁻ (𝓕 F₂) (Z + s) := by rw [FourierTransform.fourierInv_fourier_eq]
        rw [hinv, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        dsimp only
        rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
        congr 2; push_cast; rw [real_inner_comm]; ring
      have hprod_int : Integrable (fun p : V d × V d =>
          Complex.exp (Complex.I * ((inner ℝ q p.1 : ℝ) : ℂ)) * conj (F₁ p.1) *
            (Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ p.2 (p.1 + s) : ℝ) : ℂ)) * 𝓕 F₂ p.2))
          (volume.prod volume) := by
        refine (F₁.integrable.norm.mul_prod (𝓕 F₂).integrable.norm).mono'
          (by fun_prop : Continuous fun p : V d × V d => _).aestronglyMeasurable
          (Eventually.of_forall fun p => ?_)
        rw [norm_mul, norm_mul, norm_mul,
          show Complex.I * ((inner ℝ q p.1 : ℝ) : ℂ) = ((inner ℝ q p.1 : ℝ) : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_conj,
          show Complex.I * ((2 * Real.pi * inner ℝ p.2 (p.1 + s) : ℝ) : ℂ) =
            ((2 * Real.pi * inner ℝ p.2 (p.1 + s) : ℝ) : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, one_mul]
      have h1 : (∫ Z : V d, Complex.exp (Complex.I * ((inner ℝ q Z : ℝ) : ℂ)) * conj (F₁ Z) * F₂ (Z + s)) =
          ∫ Z : V d, ∫ ξ : V d, Complex.exp (Complex.I * ((inner ℝ q Z : ℝ) : ℂ)) * conj (F₁ Z) *
            (Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ (Z + s) : ℝ) : ℂ)) * 𝓕 F₂ ξ) := by
        refine integral_congr_ae (Eventually.of_forall fun Z => ?_)
        dsimp only
        rw [hF2 Z, ← integral_const_mul]
      rw [h1, MeasureTheory.integral_integral_swap hprod_int]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only
      have hsplit : (fun Z : V d => Complex.exp (Complex.I * ((inner ℝ q Z : ℝ) : ℂ)) * conj (F₁ Z) *
            (Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ (Z + s) : ℝ) : ℂ)) * 𝓕 F₂ ξ)) =
          fun Z => (Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ s : ℝ) : ℂ)) * 𝓕 F₂ ξ) *
            (Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ (ξ + q') Z : ℝ) : ℂ)) * conj (F₁ Z)) := by
        ext Z
        have hexp : Complex.exp (Complex.I * ((inner ℝ q Z : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ (Z + s) : ℝ) : ℂ)) =
            Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ s : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ (ξ + q') Z : ℝ) : ℂ)) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 1
          have h1 : inner ℝ ξ (Z + s) = inner ℝ ξ Z + inner ℝ ξ s := inner_add_right _ _ _
          have h2 : inner ℝ (ξ + q') Z = inner ℝ ξ Z + (2 * Real.pi)⁻¹ * inner ℝ q Z := by
            dsimp only [q']; rw [inner_add_left, inner_smul_left]; simp
          rw [h1, h2]
          have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
            have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
            simp [this]
          push_cast; field_simp [h2pi_ne]; ring
        calc
          Complex.exp (Complex.I * ((inner ℝ q Z : ℝ) : ℂ)) * conj (F₁ Z) *
              (Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ (Z + s) : ℝ) : ℂ)) * 𝓕 F₂ ξ)
              = (Complex.exp (Complex.I * ((inner ℝ q Z : ℝ) : ℂ)) *
                 Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ (Z + s) : ℝ) : ℂ))) *
                (conj (F₁ Z) * 𝓕 F₂ ξ) := by ring
          _ = (Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ s : ℝ) : ℂ)) * 𝓕 F₂ ξ) *
                (Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ (ξ + q') Z : ℝ) : ℂ)) * conj (F₁ Z)) := by
                rw [hexp]; ring
      rw [hsplit, integral_const_mul]
      have hconj_F : (∫ Z : V d, Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ (ξ + q') Z : ℝ) : ℂ)) *
            conj (F₁ Z)) = conj (𝓕 F₁ (ξ + q')) := by
        rw [SchwartzMap.fourier_coe, Real.fourier_eq, ← integral_conj]
        refine integral_congr_ae (Eventually.of_forall fun Z => ?_)
        dsimp only
        rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, map_mul, ← Complex.exp_conj]
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
        congr 2; push_cast; rw [real_inner_comm]; ring
      rw [hconj_F]; ring
    have hIval_eq : Ival = ‖∫ ξ : V d, Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ s : ℝ) : ℂ)) *
        conj (𝓕 F₁ (ξ + q')) * 𝓕 F₂ ξ‖ := by
      dsimp only [Ival]; rw [hpl_eq]
    have htri : ∀ ξ : V d, (1 + ‖q'‖) ^ m ≤ (1 + ‖ξ + q'‖) ^ m * (1 + ‖ξ‖) ^ m := fun ξ => by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ m
      have hnq : ‖q'‖ ≤ ‖ξ + q'‖ + ‖ξ‖ := by
        have := norm_sub_le (ξ + q') ξ; simpa using this
      nlinarith [norm_nonneg ξ, norm_nonneg (ξ + q')]
    obtain ⟨h1_int, h1_le⟩ := fourier_weighted_L2_le_schwartzL2 m F₁
    obtain ⟨h2_int, h2_le⟩ := fourier_weighted_L2_le_schwartzL2 m F₂
    have h1_shift_int : Integrable (fun ξ : V d => ((1 + ‖ξ + q'‖) ^ m * ‖𝓕 F₁ (ξ + q')‖) ^ 2) volume :=
      h1_int.comp_add_right q'
    have h1_shift_eq : (∫ ξ : V d, ((1 + ‖ξ + q'‖) ^ m * ‖𝓕 F₁ (ξ + q')‖) ^ 2) =
        ∫ ξ : V d, ((1 + ‖ξ‖) ^ m * ‖𝓕 F₁ ξ‖) ^ 2 :=
      integral_add_right_eq_self (μ := volume) (fun ξ : V d => ((1 + ‖ξ‖) ^ m * ‖𝓕 F₁ ξ‖) ^ 2) q'
    have hprod_int : Integrable (fun ξ : V d => ((1 + ‖ξ + q'‖) ^ m * ‖𝓕 F₁ (ξ + q')‖) *
        ((1 + ‖ξ‖) ^ m * ‖𝓕 F₂ ξ‖)) volume := by
      refine ((h1_shift_int.add h2_int).const_mul (1 / 2)).mono'
        (by fun_prop : Continuous fun ξ : V d => _).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
      dsimp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (by positivity)]
      nlinarith [sq_nonneg ((1 + ‖ξ + q'‖) ^ m * ‖𝓕 F₁ (ξ + q')‖ - (1 + ‖ξ‖) ^ m * ‖𝓕 F₂ ξ‖)]
    have hint_orig : Integrable (fun ξ : V d => ‖Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ s : ℝ) : ℂ)) *
        conj (𝓕 F₁ (ξ + q')) * 𝓕 F₂ ξ‖) volume := by
      refine hprod_int.mono' (by fun_prop : Continuous fun ξ : V d => _).aestronglyMeasurable
        (Eventually.of_forall fun ξ => ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_mul,
        show Complex.I * ((2 * Real.pi * inner ℝ ξ s : ℝ) : ℂ) =
          ((2 * Real.pi * inner ℝ ξ s : ℝ) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_conj]
      have h1 : (1 : ℝ) ≤ (1 + ‖ξ + q'‖) ^ m := one_le_pow₀ (by linarith [norm_nonneg (ξ + q')])
      have h2 : (1 : ℝ) ≤ (1 + ‖ξ‖) ^ m := one_le_pow₀ (by linarith [norm_nonneg ξ])
      calc ‖𝓕 F₁ (ξ + q')‖ * ‖𝓕 F₂ ξ‖
          = (1 * ‖𝓕 F₁ (ξ + q')‖) * (1 * ‖𝓕 F₂ ξ‖) := by ring
        _ ≤ ((1 + ‖ξ + q'‖) ^ m * ‖𝓕 F₁ (ξ + q')‖) * ((1 + ‖ξ‖) ^ m * ‖𝓕 F₂ ξ‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
              (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) (by positivity) (by positivity)
    rw [hIval_eq]
    calc
      (1 + ‖q'‖) ^ m * ‖∫ ξ : V d, Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ s : ℝ) : ℂ)) *
            conj (𝓕 F₁ (ξ + q')) * 𝓕 F₂ ξ‖
          ≤ (1 + ‖q'‖) ^ m * ∫ ξ : V d, ‖Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ s : ℝ) : ℂ)) *
              conj (𝓕 F₁ (ξ + q')) * 𝓕 F₂ ξ‖ :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
      _ = ∫ ξ : V d, (1 + ‖q'‖) ^ m * ‖Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ s : ℝ) : ℂ)) *
            conj (𝓕 F₁ (ξ + q')) * 𝓕 F₂ ξ‖ := (integral_const_mul _ _).symm
      _ ≤ ∫ ξ : V d, ((1 + ‖ξ + q'‖) ^ m * ‖𝓕 F₁ (ξ + q')‖) * ((1 + ‖ξ‖) ^ m * ‖𝓕 F₂ ξ‖) := by
            refine integral_mono (hint_orig.const_mul _) hprod_int fun ξ => ?_
            rw [norm_mul, norm_mul, show Complex.I * ((2 * Real.pi * inner ℝ ξ s : ℝ) : ℂ) =
                ((2 * Real.pi * inner ℝ ξ s : ℝ) : ℂ) * Complex.I by ring,
              Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_conj]
            have h := mul_le_mul_of_nonneg_right (htri ξ) (mul_nonneg (norm_nonneg (𝓕 F₁ (ξ + q'))) (norm_nonneg (𝓕 F₂ ξ)))
            linarith
      _ ≤ Real.sqrt (∫ ξ : V d, ((1 + ‖ξ + q'‖) ^ m * ‖𝓕 F₁ (ξ + q')‖) ^ 2) *
            Real.sqrt (∫ ξ : V d, ((1 + ‖ξ‖) ^ m * ‖𝓕 F₂ ξ‖) ^ 2) :=
            hcs_L2 (fun _ => by positivity) (fun _ => by positivity) h1_shift_int h2_int hprod_int
      _ = Real.sqrt (∫ ξ : V d, ((1 + ‖ξ‖) ^ m * ‖𝓕 F₁ ξ‖) ^ 2) *
            Real.sqrt (∫ ξ : V d, ((1 + ‖ξ‖) ^ m * ‖𝓕 F₂ ξ‖) ^ 2) := by rw [h1_shift_eq]
      _ ≤ ((1 + (d : ℝ)) ^ m * schwartzL2 m F₁) * ((1 + (d : ℝ)) ^ m * schwartzL2 m F₂) :=
            mul_le_mul h1_le h2_le (Real.sqrt_nonneg _)
              (mul_nonneg (pow_nonneg (by positivity) m) (schwartzL2_nonneg m F₁))
      _ = ((1 + (d : ℝ)) ^ 2) ^ m * schwartzL2 m F₁ * schwartzL2 m F₂ := by
            rw [pow_right_comm]; ring
  -- Combine Bound 1 and Bound 2!
  have hs_norm : ‖s‖ = ‖x₁ - x₂‖ / δ := by
    dsimp only [s]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le), inv_mul_eq_div]
  have hq_norm : ‖(2 * Real.pi)⁻¹ • q‖ = (‖p₁ - p₂‖ / δ) / (2 * Real.pi) := by
    dsimp only [q]
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (inv_nonneg.mpr hδ.le),
      norm_sub_rev p₂ p₁]
    ring
  have hcomb : 1 + (‖x₁ - x₂‖ + ‖p₁ - p₂‖) / δ ≤
      4 * Real.pi * max (1 + ‖s‖) (1 + ‖(2 * Real.pi)⁻¹ • q‖) := by
    rw [hs_norm, hq_norm, add_div]
    have h1 : 1 + ‖x₁ - x₂‖ / δ ≤ max (1 + ‖x₁ - x₂‖ / δ) (1 + ‖p₁ - p₂‖ / δ / (2 * Real.pi)) := le_max_left _ _
    have h2 : 1 + ‖p₁ - p₂‖ / δ / (2 * Real.pi) ≤ max (1 + ‖x₁ - x₂‖ / δ) (1 + ‖p₁ - p₂‖ / δ / (2 * Real.pi)) := le_max_right _ _
    have h2pi : (2 * Real.pi) * (‖p₁ - p₂‖ / δ / (2 * Real.pi)) = ‖p₁ - p₂‖ / δ := by
      field_simp [Real.pi_ne_zero]
    have hpi3 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    nlinarith [div_nonneg (norm_nonneg (x₁ - x₂)) hδ.le, div_nonneg (norm_nonneg (p₁ - p₂)) hδ.le]
  have hmax_pow : (max (1 + ‖s‖) (1 + ‖(2 * Real.pi)⁻¹ • q‖)) ^ m * Ival ≤
      ((1 + (d : ℝ)) ^ 2) ^ m * schwartzL2 m F₁ * schwartzL2 m F₂ := by
    rcases le_total (1 + ‖s‖) (1 + ‖(2 * Real.pi)⁻¹ • q‖) with hle | hle
    · rw [max_eq_right hle]; exact hmomentum
    · rw [max_eq_left hle]; exact hspatial
  have hden_pos : 0 < (1 + (‖x₁ - x₂‖ + ‖p₁ - p₂‖) / δ) ^ m := by positivity
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hden_pos, mul_comm Ival]
  calc
    (1 + (‖x₁ - x₂‖ + ‖p₁ - p₂‖) / δ) ^ m * Ival
        ≤ (4 * Real.pi * max (1 + ‖s‖) (1 + ‖(2 * Real.pi)⁻¹ • q‖)) ^ m * Ival :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcomb m) (norm_nonneg _)
    _ = (4 * Real.pi) ^ m * ((max (1 + ‖s‖) (1 + ‖(2 * Real.pi)⁻¹ • q‖)) ^ m * Ival) := by
          rw [mul_pow]; ring
    _ ≤ (4 * Real.pi) ^ m * (((1 + (d : ℝ)) ^ 2) ^ m * schwartzL2 m F₁ * schwartzL2 m F₂) :=
          mul_le_mul_of_nonneg_left hmax_pow (by positivity)
    _ = (4 * Real.pi * (1 + (d : ℝ)) ^ 2) ^ m * schwartzL2 m F₁ * schwartzL2 m F₂ := by
          rw [← mul_assoc, ← mul_assoc, ← mul_pow]

end Weyl.Dyn
