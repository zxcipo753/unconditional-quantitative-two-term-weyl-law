module

public import TwoTermWeylLawLean.ConvexAnalyticChords
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal Classical

namespace Weyl
namespace Analytic

open Tubes

/-! ## Complex Euclidean coordinates, complex dot product, and holomorphic square root -/

/-- Complex `d`-space equipped with the sup norm (`Fin d → ℂ`). -/
abbrev CV (d : ℕ) := Fin d → ℂ

/-- Canonical embedding `V d ↪ CV d` sending each real coordinate to `ℂ`. -/
def r2c {d : ℕ} (x : V d) : CV d := fun i => (x i : ℂ)

/-- Bilinear (non-conjugate) complex dot product matching the real inner product on `r2c`. -/
def cdot {d : ℕ} (u v : CV d) : ℂ := ∑ i : Fin d, u i * v i

lemma r2c_add {d : ℕ} (x y : V d) : r2c (x + y) = r2c x + r2c y := by
  funext i; simp [r2c]

lemma r2c_sub {d : ℕ} (x y : V d) : r2c (x - y) = r2c x - r2c y := by
  funext i; simp [r2c]

lemma r2c_neg {d : ℕ} (x : V d) : r2c (-x) = -r2c x := by
  funext i; simp [r2c]

lemma r2c_smul {d : ℕ} (c : ℝ) (x : V d) : r2c (c • x) = (c : ℂ) • r2c x := by
  funext i; simp [r2c]

lemma norm_r2c_le {d : ℕ} (x : V d) : ‖r2c x‖ ≤ ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  intro i
  simp only [r2c,Complex.norm_real,Real.norm_eq_abs]
  exact Real.norm_eq_abs (x i) ▸ PiLp.norm_apply_le x i

lemma norm_le_sqrt_mul_norm_r2c {d : ℕ} (x : V d) : ‖x‖ ≤ Real.sqrt d * ‖r2c x‖ := by
  have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt d * ‖r2c x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq,mul_pow,Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ i : Fin d, ‖x i‖ ^ 2
        ≤ ∑ _i : Fin d, ‖r2c x‖ ^ 2 := Finset.sum_le_sum fun i _ => by
          have hi : ‖x i‖ ≤ ‖r2c x‖ := by
            have h1 := norm_le_pi_norm (r2c x) i
            simpa [r2c,Complex.norm_real] using h1
          exact sq_le_sq' (by linarith [norm_nonneg (x i),norm_nonneg (r2c x)]) hi
      _ = (d : ℝ) * ‖r2c x‖ ^ 2 := by simp
  nlinarith [norm_nonneg x,mul_nonneg (Real.sqrt_nonneg d) (norm_nonneg (r2c x))]

lemma cdot_r2c {d : ℕ} (u v : V d) : cdot (r2c u) (r2c v) = (⟪u, v⟫ : ℂ) := by
  unfold cdot r2c
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct,star_trivial,Complex.ofReal_sum,Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma norm_cdot_le {d : ℕ} (u v : CV d) : ‖cdot u v‖ ≤ (d : ℝ) * ‖u‖ * ‖v‖ := by
  unfold cdot
  calc ‖∑ i : Fin d, u i * v i‖
      ≤ ∑ i : Fin d, ‖u i * v i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, ‖u‖ * ‖v‖ := Finset.sum_le_sum fun i _ => by
        rw [norm_mul]
        exact mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm v i) (norm_nonneg _) (norm_nonneg _)
    _ = (d : ℝ) * ‖u‖ * ‖v‖ := by simp [mul_assoc]

lemma cdot_comm {d : ℕ} (u v : CV d) : cdot u v = cdot v u := by
  unfold cdot; refine Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma cdot_add_left {d : ℕ} (u₁ u₂ v : CV d) : cdot (u₁ + u₂) v = cdot u₁ v + cdot u₂ v := by
  unfold cdot; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by simp [add_mul]

lemma cdot_add_right {d : ℕ} (u v₁ v₂ : CV d) : cdot u (v₁ + v₂) = cdot u v₁ + cdot u v₂ := by
  rw [cdot_comm,cdot_add_left,cdot_comm v₁,cdot_comm v₂]

lemma cdot_sub_left {d : ℕ} (u₁ u₂ v : CV d) : cdot (u₁ - u₂) v = cdot u₁ v - cdot u₂ v := by
  unfold cdot; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by simp [sub_mul]

lemma cdot_sub_right {d : ℕ} (u v₁ v₂ : CV d) : cdot u (v₁ - v₂) = cdot u v₁ - cdot u v₂ := by
  rw [cdot_comm,cdot_sub_left,cdot_comm v₁,cdot_comm v₂]

lemma cdot_smul_left {d : ℕ} (c : ℂ) (u v : CV d) : cdot (c • u) v = c * cdot u v := by
  unfold cdot; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by simp [mul_assoc]

lemma cdot_smul_right {d : ℕ} (c : ℂ) (u v : CV d) : cdot u (c • v) = c * cdot u v := by
  rw [cdot_comm,cdot_smul_left,cdot_comm]

lemma differentiableOn_cv_iff {d : ℕ} {f : ℂ → CV d} {U : Set ℂ} :
    DifferentiableOn ℂ f U ↔ ∀ i : Fin d, DifferentiableOn ℂ (fun z => f z i) U := by
  constructor
  · intro hf i z hz
    exact ((ContinuousLinearMap.proj i).differentiableAt.comp_differentiableWithinAt z (hf z hz))
  · intro hf z hz
    exact differentiableWithinAt_pi.mpr fun i => hf i z hz

lemma differentiableOn_cdot {d : ℕ} {u v : ℂ → CV d} {U : Set ℂ}
    (hu : DifferentiableOn ℂ u U) (hv : DifferentiableOn ℂ v U) :
    DifferentiableOn ℂ (fun z => cdot (u z) (v z)) U := by
  unfold cdot
  exact DifferentiableOn.fun_sum fun i _ =>
    ((differentiableOn_cv_iff.mp hu i).mul (differentiableOn_cv_iff.mp hv i))

lemma differentiableOn_cv_smul {d : ℕ} {c : ℂ → ℂ} {v : ℂ → CV d} {U : Set ℂ}
    (hc : DifferentiableOn ℂ c U) (hv : DifferentiableOn ℂ v U) :
    DifferentiableOn ℂ (fun z => c z • v z) U := by
  rw [differentiableOn_cv_iff]
  intro i
  exact hc.mul (differentiableOn_cv_iff.mp hv i)

/-- Principal holomorphic square root on `ball (1 : ℂ) (1/2)`. -/
def csqrt (w : ℂ) : ℂ := Complex.exp ((1 / 2 : ℂ) * Complex.log w)

lemma mem_slitPlane_of_mem_ball_one {w : ℂ} (hw : w ∈ ball (1 : ℂ) (1 / 2)) :
    w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  rw [mem_ball,dist_eq_norm] at hw
  have h1 : |w.re - 1| ≤ ‖w - 1‖ := by
    simpa [Complex.sub_re,Complex.one_re] using Complex.abs_re_le_norm (w - 1)
  linarith [(abs_le.mp (h1.trans hw.le)).1]

lemma csqrt_sq {w : ℂ} (hw : w ∈ ball (1 : ℂ) (1 / 2)) : csqrt w ^ 2 = w := by
  have hne : w ≠ 0 := Complex.slitPlane_ne_zero (mem_slitPlane_of_mem_ball_one hw)
  unfold csqrt
  rw [sq,← Complex.exp_add]
  have : (1 / 2 : ℂ) * Complex.log w + (1 / 2 : ℂ) * Complex.log w = Complex.log w := by ring
  rw [this,Complex.exp_log hne]

lemma csqrt_ofReal {x : ℝ} (hx : 0 < x) : csqrt (x : ℂ) = (Real.sqrt x : ℂ) := by
  unfold csqrt
  rw [← Complex.ofReal_log hx.le]
  have h1 : (1 / 2 : ℂ) * (Real.log x : ℂ) = ((Real.log x / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h1,← Complex.ofReal_exp]
  congr 1
  rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hx]; ring_nf

lemma hasDerivAt_csqrt {w : ℂ} (hw : w ∈ ball (1 : ℂ) (1 / 2)) :
    HasDerivAt csqrt ((2 * csqrt w)⁻¹) w := by
  have hsl : w ∈ Complex.slitPlane := mem_slitPlane_of_mem_ball_one hw
  have h1 : HasDerivAt (fun z : ℂ => (1 / 2 : ℂ) * Complex.log z) ((1 / 2 : ℂ) * w⁻¹) w :=
    (Complex.hasDerivAt_log hsl).const_mul (1 / 2 : ℂ)
  have h2 := h1.cexp
  have hsq : csqrt w * csqrt w = w := by rw [← sq,csqrt_sq hw]
  have hne : csqrt w ≠ 0 := fun h0 => by
    rw [h0,zero_mul] at hsq; exact Complex.slitPlane_ne_zero hsl hsq.symm
  have hder : Complex.exp ((1 / 2 : ℂ) * Complex.log w) * ((1 / 2 : ℂ) * w⁻¹) = (2 * csqrt w)⁻¹ := by
    have hinv : w⁻¹ = (csqrt w * csqrt w)⁻¹ := congrArg Inv.inv hsq.symm
    change csqrt w * ((1 / 2 : ℂ) * w⁻¹) = (2 * csqrt w)⁻¹
    rw [hinv]
    field_simp [hne]
  rwa [hder] at h2

lemma norm_csqrt_ge {w : ℂ} (hw : w ∈ ball (1 : ℂ) (1 / 2)) : (1 / 2 : ℝ) ≤ ‖csqrt w‖ := by
  have hsq := congrArg norm (csqrt_sq hw)
  rw [norm_pow] at hsq
  rw [mem_ball,dist_eq_norm] at hw
  have hw_ge : (1 / 2 : ℝ) ≤ ‖w‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) w
    rw [norm_one,norm_sub_rev] at h1; linarith
  nlinarith [norm_nonneg (csqrt w)]

lemma csqrt_lipschitz {w₁ w₂ : ℂ} (h1 : w₁ ∈ ball (1 : ℂ) (1 / 2)) (h2 : w₂ ∈ ball (1 : ℂ) (1 / 2)) :
    ‖csqrt w₁ - csqrt w₂‖ ≤ ‖w₁ - w₂‖ := by
  have hdiff : ∀ w ∈ ball (1 : ℂ) (1 / 2), HasDerivWithinAt csqrt ((2 * csqrt w)⁻¹) (ball 1 (1 / 2)) w :=
    fun w hw => (hasDerivAt_csqrt hw).hasDerivWithinAt
  have hbd : ∀ w ∈ ball (1 : ℂ) (1 / 2), ‖(2 * csqrt w)⁻¹‖ ≤ 1 := fun w hw => by
    rw [norm_inv,norm_mul,Complex.norm_ofNat]
    have hge := norm_csqrt_ge hw
    exact inv_le_one_of_one_le₀ (by linarith)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hdiff hbd (convex_ball 1 (1 / 2)) h2 h1
  simpa using hmvt

lemma csqrt_inv_lipschitz {w₁ w₂ : ℂ} (h1 : w₁ ∈ ball (1 : ℂ) (1 / 2)) (h2 : w₂ ∈ ball (1 : ℂ) (1 / 2)) :
    ‖(csqrt w₁)⁻¹ - (csqrt w₂)⁻¹‖ ≤ 4 * ‖w₁ - w₂‖ := by
  have hn1 : (1 / 2 : ℝ) ≤ ‖csqrt w₁‖ := norm_csqrt_ge h1
  have hn2 : (1 / 2 : ℝ) ≤ ‖csqrt w₂‖ := norm_csqrt_ge h2
  have hne1 : csqrt w₁ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hne2 : csqrt w₂ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have heq : (csqrt w₁)⁻¹ - (csqrt w₂)⁻¹ = (csqrt w₂ - csqrt w₁) / (csqrt w₁ * csqrt w₂) := by
    field_simp [hne1,hne2]
  rw [heq,norm_div,norm_mul,norm_sub_rev]
  have hlip := csqrt_lipschitz h1 h2
  have hprod : (1 / 4 : ℝ) ≤ ‖csqrt w₁‖ * ‖csqrt w₂‖ := by nlinarith
  calc ‖csqrt w₁ - csqrt w₂‖ / (‖csqrt w₁‖ * ‖csqrt w₂‖)
      ≤ ‖w₁ - w₂‖ / (1 / 4) := div_le_div₀ (norm_nonneg _) hlip (by norm_num) hprod
    _ = 4 * ‖w₁ - w₂‖ := by ring

/-! ## 1D Holomorphic Banach Contraction Theorem -/

/-- Uniform Banach fixed point theorem preserving holomorphicity on an open set `U ⊆ ℂ`. -/
theorem holomorphic_banach_fixed_point {U : Set ℂ} (hU : IsOpen U) {t₀ : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    {G : ℂ → ℂ → ℂ}
    (hG_hol : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f U → (∀ z ∈ U, f z ∈ closedBall t₀ ρ) →
      DifferentiableOn ℂ (fun z => G z (f z)) U)
    (hG_center : ∀ z ∈ U, ‖G z t₀ - t₀‖ ≤ ρ / 2)
    (hG_lip : ∀ z ∈ U, ∀ t₁ ∈ closedBall t₀ ρ, ∀ t₂ ∈ closedBall t₀ ρ,
      ‖G z t₁ - G z t₂‖ ≤ (1 / 2) * ‖t₁ - t₂‖) :
    ∃ T : ℂ → ℂ, DifferentiableOn ℂ T U ∧
      (∀ z ∈ U, T z ∈ closedBall t₀ ρ) ∧
      (∀ z ∈ U, G z (T z) = T z) ∧
      (∀ z ∈ U, ‖T z - t₀‖ ≤ 2 * ‖G z t₀ - t₀‖) ∧
      (∀ z ∈ U, ∀ t ∈ closedBall t₀ ρ, G z t = t → t = T z) := by
  let iter : ℕ → ℂ → ℂ := fun n => Nat.rec (fun _ => t₀) (fun _ prev z => G z (prev z)) n
  have hiter : ∀ n : ℕ, DifferentiableOn ℂ (iter n) U ∧
      (∀ z ∈ U, iter n z ∈ closedBall t₀ ρ) ∧
      (∀ z ∈ U, ‖iter (n + 1) z - iter n z‖ ≤ (ρ / 2) * (1 / 2 : ℝ) ^ n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨differentiableOn_const t₀,fun z _ => mem_closedBall_self hρ.le,fun z hz => ?_⟩
      simpa [iter] using hG_center z hz
    | succ n ih =>
      obtain ⟨hd,hmem,hstep⟩ := ih
      have hd' : DifferentiableOn ℂ (iter (n + 1)) U := hG_hol (iter n) hd hmem
      have hmem' : ∀ z ∈ U, iter (n + 1) z ∈ closedBall t₀ ρ := fun z hz => by
        rw [mem_closedBall,dist_eq_norm]
        have htri : ‖G z (iter n z) - t₀‖ ≤ ‖G z (iter n z) - G z t₀‖ + ‖G z t₀ - t₀‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (G z (iter n z) - G z t₀) (G z t₀ - t₀)
        have h1 := hG_lip z hz (iter n z) (hmem z hz) t₀ (mem_closedBall_self hρ.le)
        have h2 : ‖iter n z - t₀‖ ≤ ρ := by simpa [mem_closedBall,dist_eq_norm] using hmem z hz
        have h3 := hG_center z hz
        change ‖G z (iter n z) - t₀‖ ≤ ρ
        linarith
      refine ⟨hd',hmem',fun z hz => ?_⟩
      change ‖G z (iter (n + 1) z) - G z (iter n z)‖ ≤ (ρ / 2) * (1 / 2 : ℝ) ^ (n + 1)
      have h1 := hG_lip z hz (iter (n + 1) z) (hmem' z hz) (iter n z) (hmem z hz)
      have h2 := hstep z hz
      rw [pow_succ]; linarith
  let term : ℕ → ℂ → ℂ := fun n z => iter (n + 1) z - iter n z
  let T : ℂ → ℂ := fun z => t₀ + ∑' n : ℕ, term n z
  have hsum_norm : Summable (fun n : ℕ => (ρ / 2) * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (ρ / 2)
  have hT_hol : DifferentiableOn ℂ T U := by
    refine (differentiableOn_const t₀).add ?_
    exact Complex.differentiableOn_tsum_of_summable_norm hsum_norm
      (fun n => (hiter (n + 1)).1.sub (hiter n).1) hU (fun n z hz => (hiter n).2.2 z hz)
  have hT_tend : ∀ z ∈ U, Tendsto (fun N : ℕ => iter N z) atTop (𝓝 (T z)) := fun z hz => by
    have hsumm : Summable (fun n : ℕ => term n z) :=
      Summable.of_norm_bounded hsum_norm fun n => (hiter n).2.2 z hz
    have hhas := hsumm.hasSum.tendsto_sum_nat
    have htele : ∀ N : ℕ, t₀ + ∑ n ∈ Finset.range N, term n z = iter N z := by
      intro N
      induction N with
      | zero => simp [iter]
      | succ N ihN =>
        rw [Finset.sum_range_succ,← add_assoc,ihN]; dsimp only [term]; ring
    have h1 := (tendsto_const_nhds (x := t₀)).add hhas
    exact h1.congr fun N => htele N
  have hT_mem : ∀ z ∈ U, T z ∈ closedBall t₀ ρ := fun z hz =>
    isClosed_closedBall.mem_of_tendsto (hT_tend z hz) (Eventually.of_forall fun N => (hiter N).2.1 z hz)
  have hT_fix : ∀ z ∈ U, G z (T z) = T z := fun z hz => by
    have hlip_on : LipschitzOnWith (1 / 2 : NNReal) (G z) (closedBall t₀ ρ) := fun t₁ ht₁ t₂ ht₂ => by
      rw [edist_dist,edist_dist,dist_eq_norm,dist_eq_norm,← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by simpa using hG_lip z hz t₁ ht₁ t₂ ht₂)
    have hcont : ContinuousOn (G z) (closedBall t₀ ρ) := hlip_on.continuousOn
    have hlim1 : Tendsto (fun N : ℕ => iter (N + 1) z) atTop (𝓝 (T z)) :=
      (hT_tend z hz).comp (tendsto_add_atTop_nat 1)
    have hlim2 : Tendsto (fun N : ℕ => G z (iter N z)) atTop (𝓝 (G z (T z))) :=
      (hcont (T z) (hT_mem z hz)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hT_tend z hz)
          (Eventually.of_forall fun N => (hiter N).2.1 z hz))
    exact tendsto_nhds_unique hlim2 hlim1
  have hT_dist : ∀ z ∈ U, ‖T z - t₀‖ ≤ 2 * ‖G z t₀ - t₀‖ := fun z hz => by
    have h1 : ‖T z - t₀‖ ≤ ‖G z (T z) - G z t₀‖ + ‖G z t₀ - t₀‖ := by
      conv_lhs => rw [← hT_fix z hz]
      simpa [sub_add_sub_cancel] using norm_add_le (G z (T z) - G z t₀) (G z t₀ - t₀)
    have h2 := hG_lip z hz (T z) (hT_mem z hz) t₀ (mem_closedBall_self hρ.le)
    linarith
  have hT_uniq : ∀ z ∈ U, ∀ t ∈ closedBall t₀ ρ, G z t = t → t = T z := fun z hz t ht hfix => by
    have h1 : ‖t - T z‖ ≤ (1 / 2) * ‖t - T z‖ := by
      conv_lhs => rw [← hfix,← hT_fix z hz]
      exact hG_lip z hz t ht (T z) (hT_mem z hz)
    have h0 : ‖t - T z‖ = 0 := by linarith [norm_nonneg (t - T z)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  exact ⟨T,hT_hol,hT_mem,hT_fix,hT_dist,hT_uniq⟩

/-! ## Local complexification of real-analytic functions via coordinate power series -/

private lemma hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) {f f' : ι → ℂ → ℂ} {z : ℂ}
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i z) z) :
    HasDerivAt (fun w => ∏ i ∈ s, f i w) (∑ i ∈ s, f' i z * ∏ j ∈ s.erase i, f j z) z := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const z (1 : ℂ)
  | insert a s ha ih =>
    have hfa : HasDerivAt (f a) (f' a z) z := hf a (Finset.mem_insert_self a s)
    have hfs := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hmul := hfa.mul hfs
    have heq : (fun w => ∏ i ∈ insert a s, f i w) = fun w => f a w * ∏ i ∈ s, f i w :=
      funext fun w => Finset.prod_insert ha
    rw [heq]
    convert hmul using 1
    rw [Finset.sum_insert ha,Finset.erase_insert ha,Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : a ≠ i := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne,Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
    ring

/-- Complexified `n`-homogeneous term of a real formal multilinear series `p`. -/
private def pTerm {d : ℕ} (p : FormalMultilinearSeries ℝ (V d) ℝ) (n : ℕ) (w : CV d) : ℂ :=
  ∑ α : Fin n → Fin d, ((p n (fun k => axis (α k)) : ℝ) : ℂ) * ∏ k : Fin n, w (α k)

/-- First coordinate derivative of `pTerm p n`. -/
private def pGradTerm {d : ℕ} (p : FormalMultilinearSeries ℝ (V d) ℝ) (n : ℕ) (j : Fin d) (w : CV d) : ℂ :=
  ∑ α : Fin n → Fin d, ((p n (fun k => axis (α k)) : ℝ) : ℂ) *
    ∑ m : Fin n, if α m = j then ∏ k ∈ Finset.univ.erase m, w (α k) else 0

/-- Second coordinate derivative of `pTerm p n`. -/
private def pHessTerm {d : ℕ} (p : FormalMultilinearSeries ℝ (V d) ℝ) (n : ℕ) (i j : Fin d) (w : CV d) : ℂ :=
  ∑ α : Fin n → Fin d, ((p n (fun k => axis (α k)) : ℝ) : ℂ) *
    ∑ m : Fin n, if α m = i then
      ∑ l ∈ Finset.univ.erase m, if α l = j then
        ∏ k ∈ (Finset.univ.erase m).erase l, w (α k)
      else 0
    else 0

private lemma differentiableOn_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {U : Set ℂ}
    (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) U) :
    DifferentiableOn ℂ (fun w => ∏ i ∈ s, f i w) U := by
  induction s using Finset.induction_on with
  | empty => simp [differentiableOn_const]
  | insert a s ha ih =>
    have heq : (fun w => ∏ i ∈ insert a s, f i w) = fun w => f a w * ∏ i ∈ s, f i w :=
      funext fun w => Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma pTerm_r2c {d : ℕ} (p : FormalMultilinearSeries ℝ (V d) ℝ) (n : ℕ) (x : V d) :
    pTerm p n (r2c x) = ((p n (fun _ => x) : ℝ) : ℂ) := by
  have hax : x = ∑ j : Fin d, x j • axis j := by
    apply ext_inner_right ℝ
    intro w
    rw [sum_inner,EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct,star_trivial,real_inner_smul_left]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct,star_trivial,axis,EuclideanSpace.single]
    rw [Finset.sum_eq_single j]
    · simp [mul_comm]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact (h (Finset.mem_univ j)).elim
  have hexp : ∀ k : Fin n, x = ∑ j : Fin d, x j • axis j := fun _ => hax
  have hmult : p n (fun _ => x) = ∑ α : Fin n → Fin d, (∏ k : Fin n, x (α k)) * p n (fun k => axis (α k)) := by
    have h1 : (fun _ : Fin n => x) = fun _ : Fin n => ∑ j : Fin d, x j • axis j := funext hexp
    rw [h1,ContinuousMultilinearMap.map_sum_finset]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [ContinuousMultilinearMap.map_smul_univ]; rfl
  rw [hmult,Complex.ofReal_sum]
  unfold pTerm r2c
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Complex.ofReal_mul,Complex.ofReal_prod,mul_comm]

private lemma norm_pTerm_le {d : ℕ} (p : FormalMultilinearSeries ℝ (V d) ℝ) (n : ℕ)
    {w : CV d} {r : ℝ} (hw : ‖w‖ ≤ r) :
    ‖pTerm p n w‖ ≤ ‖p n‖ * ((d : ℝ) * r) ^ n := by
  unfold pTerm
  calc ‖∑ α : Fin n → Fin d, ((p n (fun k => axis (α k)) : ℝ) : ℂ) * ∏ k : Fin n, w (α k)‖
      ≤ ∑ α : Fin n → Fin d, ‖((p n (fun k => axis (α k)) : ℝ) : ℂ) * ∏ k : Fin n, w (α k)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _α : Fin n → Fin d, ‖p n‖ * r ^ n := Finset.sum_le_sum fun α _ => by
        rw [norm_mul,Complex.norm_real,norm_prod]
        have hp : ‖p n (fun k => axis (α k))‖ ≤ ‖p n‖ := by
          refine (ContinuousMultilinearMap.le_opNorm (p n) _).trans_eq ?_
          simp [axis]
        have hpr : ∏ k : Fin n, ‖w (α k)‖ ≤ r ^ n := by
          calc ∏ k : Fin n, ‖w (α k)‖ ≤ ∏ _k : Fin n, r :=
                Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => (norm_le_pi_norm w (α k)).trans hw
            _ = r ^ n := by simp
        exact mul_le_mul hp hpr (Finset.prod_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _)
    _ = ‖p n‖ * ((d : ℝ) * r) ^ n := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
          nsmul_eq_mul,Nat.cast_pow,mul_pow]; ring

private lemma norm_pGradTerm_le {d : ℕ} (p : FormalMultilinearSeries ℝ (V d) ℝ) (n : ℕ) (j : Fin d)
    {w : CV d} {r : ℝ} (hr : 0 < r) (hw : ‖w‖ ≤ r) :
    ‖pGradTerm p n j w‖ ≤ (n : ℝ) * r⁻¹ * ‖p n‖ * ((d : ℝ) * r) ^ n := by
  unfold pGradTerm
  cases n with
  | zero => simp
  | succ n =>
    calc ‖∑ α : Fin (n + 1) → Fin d, ((p (n + 1) (fun k => axis (α k)) : ℝ) : ℂ) *
            ∑ m : Fin (n + 1), if α m = j then ∏ k ∈ Finset.univ.erase m, w (α k) else 0‖
        ≤ ∑ α : Fin (n + 1) → Fin d, ‖((p (n + 1) (fun k => axis (α k)) : ℝ) : ℂ)‖ *
            ‖∑ m : Fin (n + 1), if α m = j then ∏ k ∈ Finset.univ.erase m, w (α k) else 0‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => by rw [norm_mul])
      _ ≤ ∑ _α : Fin (n + 1) → Fin d, ‖p (n + 1)‖ * (((n + 1 : ℕ) : ℝ) * r ^ n) :=
          Finset.sum_le_sum fun α _ => by
            have hp : ‖((p (n + 1) (fun k => axis (α k)) : ℝ) : ℂ)‖ ≤ ‖p (n + 1)‖ := by
              rw [Complex.norm_real]
              refine (ContinuousMultilinearMap.le_opNorm (p (n + 1)) _).trans_eq ?_
              simp [axis]
            have hinner : ‖∑ m : Fin (n + 1), if α m = j then ∏ k ∈ Finset.univ.erase m, w (α k) else 0‖ ≤
                ((n + 1 : ℕ) : ℝ) * r ^ n := by
              refine (norm_sum_le _ _).trans ?_
              calc ∑ m : Fin (n + 1), ‖if α m = j then ∏ k ∈ Finset.univ.erase m, w (α k) else 0‖
                  ≤ ∑ _m : Fin (n + 1), r ^ n := Finset.sum_le_sum fun m _ => by
                    split_ifs
                    · rw [norm_prod]
                      have hcard : (Finset.univ.erase m : Finset (Fin (n + 1))).card = n := by
                        rw [Finset.card_erase_of_mem (Finset.mem_univ m),Finset.card_univ,Fintype.card_fin]
                        omega
                      calc ∏ k ∈ Finset.univ.erase m, ‖w (α k)‖
                          ≤ ∏ _k ∈ Finset.univ.erase m, r :=
                            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ =>
                              (norm_le_pi_norm w (α k)).trans hw
                        _ = r ^ n := by rw [Finset.prod_const,hcard]
                    · rw [norm_zero]; positivity
                _ = ((n + 1 : ℕ) : ℝ) * r ^ n := by simp
            exact mul_le_mul hp hinner (norm_nonneg _) (norm_nonneg _)
      _ = ((n + 1 : ℕ) : ℝ) * r⁻¹ * ‖p (n + 1)‖ * ((d : ℝ) * r) ^ (n + 1) := by
          rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
            nsmul_eq_mul,Nat.cast_pow,mul_pow,pow_succ r n]
          field_simp [hr.ne']

private lemma norm_pHessTerm_le {d : ℕ} (p : FormalMultilinearSeries ℝ (V d) ℝ) (n : ℕ) (i j : Fin d)
    {w : CV d} {r : ℝ} (hr : 0 < r) (hw : ‖w‖ ≤ r) :
    ‖pHessTerm p n i j w‖ ≤ (n : ℝ) ^ 2 * (r ^ 2)⁻¹ * ‖p n‖ * ((d : ℝ) * r) ^ n := by
  cases n with
  | zero => unfold pHessTerm; simp
  | succ n =>
    cases n with
    | zero =>
      unfold pHessTerm
      have hz : ∀ α : Fin 1 → Fin d,
          (∑ m : Fin 1, if α m = i then
            ∑ l ∈ Finset.univ.erase m, if α l = j then
              ∏ k ∈ (Finset.univ.erase m).erase l, w (α k) else 0 else 0) = 0 := fun α => by
        refine Finset.sum_eq_zero fun m _ => ?_
        have hemp : (Finset.univ.erase m : Finset (Fin 1)) = ∅ := by
          ext l; simp [Subsingleton.elim l m]
        rw [hemp]; simp
      simp_rw [hz,mul_zero,Finset.sum_const_zero,norm_zero]
      positivity
    | succ n =>
      unfold pHessTerm
      calc ‖∑ α : Fin (n + 2) → Fin d, ((p (n + 2) (fun k => axis (α k)) : ℝ) : ℂ) *
              ∑ m : Fin (n + 2), if α m = i then
                ∑ l ∈ Finset.univ.erase m, if α l = j then
                  ∏ k ∈ (Finset.univ.erase m).erase l, w (α k) else 0 else 0‖
          ≤ ∑ α : Fin (n + 2) → Fin d, ‖((p (n + 2) (fun k => axis (α k)) : ℝ) : ℂ)‖ *
              ‖∑ m : Fin (n + 2), if α m = i then
                ∑ l ∈ Finset.univ.erase m, if α l = j then
                  ∏ k ∈ (Finset.univ.erase m).erase l, w (α k) else 0 else 0‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => by rw [norm_mul])
        _ ≤ ∑ _α : Fin (n + 2) → Fin d, ‖p (n + 2)‖ * (((n + 2 : ℕ) : ℝ) ^ 2 * r ^ n) :=
            Finset.sum_le_sum fun α _ => by
              have hp : ‖((p (n + 2) (fun k => axis (α k)) : ℝ) : ℂ)‖ ≤ ‖p (n + 2)‖ := by
                rw [Complex.norm_real]
                refine (ContinuousMultilinearMap.le_opNorm (p (n + 2)) _).trans_eq ?_
                simp [axis]
              have hinner : ‖∑ m : Fin (n + 2), if α m = i then
                  ∑ l ∈ Finset.univ.erase m, if α l = j then
                    ∏ k ∈ (Finset.univ.erase m).erase l, w (α k) else 0 else 0‖ ≤
                  ((n + 2 : ℕ) : ℝ) ^ 2 * r ^ n := by
                refine (norm_sum_le _ _).trans ?_
                calc ∑ m : Fin (n + 2), ‖if α m = i then
                        ∑ l ∈ Finset.univ.erase m, if α l = j then
                          ∏ k ∈ (Finset.univ.erase m).erase l, w (α k) else 0 else 0‖
                    ≤ ∑ _m : Fin (n + 2), ((n + 2 : ℕ) : ℝ) * r ^ n := Finset.sum_le_sum fun m _ => by
                      split_ifs
                      · refine (norm_sum_le _ _).trans ?_
                        have hcard1 : (Finset.univ.erase m : Finset (Fin (n + 2))).card = n + 1 := by
                          rw [Finset.card_erase_of_mem (Finset.mem_univ m),Finset.card_univ,Fintype.card_fin]
                          omega
                        calc ∑ l ∈ Finset.univ.erase m,
                                ‖if α l = j then ∏ k ∈ (Finset.univ.erase m).erase l, w (α k) else 0‖
                            ≤ ∑ _l ∈ Finset.univ.erase m, r ^ n := Finset.sum_le_sum fun l hl => by
                              split_ifs
                              · rw [norm_prod]
                                have hcard2 : ((Finset.univ.erase m).erase l).card = n := by
                                  rw [Finset.card_erase_of_mem hl,hcard1]; omega
                                calc ∏ k ∈ (Finset.univ.erase m).erase l, ‖w (α k)‖
                                    ≤ ∏ _k ∈ (Finset.univ.erase m).erase l, r :=
                                      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ =>
                                        (norm_le_pi_norm w (α k)).trans hw
                                  _ = r ^ n := by rw [Finset.prod_const,hcard2]
                              · rw [norm_zero]; positivity
                          _ = ((n + 1 : ℕ) : ℝ) * r ^ n := by rw [Finset.sum_const,hcard1,nsmul_eq_mul]
                          _ ≤ ((n + 2 : ℕ) : ℝ) * r ^ n := by
                              apply mul_le_mul_of_nonneg_right _ (by positivity)
                              exact_mod_cast (show n + 1 ≤ n + 2 by omega)
                      · rw [norm_zero]; positivity
                  _ = ((n + 2 : ℕ) : ℝ) ^ 2 * r ^ n := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
              exact mul_le_mul hp hinner (norm_nonneg _) (norm_nonneg _)
        _ = ((n + 2 : ℕ) : ℝ) ^ 2 * (r ^ 2)⁻¹ * ‖p (n + 2)‖ * ((d : ℝ) * r) ^ (n + 2) := by
            rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
              nsmul_eq_mul,Nat.cast_pow,mul_pow,show r ^ (n + 2) = r ^ n * r ^ 2 by rw [pow_add]]
            field_simp [hr.ne']

private lemma hasDerivAt_pTerm_comp {d : ℕ} (p : FormalMultilinearSeries ℝ (V d) ℝ) (n : ℕ)
    {γ γ' : ℂ → CV d} {z : ℂ} (hγ : ∀ i : Fin d, HasDerivAt (fun w => γ w i) (γ' z i) z) :
    HasDerivAt (fun w => pTerm p n (γ w)) (cdot (fun j => pGradTerm p n j (γ z)) (γ' z)) z := by
  unfold pTerm
  have hterm : ∀ α : Fin n → Fin d,
      HasDerivAt (fun w => ((p n (fun k => axis (α k)) : ℝ) : ℂ) * ∏ k : Fin n, γ w (α k))
        (((p n (fun k => axis (α k)) : ℝ) : ℂ) *
          ∑ m : Fin n, γ' z (α m) * ∏ k ∈ Finset.univ.erase m, γ z (α k)) z := fun α =>
    (hasDerivAt_finset_prod Finset.univ (f := fun k w => γ w (α k)) (f' := fun k w => γ' w (α k))
      fun k _ => hγ (α k)).const_mul _
  have hsum := HasDerivAt.fun_sum fun α (_ : α ∈ Finset.univ) => hterm α
  convert hsum using 1
  unfold cdot pGradTerm
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_eq_single (α m)]
  · simp only [↓reduceIte]; ring
  · intro j _ hne; simp [hne.symm]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma hasDerivAt_pGradTerm_comp {d : ℕ} (p : FormalMultilinearSeries ℝ (V d) ℝ) (n : ℕ)
    (i : Fin d) {γ γ' : ℂ → CV d} {z : ℂ} (hγ : ∀ k : Fin d, HasDerivAt (fun w => γ w k) (γ' z k) z) :
    HasDerivAt (fun w => pGradTerm p n i (γ w))
      (∑ j : Fin d, pHessTerm p n i j (γ z) * γ' z j) z := by
  unfold pGradTerm
  have hterm : ∀ α : Fin n → Fin d,
      HasDerivAt (fun w => ((p n (fun k => axis (α k)) : ℝ) : ℂ) *
          ∑ m : Fin n, if α m = i then ∏ k ∈ Finset.univ.erase m, γ w (α k) else 0)
        (((p n (fun k => axis (α k)) : ℝ) : ℂ) *
          ∑ m : Fin n, if α m = i then
            ∑ l ∈ Finset.univ.erase m, γ' z (α l) * ∏ k ∈ (Finset.univ.erase m).erase l, γ z (α k)
          else 0) z := fun α => by
    refine (HasDerivAt.fun_sum fun m _ => ?_).const_mul _
    split_ifs
    · exact hasDerivAt_finset_prod (Finset.univ.erase m)
        (f := fun k w => γ w (α k)) (f' := fun k w => γ' w (α k)) fun k _ => hγ (α k)
    · exact hasDerivAt_const z 0
  have hsum := HasDerivAt.fun_sum fun α (_ : α ∈ Finset.univ) => hterm α
  convert hsum using 1
  unfold pHessTerm
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hite : ∀ j : Fin d,
      ((p n (fun k => axis (α k)) : ℝ) : ℂ) *
        (if α m = i then ∑ l ∈ Finset.univ.erase m, if α l = j then
          ∏ k ∈ (Finset.univ.erase m).erase l, γ z (α k) else 0 else 0) * γ' z j =
      if α m = i then ((p n (fun k => axis (α k)) : ℝ) : ℂ) *
        (∑ l ∈ Finset.univ.erase m, if α l = j then
          ∏ k ∈ (Finset.univ.erase m).erase l, γ z (α k) else 0) * γ' z j else 0 := fun j => by
    split_ifs <;> simp
  simp_rw [hite]
  split_ifs
  · simp_rw [Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_eq_single (α l)]
    · simp only [↓reduceIte]; ring
    · intro j _ hne; simp [hne.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp

private lemma nat_pow_le_exp_half (n : ℕ) : ((n : ℝ) ^ 2) ≤ 4 * (3 / 2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    by_cases hk : k < 6
    · interval_cases k <;> norm_num
    · have hge : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 6 ≤ k by omega)
      have hstep : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ (3 / 2 : ℝ) * (k : ℝ) ^ 2 := by
        push_cast; nlinarith
      calc ((k + 1 : ℕ) : ℝ) ^ 2 ≤ (3 / 2 : ℝ) * (k : ℝ) ^ 2 := hstep
        _ ≤ (3 / 2 : ℝ) * (4 * (3 / 2 : ℝ) ^ k) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = 4 * (3 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring

/-- Local complexification of a real-analytic function `f : V d → ℝ` around `y₀`. -/
private structure LocalComplexExt (d : ℕ) (f : V d → ℝ) (y₀ : V d) where
  ρ : ℝ
  M : ℝ
  hρ : 0 < ρ
  hM : 1 ≤ M
  fC : CV d → ℂ
  gC : CV d → CV d
  hC : CV d → Fin d → Fin d → ℂ
  real_eq : ∀ x : V d, ‖x - y₀‖ < ρ → fC (r2c x) = (f x : ℂ)
  fC_bd : ∀ w ∈ ball (r2c y₀) ρ, ‖fC w‖ ≤ M
  gC_bd : ∀ w ∈ ball (r2c y₀) ρ, ‖gC w‖ ≤ M
  hC_bd : ∀ w ∈ ball (r2c y₀) ρ, ∀ i j, ‖hC w i j‖ ≤ M
  fC_deriv : ∀ {U : Set ℂ} {γ γ' : ℂ → CV d}, IsOpen U →
    (∀ z ∈ U, γ z ∈ ball (r2c y₀) ρ) →
    (∀ z ∈ U, ∀ i : Fin d, HasDerivAt (fun w => γ w i) (γ' z i) z) →
    ∀ z ∈ U, HasDerivAt (fun w => fC (γ w)) (cdot (gC (γ z)) (γ' z)) z
  gC_deriv : ∀ {U : Set ℂ} {γ γ' : ℂ → CV d}, IsOpen U →
    (∀ z ∈ U, γ z ∈ ball (r2c y₀) ρ) →
    (∀ z ∈ U, ∀ i : Fin d, HasDerivAt (fun w => γ w i) (γ' z i) z) →
    ∀ z ∈ U, ∀ i : Fin d, HasDerivAt (fun w => gC (γ w) i) (∑ j : Fin d, hC (γ z) i j * γ' z j) z
  hC_hol : ∀ {U : Set ℂ} {γ : ℂ → CV d}, IsOpen U →
    (∀ z ∈ U, γ z ∈ ball (r2c y₀) ρ) →
    DifferentiableOn ℂ γ U →
    ∀ i j : Fin d, DifferentiableOn ℂ (fun w => hC (γ w) i j) U

private lemma exists_local_complex_ext {d : ℕ} (hd : 1 ≤ d) {f : V d → ℝ} {y₀ : V d}
    (hf : AnalyticAt ℝ f y₀) : Nonempty (LocalComplexExt d f y₀) := by
  obtain ⟨p,r,hfps⟩ := hf
  have hr_pos : 0 < r := hfps.r_pos
  -- Choose `r₁ : NNReal` with `0 < r₁` and `(r₁ : ENNReal) < r`
  obtain ⟨r₁,hr₁_pos,hr₁_lt⟩ : ∃ r₁ : NNReal, 0 < r₁ ∧ (r₁ : ENNReal) < r := by
    rcases exists_between hr_pos with ⟨a,ha0,har⟩
    have ha_ne : a ≠ ⊤ := ne_top_of_lt har
    refine ⟨a.toNNReal,ENNReal.toNNReal_pos ha0.ne' ha_ne,?_⟩
    simpa [ENNReal.coe_toNNReal ha_ne] using har
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  let ρ : ℝ := (r₁ : ℝ) / (2 * (d : ℝ))
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hsumm_r1 : Summable (fun n : ℕ => ‖p n‖ * (r₁ : ℝ) ^ n) :=
    p.summable_norm_mul_pow (hr₁_lt.trans_le hfps.r_le)
  have hratio : (3 / 2 : ℝ) * ((d : ℝ) * ρ) ≤ (r₁ : ℝ) := by
    dsimp only [ρ]
    have : (3 / 2 : ℝ) * ((d : ℝ) * ((r₁ : ℝ) / (2 * (d : ℝ)))) = (3 / 4 : ℝ) * (r₁ : ℝ) := by
      field_simp [hd_pos.ne']; ring
    linarith [r₁.coe_nonneg]
  have hsumm_0 : Summable (fun n : ℕ => ‖p n‖ * ((d : ℝ) * ρ) ^ n) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hsumm_r1
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith [r₁.coe_nonneg]) n) (norm_nonneg _)
  have hsumm_2 : Summable (fun n : ℕ => (n : ℝ) ^ 2 * ‖p n‖ * ((d : ℝ) * ρ) ^ n) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (hsumm_r1.mul_left 4)
    have h1 := nat_pow_le_exp_half n
    calc (n : ℝ) ^ 2 * ‖p n‖ * ((d : ℝ) * ρ) ^ n
        ≤ (4 * (3 / 2 : ℝ) ^ n) * ‖p n‖ * ((d : ℝ) * ρ) ^ n := by gcongr
      _ = 4 * (‖p n‖ * ((3 / 2 : ℝ) * ((d : ℝ) * ρ)) ^ n) := by rw [mul_pow]; ring
      _ ≤ 4 * (‖p n‖ * (r₁ : ℝ) ^ n) := by
          gcongr
  have hsumm_1 : Summable (fun n : ℕ => (n : ℝ) * ‖p n‖ * ((d : ℝ) * ρ) ^ n) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hsumm_2
    have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      cases n with
      | zero => simp
      | succ k => push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    gcongr
  let fC : CV d → ℂ := fun w => ∑' n : ℕ, pTerm p n (w - r2c y₀)
  let gC : CV d → CV d := fun w j => ∑' n : ℕ, pGradTerm p n j (w - r2c y₀)
  let hC : CV d → Fin d → Fin d → ℂ := fun w i j => ∑' n : ℕ, pHessTerm p n i j (w - r2c y₀)
  let S0 : ℝ := ∑' n : ℕ, ‖p n‖ * ((d : ℝ) * ρ) ^ n
  let S1 : ℝ := ρ⁻¹ * ∑' n : ℕ, (n : ℝ) * ‖p n‖ * ((d : ℝ) * ρ) ^ n
  let S2 : ℝ := (ρ ^ 2)⁻¹ * ∑' n : ℕ, (n : ℝ) ^ 2 * ‖p n‖ * ((d : ℝ) * ρ) ^ n
  let M : ℝ := max 1 (max S0 (max S1 S2))
  have hM : 1 ≤ M := le_max_left _ _
  have hreal : ∀ x : V d, ‖x - y₀‖ < ρ → fC (r2c x) = (f x : ℂ) := fun x hx => by
    have hlt_r : (‖x - y₀‖₊ : ENNReal) < r := by
      have h1 : ‖x - y₀‖ < (r₁ : ℝ) := by
        have : ρ ≤ (r₁ : ℝ) := by
          dsimp only [ρ]
          have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
          have h2d : (1 : ℝ) ≤ 2 * (d : ℝ) := by linarith
          exact div_le_self r₁.coe_nonneg h2d
        linarith
      exact lt_trans (ENNReal.coe_lt_coe.mpr (by exact_mod_cast h1)) hr₁_lt
    have hmem : x - y₀ ∈ Metric.eball (0 : V d) r := by
      rw [Metric.mem_eball,eDist_eq_eNorm_sub,sub_zero,eNorm_eq_nnNorm]; exact hlt_r
    have hsum := hfps.hasSum hmem
    rw [add_sub_cancel] at hsum
    have hsumC : HasSum (fun n : ℕ => ((p n (fun _ => x - y₀) : ℝ) : ℂ)) (f x : ℂ) :=
      Complex.ofRealCLM.hasSum hsum
    have heq : (fun n : ℕ => pTerm p n (r2c x - r2c y₀)) =
        fun n : ℕ => ((p n (fun _ => x - y₀) : ℝ) : ℂ) :=
      funext fun n => by rw [← r2c_sub,pTerm_r2c]
    dsimp only [fC]; rw [heq]; exact hsumC.tsum_eq
  have hfC_bd : ∀ w ∈ ball (r2c y₀) ρ, ‖fC w‖ ≤ M := fun w hw => by
    have hwn : ‖w - r2c y₀‖ ≤ ρ := by rw [mem_ball,dist_eq_norm] at hw; exact hw.le
    calc ‖∑' n : ℕ, pTerm p n (w - r2c y₀)‖
        ≤ ∑' n : ℕ, ‖pTerm p n (w - r2c y₀)‖ := norm_tsum_le_tsum_norm (hsumm_0.of_nonneg_of_le
            (fun _ => norm_nonneg _) fun n => norm_pTerm_le p n hwn)
      _ ≤ S0 := Summable.tsum_le_tsum (fun n => norm_pTerm_le p n hwn)
            (hsumm_0.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => norm_pTerm_le p n hwn) hsumm_0
      _ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hgC_bd : ∀ w ∈ ball (r2c y₀) ρ, ‖gC w‖ ≤ M := fun w hw => by
    have hwn : ‖w - r2c y₀‖ ≤ ρ := by rw [mem_ball,dist_eq_norm] at hw; exact hw.le
    rw [pi_norm_le_iff_of_nonneg (by linarith)]
    intro j
    have hsj : Summable (fun n : ℕ => ρ⁻¹ * ((n : ℝ) * ‖p n‖ * ((d : ℝ) * ρ) ^ n)) :=
      hsumm_1.mul_left ρ⁻¹
    have hterm_le : ∀ n : ℕ, ‖pGradTerm p n j (w - r2c y₀)‖ ≤
        ρ⁻¹ * ((n : ℝ) * ‖p n‖ * ((d : ℝ) * ρ) ^ n) := fun n => by
      have := norm_pGradTerm_le p n j hρ hwn; linarith
    calc ‖∑' n : ℕ, pGradTerm p n j (w - r2c y₀)‖
        ≤ ∑' n : ℕ, ‖pGradTerm p n j (w - r2c y₀)‖ :=
          norm_tsum_le_tsum_norm (hsj.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le)
      _ ≤ ∑' n : ℕ, ρ⁻¹ * ((n : ℝ) * ‖p n‖ * ((d : ℝ) * ρ) ^ n) :=
          Summable.tsum_le_tsum hterm_le (hsj.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le) hsj
      _ = S1 := by rw [tsum_mul_left]
      _ ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hhC_bd : ∀ w ∈ ball (r2c y₀) ρ, ∀ i j, ‖hC w i j‖ ≤ M := fun w hw i j => by
    have hwn : ‖w - r2c y₀‖ ≤ ρ := by rw [mem_ball,dist_eq_norm] at hw; exact hw.le
    have hsij : Summable (fun n : ℕ => (ρ ^ 2)⁻¹ * ((n : ℝ) ^ 2 * ‖p n‖ * ((d : ℝ) * ρ) ^ n)) :=
      hsumm_2.mul_left (ρ ^ 2)⁻¹
    have hterm_le : ∀ n : ℕ, ‖pHessTerm p n i j (w - r2c y₀)‖ ≤
        (ρ ^ 2)⁻¹ * ((n : ℝ) ^ 2 * ‖p n‖ * ((d : ℝ) * ρ) ^ n) := fun n => by
      have := norm_pHessTerm_le p n i j hρ hwn; linarith
    calc ‖∑' n : ℕ, pHessTerm p n i j (w - r2c y₀)‖
        ≤ ∑' n : ℕ, ‖pHessTerm p n i j (w - r2c y₀)‖ :=
          norm_tsum_le_tsum_norm (hsij.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le)
      _ ≤ ∑' n : ℕ, (ρ ^ 2)⁻¹ * ((n : ℝ) ^ 2 * ‖p n‖ * ((d : ℝ) * ρ) ^ n) :=
          Summable.tsum_le_tsum hterm_le (hsij.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le) hsij
      _ = S2 := by rw [tsum_mul_left]
      _ ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hfC_deriv : ∀ {U : Set ℂ} {γ γ' : ℂ → CV d}, IsOpen U →
      (∀ z ∈ U, γ z ∈ ball (r2c y₀) ρ) →
      (∀ z ∈ U, ∀ i : Fin d, HasDerivAt (fun w => γ w i) (γ' z i) z) →
      ∀ z ∈ U, HasDerivAt (fun w => fC (γ w)) (cdot (gC (γ z)) (γ' z)) z := by
    intro U γ γ' hU hγ_in hγ_d z hz
    have hterm_d : ∀ n : ℕ, ∀ w ∈ U,
        HasDerivAt (fun ζ => pTerm p n (γ ζ - r2c y₀))
          (cdot (fun j => pGradTerm p n j (γ w - r2c y₀)) (γ' w)) w := fun n w hw =>
      hasDerivAt_pTerm_comp p n (γ := fun ζ => γ ζ - r2c y₀) (γ' := γ')
        fun i => by simpa using (hγ_d w hw i).sub_const (r2c y₀ i)
    have hterm_hol : ∀ n : ℕ, DifferentiableOn ℂ (fun ζ => pTerm p n (γ ζ - r2c y₀)) U := fun n w hw =>
      (hterm_d n w hw).differentiableAt.differentiableWithinAt
    have hbd : ∀ n : ℕ, ∀ w ∈ U, ‖pTerm p n (γ w - r2c y₀)‖ ≤ ‖p n‖ * ((d : ℝ) * ρ) ^ n := fun n w hw =>
      norm_pTerm_le p n (by have := hγ_in w hw; rw [mem_ball,dist_eq_norm] at this; exact this.le)
    have hdiff_all := Complex.differentiableOn_tsum_of_summable_norm hsumm_0 hterm_hol hU hbd
    have hhas_der := Complex.hasSum_deriv_of_summable_norm hsumm_0 hterm_hol hU hbd hz
    have hsum_eq : (fun n : ℕ => deriv (fun ζ => pTerm p n (γ ζ - r2c y₀)) z) =
        fun n : ℕ => cdot (fun j => pGradTerm p n j (γ z - r2c y₀)) (γ' z) :=
      funext fun n => (hterm_d n z hz).deriv
    rw [hsum_eq] at hhas_der
    have hwn : ‖γ z - r2c y₀‖ ≤ ρ := by
      have := hγ_in z hz; rw [mem_ball,dist_eq_norm] at this; exact this.le
    have hhs_each : ∀ j : Fin d, HasSum (fun n : ℕ => pGradTerm p n j (γ z - r2c y₀) * γ' z j)
        (gC (γ z) j * γ' z j) := fun j => by
      have hsj : Summable (fun n : ℕ => pGradTerm p n j (γ z - r2c y₀)) :=
        (hsumm_1.mul_left ρ⁻¹).of_norm_bounded fun n => by
          have := norm_pGradTerm_le p n j hρ hwn; linarith
      exact hsj.hasSum.mul_right (γ' z j)
    have hhs_cdot : HasSum (fun n : ℕ => cdot (fun j => pGradTerm p n j (γ z - r2c y₀)) (γ' z))
        (cdot (gC (γ z)) (γ' z)) := by
      unfold cdot
      exact hasSum_sum fun j _ => hhs_each j
    have hdeq : deriv (fun ζ => fC (γ ζ)) z = cdot (gC (γ z)) (γ' z) :=
      hhas_der.unique hhs_cdot
    rw [← hdeq]
    exact (hdiff_all.differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have hgC_deriv : ∀ {U : Set ℂ} {γ γ' : ℂ → CV d}, IsOpen U →
      (∀ z ∈ U, γ z ∈ ball (r2c y₀) ρ) →
      (∀ z ∈ U, ∀ i : Fin d, HasDerivAt (fun w => γ w i) (γ' z i) z) →
      ∀ z ∈ U, ∀ i : Fin d, HasDerivAt (fun w => gC (γ w) i) (∑ j : Fin d, hC (γ z) i j * γ' z j) z := by
    intro U γ γ' hU hγ_in hγ_d z hz i
    have hterm_d : ∀ n : ℕ, ∀ w ∈ U,
        HasDerivAt (fun ζ => pGradTerm p n i (γ ζ - r2c y₀))
          (∑ j : Fin d, pHessTerm p n i j (γ w - r2c y₀) * γ' w j) w := fun n w hw =>
      hasDerivAt_pGradTerm_comp p n i (γ := fun ζ => γ ζ - r2c y₀) (γ' := γ')
        fun k => by simpa using (hγ_d w hw k).sub_const (r2c y₀ k)
    have hterm_hol : ∀ n : ℕ, DifferentiableOn ℂ (fun ζ => pGradTerm p n i (γ ζ - r2c y₀)) U := fun n w hw =>
      (hterm_d n w hw).differentiableAt.differentiableWithinAt
    have hs1 : Summable (fun n : ℕ => ρ⁻¹ * ((n : ℝ) * ‖p n‖ * ((d : ℝ) * ρ) ^ n)) :=
      hsumm_1.mul_left ρ⁻¹
    have hbd : ∀ n : ℕ, ∀ w ∈ U,
        ‖pGradTerm p n i (γ w - r2c y₀)‖ ≤ ρ⁻¹ * ((n : ℝ) * ‖p n‖ * ((d : ℝ) * ρ) ^ n) := fun n w hw => by
      have hwn : ‖γ w - r2c y₀‖ ≤ ρ := by
        have := hγ_in w hw; rw [mem_ball,dist_eq_norm] at this; exact this.le
      have := norm_pGradTerm_le p n i hρ hwn; linarith
    have hdiff_all := Complex.differentiableOn_tsum_of_summable_norm hs1 hterm_hol hU hbd
    have hhas_der := Complex.hasSum_deriv_of_summable_norm hs1 hterm_hol hU hbd hz
    have hsum_eq : (fun n : ℕ => deriv (fun ζ => pGradTerm p n i (γ ζ - r2c y₀)) z) =
        fun n : ℕ => ∑ j : Fin d, pHessTerm p n i j (γ z - r2c y₀) * γ' z j :=
      funext fun n => (hterm_d n z hz).deriv
    rw [hsum_eq] at hhas_der
    have hwn : ‖γ z - r2c y₀‖ ≤ ρ := by
      have := hγ_in z hz; rw [mem_ball,dist_eq_norm] at this; exact this.le
    have hhs_each : ∀ j : Fin d, HasSum (fun n : ℕ => pHessTerm p n i j (γ z - r2c y₀) * γ' z j)
        (hC (γ z) i j * γ' z j) := fun j => by
      have hsj : Summable (fun n : ℕ => pHessTerm p n i j (γ z - r2c y₀)) :=
        (hsumm_2.mul_left (ρ ^ 2)⁻¹).of_norm_bounded fun n => by
          have := norm_pHessTerm_le p n i j hρ hwn; linarith
      exact hsj.hasSum.mul_right (γ' z j)
    have hhs_tot := hasSum_sum fun j (_ : j ∈ Finset.univ) => hhs_each j
    have hdeq : deriv (fun ζ => gC (γ ζ) i) z = ∑ j : Fin d, hC (γ z) i j * γ' z j :=
      hhas_der.unique hhs_tot
    rw [← hdeq]
    exact (hdiff_all.differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have hhC_hol : ∀ {U : Set ℂ} {γ : ℂ → CV d}, IsOpen U →
      (∀ z ∈ U, γ z ∈ ball (r2c y₀) ρ) → DifferentiableOn ℂ γ U →
      ∀ i j : Fin d, DifferentiableOn ℂ (fun w => hC (γ w) i j) U := by
    intro U γ hU hγ_in hγ_hol i j
    have hterm_hol : ∀ n : ℕ, DifferentiableOn ℂ (fun ζ => pHessTerm p n i j (γ ζ - r2c y₀)) U := fun n => by
      unfold pHessTerm
      refine DifferentiableOn.fun_sum fun α _ => DifferentiableOn.const_mul ?_ _
      refine DifferentiableOn.fun_sum fun m _ => ?_
      split_ifs
      · refine DifferentiableOn.fun_sum fun l _ => ?_
        split_ifs
        · exact differentiableOn_finset_prod _ fun k _ =>
            (differentiableOn_cv_iff.mp hγ_hol (α k)).sub_const _
        · exact differentiableOn_const 0
      · exact differentiableOn_const 0
    have hs2 : Summable (fun n : ℕ => (ρ ^ 2)⁻¹ * ((n : ℝ) ^ 2 * ‖p n‖ * ((d : ℝ) * ρ) ^ n)) :=
      hsumm_2.mul_left (ρ ^ 2)⁻¹
    have hbd : ∀ n : ℕ, ∀ w ∈ U,
        ‖pHessTerm p n i j (γ w - r2c y₀)‖ ≤ (ρ ^ 2)⁻¹ * ((n : ℝ) ^ 2 * ‖p n‖ * ((d : ℝ) * ρ) ^ n) :=
      fun n w hw => by
        have hwn : ‖γ w - r2c y₀‖ ≤ ρ := by
          have := hγ_in w hw; rw [mem_ball,dist_eq_norm] at this; exact this.le
        have := norm_pHessTerm_le p n i j hρ hwn; linarith
    exact Complex.differentiableOn_tsum_of_summable_norm hs2 hterm_hol hU hbd
  exact ⟨⟨ρ,M,hρ,hM,fC,gC,hC,hreal,hfC_bd,hgC_bd,hhC_bd,hfC_deriv,hgC_deriv,hhC_hol⟩⟩

/-! ## Coordinate-induction identity theorem on complex polydiscs -/

/-- Two functions holomorphic in each coordinate on `ball (r2c y) ρ` that agree on real points agree everywhere. -/
private lemma polydisc_identity {d : ℕ} {y : V d} {ρ : ℝ} (hρ : 0 < ρ)
    {F₁ F₂ : CV d → ℂ}
    (hhol₁ : ∀ (w : CV d) (k : Fin d), w ∈ ball (r2c y) ρ →
      DifferentiableOn ℂ (fun ζ : ℂ => F₁ (Function.update w k ζ)) (ball (y k : ℂ) ρ))
    (hhol₂ : ∀ (w : CV d) (k : Fin d), w ∈ ball (r2c y) ρ →
      DifferentiableOn ℂ (fun ζ : ℂ => F₂ (Function.update w k ζ)) (ball (y k : ℂ) ρ))
    (hreal : ∀ x : V d, r2c x ∈ ball (r2c y) ρ → F₁ (r2c x) = F₂ (r2c x)) :
    ∀ w ∈ ball (r2c y) ρ, F₁ w = F₂ w := by
  have hind : ∀ m : ℕ, ∀ w ∈ ball (r2c y) ρ,
      (∀ k : Fin d, m ≤ k.val → (w k).im = 0) → F₁ w = F₂ w := by
    intro m
    induction m with
    | zero =>
      intro w hw hre
      let x : V d := WithLp.toLp 2 fun k => (w k).re
      have hwx : w = r2c x := by
        funext k; apply Complex.ext
        · rfl
        · simpa [r2c] using hre k (Nat.zero_le _)
      rw [hwx]; exact hreal x (hwx ▸ hw)
    | succ m ih =>
      intro w hw hre
      by_cases hmd : m < d
      · let k₀ : Fin d := ⟨m,hmd⟩
        let g : ℂ → ℂ := fun ζ => F₁ (Function.update w k₀ ζ) - F₂ (Function.update w k₀ ζ)
        have hgd : DifferentiableOn ℂ g (ball (y k₀ : ℂ) ρ) :=
          (hhol₁ w k₀ hw).sub (hhol₂ w k₀ hw)
        have hgan : AnalyticOnNhd ℂ g (ball (y k₀ : ℂ) ρ) := hgd.analyticOnNhd isOpen_ball
        have hzero_real : ∀ t : ℝ, |t - y k₀| < ρ → g (t : ℂ) = 0 := fun t ht => by
          let w' : CV d := Function.update w k₀ (t : ℂ)
          have hw' : w' ∈ ball (r2c y) ρ := by
            rw [mem_ball,dist_eq_norm,pi_norm_lt_iff hρ]
            intro j
            by_cases hj : j = k₀
            · subst hj
              simp only [w',Pi.sub_apply,Function.update_self,r2c,← Complex.ofReal_sub,
                Complex.norm_real,Real.norm_eq_abs]
              exact ht
            · simp only [w',Pi.sub_apply,Function.update_of_ne hj]
              rw [mem_ball,dist_eq_norm,pi_norm_lt_iff hρ] at hw
              exact hw j
          have hre' : ∀ k : Fin d, m ≤ k.val → (w' k).im = 0 := fun k hk => by
            by_cases hkeq : k = k₀
            · subst hkeq; simp [w']
            · have hlt : m + 1 ≤ k.val := by
                have hne : k.val ≠ m := fun h => hkeq (Fin.ext h)
                omega
              simpa [w',Function.update_of_ne hkeq] using hre k hlt
          exact sub_eq_zero.mpr (ih w' hw' hre')
        have hfreq : ∃ᶠ ζ in 𝓝[≠] (y k₀ : ℂ), g ζ = 0 := by
          rw [Filter.frequently_iff]
          intro U hU
          obtain ⟨ε,hε,hball⟩ := Metric.mem_nhdsWithin_iff.mp hU
          let δ : ℝ := min (ε / 2) (ρ / 2)
          have hδ : 0 < δ := lt_min (by linarith) (by linarith)
          refine ⟨((y k₀ + δ : ℝ) : ℂ),hball ⟨?_,?_⟩,?_⟩
          · rw [mem_ball,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
              add_sub_cancel_left,abs_of_pos hδ]
            exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
          · intro heq
            have := congrArg Complex.re heq
            simp only [Complex.ofReal_re] at this; linarith
          · apply hzero_real (y k₀ + δ)
            rw [add_sub_cancel_left,abs_of_pos hδ]
            exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
        have hpre : IsPreconnected (ball (y k₀ : ℂ) ρ) := (convex_ball (y k₀ : ℂ) ρ).isPreconnected
        have hwk₀ : w k₀ ∈ ball (y k₀ : ℂ) ρ := by
          rw [mem_ball,dist_eq_norm,pi_norm_lt_iff hρ] at hw
          simpa [mem_ball,dist_eq_norm,r2c] using hw k₀
        have hz0 := hgan.eqOn_zero_of_preconnected_of_frequently_eq_zero hpre
          (mem_ball_self hρ) hfreq hwk₀
        simpa [g,Function.update_eq_self] using sub_eq_zero.mp hz0
      · exact ih w hw fun k hk => hre k (by omega)
  intro w hw
  exact hind d w hw fun k hk => (not_lt.mpr hk k.isLt).elim

/-! ## Global complex boundary extension on a uniform tubular neighborhood of `frontier Ω` -/

/-- Uniform global complex extension of `sd Ω`, `gradient (sd Ω)`, `normal Ω`, and `D gradient (sd Ω)` near `frontier Ω`. -/
structure ComplexBoundaryData (d : ℕ) (Ω : Set (V d)) where
  δ_c : ℝ
  M_c : ℝ
  hδ_c : 0 < δ_c
  hM_c : 1 ≤ M_c
  rC : CV d → ℂ
  gC : CV d → CV d
  nC : CV d → CV d
  hC : CV d → Fin d → Fin d → ℂ
  real_rC : ∀ x : V d, (∃ y ∈ frontier Ω, ‖x - y‖ < δ_c) → rC (r2c x) = (sd Ω x : ℂ)
  real_gC : ∀ x : V d, (∃ y ∈ frontier Ω, ‖x - y‖ < δ_c) → gC (r2c x) = r2c (gradient (sd Ω) x)
  real_nC : ∀ y ∈ frontier Ω, nC (r2c y) = r2c (normal Ω y)
  real_hC : ∀ y ∈ frontier Ω, ∀ i j : Fin d,
    hC (r2c y) i j = (fderiv ℝ (gradient (sd Ω)) y (axis j) i : ℂ)
  rC_bd : ∀ y ∈ frontier Ω, ∀ w ∈ ball (r2c y) δ_c, ‖rC w‖ ≤ M_c
  gC_bd : ∀ y ∈ frontier Ω, ∀ w ∈ ball (r2c y) δ_c, ‖gC w‖ ≤ M_c
  nC_bd : ∀ y ∈ frontier Ω, ∀ w ∈ ball (r2c y) δ_c, ‖nC w‖ ≤ M_c
  hC_bd : ∀ y ∈ frontier Ω, ∀ w ∈ ball (r2c y) δ_c, ∀ i j, ‖hC w i j‖ ≤ M_c
  rC_lip : ∀ y ∈ frontier Ω, ∀ w₁ ∈ ball (r2c y) δ_c, ∀ w₂ ∈ ball (r2c y) δ_c,
    ‖rC w₁ - rC w₂‖ ≤ M_c * ‖w₁ - w₂‖
  gC_lip : ∀ y ∈ frontier Ω, ∀ w₁ ∈ ball (r2c y) δ_c, ∀ w₂ ∈ ball (r2c y) δ_c,
    ‖gC w₁ - gC w₂‖ ≤ M_c * ‖w₁ - w₂‖
  nC_lip : ∀ y ∈ frontier Ω, ∀ w₁ ∈ ball (r2c y) δ_c, ∀ w₂ ∈ ball (r2c y) δ_c,
    ‖nC w₁ - nC w₂‖ ≤ M_c * ‖w₁ - w₂‖
  hC_lip : ∀ y ∈ frontier Ω, ∀ w₁ ∈ ball (r2c y) δ_c, ∀ w₂ ∈ ball (r2c y) δ_c, ∀ i j,
    ‖hC w₁ i j - hC w₂ i j‖ ≤ M_c * ‖w₁ - w₂‖
  rC_deriv : ∀ {U : Set ℂ} {γ γ' : ℂ → CV d}, IsOpen U →
    (∀ z ∈ U, ∃ y ∈ frontier Ω, γ z ∈ ball (r2c y) δ_c) →
    (∀ z ∈ U, ∀ i : Fin d, HasDerivAt (fun w => γ w i) (γ' z i) z) →
    ∀ z ∈ U, HasDerivAt (fun w => rC (γ w)) (cdot (gC (γ z)) (γ' z)) z
  gC_deriv : ∀ {U : Set ℂ} {γ γ' : ℂ → CV d}, IsOpen U →
    (∀ z ∈ U, ∃ y ∈ frontier Ω, γ z ∈ ball (r2c y) δ_c) →
    (∀ z ∈ U, ∀ i : Fin d, HasDerivAt (fun w => γ w i) (γ' z i) z) →
    ∀ z ∈ U, ∀ i : Fin d, HasDerivAt (fun w => gC (γ w) i) (∑ j : Fin d, hC (γ z) i j * γ' z j) z
  nC_hol : ∀ {U : Set ℂ} {γ : ℂ → CV d}, IsOpen U →
    (∀ z ∈ U, ∃ y ∈ frontier Ω, γ z ∈ ball (r2c y) δ_c) →
    DifferentiableOn ℂ γ U → DifferentiableOn ℂ (fun w => nC (γ w)) U
  nC_eq : ∀ w : CV d, nC w = -((csqrt (cdot (gC w) (gC w)))⁻¹ • gC w)
  gC_sq_ball : ∀ y ∈ frontier Ω, ∀ w ∈ ball (r2c y) δ_c, cdot (gC w) (gC w) ∈ ball (1 : ℂ) (1 / 2)

/-- Helper: Cauchy Lipschitz bound on `ball (r2c y) (r / 2)` for a function holomorphic on `ball (r2c y) r`. -/
private lemma cauchy_lipschitz_polydisc {d : ℕ} {y : V d} {r B : ℝ} (hr : 0 < r) (_hB : 0 ≤ B)
    {F : CV d → ℂ}
    (hhol : ∀ {U : Set ℂ} {γ : ℂ → CV d}, IsOpen U →
      (∀ z ∈ U, γ z ∈ ball (r2c y) r) → DifferentiableOn ℂ γ U →
      DifferentiableOn ℂ (fun z => F (γ z)) U)
    (hbd : ∀ w ∈ ball (r2c y) r, ‖F w‖ ≤ B) :
    ∀ w₁ ∈ ball (r2c y) (r / 2), ∀ w₂ ∈ ball (r2c y) (r / 2),
      ‖F w₁ - F w₂‖ ≤ (4 * B / r) * ‖w₁ - w₂‖ := by
  intro w₁ hw₁ w₂ hw₂
  by_cases heq : w₁ = w₂
  · subst heq; simp
  let v : CV d := w₂ - w₁
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm heq))
  let L : ℝ := ‖v‖
  let γ : ℂ → CV d := fun z => w₁ + z • v
  have hrad : ∀ t ∈ Icc (0 : ℝ) 1, closedBall (t : ℂ) (r / (4 * L)) ⊆
      {z : ℂ | γ z ∈ ball (r2c y) r} := by
    intro t ht z hz
    rw [mem_closedBall,dist_eq_norm] at hz
    have hmid : γ (t : ℂ) ∈ ball (r2c y) (r / 2) := by
      have hconv := convex_ball (r2c y) (r / 2)
      have hcomb : γ (t : ℂ) = (1 - t) • w₁ + t • w₂ := by
        funext i; simp only [γ,v,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,Complex.real_smul,smul_eq_mul]
        push_cast; ring
      rw [hcomb]
      exact hconv hw₁ hw₂ (sub_nonneg.mpr ht.2) ht.1 (by ring)
    change γ z ∈ ball (r2c y) r
    rw [mem_ball,dist_eq_norm] at hmid ⊢
    have hsub : γ z - r2c y = (γ (t : ℂ) - r2c y) + (z - (t : ℂ)) • v := by
      funext i; simp only [γ,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; ring
    rw [hsub]
    calc ‖(γ (t : ℂ) - r2c y) + (z - (t : ℂ)) • v‖
        ≤ ‖γ (t : ℂ) - r2c y‖ + ‖(z - (t : ℂ)) • v‖ := norm_add_le _ _
      _ = ‖γ (t : ℂ) - r2c y‖ + ‖z - (t : ℂ)‖ * L := by rw [norm_smul]
      _ < r / 2 + (r / (4 * L)) * L := add_lt_add_of_lt_of_le hmid (mul_le_mul_of_nonneg_right hz hv_pos.le)
      _ = 3 * r / 4 := by
          have hLne : L ≠ 0 := hv_pos.ne'
          field_simp [hLne]; ring
      _ < r := by linarith
  let U : Set ℂ := {z : ℂ | γ z ∈ ball (r2c y) r}
  have hU_open : IsOpen U :=
    isOpen_ball.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have hγ_hol : DifferentiableOn ℂ γ U := by
    rw [differentiableOn_cv_iff]
    intro i; exact (differentiableOn_const _).add (differentiableOn_id.mul_const _)
  have hFγ_hol : DifferentiableOn ℂ (fun z => F (γ z)) U := hhol hU_open (fun _ hz => hz) hγ_hol
  have hderiv_le : ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv (fun s : ℝ => F (γ (s : ℂ))) t‖ ≤ (4 * B / r) * L := by
    intro t ht
    have hcb : closedBall (t : ℂ) (r / (4 * L)) ⊆ U := hrad t ht
    have hdiff_c : DiffContOnCl ℂ (fun z => F (γ z)) (ball (t : ℂ) (r / (4 * L))) := by
      have h1 := hFγ_hol.mono hcb
      exact ⟨h1.mono ball_subset_closedBall,
        (closure_ball (t : ℂ) (by positivity : r / (4 * L) ≠ 0)).symm ▸ h1.continuousOn⟩
    have hsph : ∀ z ∈ sphere (t : ℂ) (r / (4 * L)), ‖F (γ z)‖ ≤ B := fun z hz =>
      hbd (γ z) (hcb (sphere_subset_closedBall hz))
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 1
      (by positivity : 0 < r / (4 * L)) hdiff_c hsph
    have hd_at : DifferentiableAt ℂ (fun z => F (γ z)) (t : ℂ) :=
      hFγ_hol.differentiableAt (hU_open.mem_nhds (hcb (mem_closedBall_self (by positivity))))
    have hcomp : HasDerivAt (fun s : ℝ => F (γ (s : ℂ))) (deriv (fun z => F (γ z)) (t : ℂ)) t :=
      hd_at.hasDerivAt.comp_ofReal
    rw [hcomp.deriv]
    simp only [iteratedDeriv_one,Nat.factorial_one,Nat.cast_one,one_mul,pow_one] at hcauchy
    refine hcauchy.trans_eq ?_
    field_simp [hr.ne',hv_pos.ne']
  have hdiff_real : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s : ℝ => F (γ (s : ℂ))) (deriv (fun s : ℝ => F (γ (s : ℂ))) t) (Icc 0 1) t :=
    fun t ht => by
      have hd_at : DifferentiableAt ℂ (fun z => F (γ z)) (t : ℂ) :=
        hFγ_hol.differentiableAt (hU_open.mem_nhds (hrad t ht (mem_closedBall_self (by positivity))))
      exact hd_at.hasDerivAt.comp_ofReal.differentiableAt.hasDerivAt.hasDerivWithinAt
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hdiff_real hderiv_le (convex_Icc 0 1)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have h1 : γ (1 : ℂ) = w₂ := by funext i; simp [γ,v]
  have h0 : γ (0 : ℂ) = w₁ := by funext i; simp [γ]
  rw [Complex.ofReal_one,Complex.ofReal_zero,h1,h0,norm_sub_rev] at hmvt
  simpa [L,v,norm_sub_rev] using hmvt

/-- Existence of a global uniform complex boundary extension for every real-analytic `Domain Ω`. -/
theorem exists_complex_boundary_data {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    (hana : ∀ y ∈ frontier Ω, AnalyticAt ℝ (sd Ω) y) :
    Nonempty (ComplexBoundaryData d Ω) := by
  have hd1 : 1 ≤ d := by have := hΩ.1; omega
  have hcomp : IsCompact (frontier Ω) :=
    hΩ.2.2.2.1.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  let ext : (y : frontier Ω) → LocalComplexExt d (sd Ω) y.1 := fun y =>
    Classical.choice (exists_local_complex_ext hd1 (hana y.1 y.2))
  have hsqd : (1 : ℝ) ≤ Real.sqrt d := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    have := Real.sqrt_le_sqrt this; simpa using this
  -- Choose patch radius `r_p y = (ext y).ρ / (16 * √d)` so that any real point in `ball y (8 * r_p)` stays in `ball y (ext y).ρ`
  let rp : frontier Ω → ℝ := fun y => (ext y).ρ / (16 * Real.sqrt d)
  have hrp : ∀ y : frontier Ω, 0 < rp y := fun y => by dsimp only [rp]; have := (ext y).hρ; positivity
  obtain ⟨F,hFcov⟩ := hcomp.elim_finite_subcover (fun y : frontier Ω => ball y.1 (rp y))
    (fun _ => isOpen_ball) (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,mem_ball_self (hrp ⟨y,hy⟩)⟩)
  have hfr_ne : (frontier Ω).Nonempty := by
    obtain ⟨x,hx⟩ := hΩ.2.1
    obtain ⟨p,hp⟩ := Collar.exterior_nonempty hΩ
    let γ : ℝ → V d := fun t => x + t • (p - x)
    have h0 : 0 < sd Ω (γ 0) := by simpa [γ] using (sd_positive hΩ.2.2.1 ⟨p,hp⟩).mpr hx
    have h1 : sd Ω (γ 1) ≤ 0 := by
      simp only [γ,one_smul,add_sub_cancel]; unfold sd
      rw [infDist_zero_of_mem hp,zero_sub]; exact neg_nonpos.mpr infDist_nonneg
    have hcont : Continuous (fun t : ℝ => sd Ω (γ t)) :=
      (Collar.sd_cont Ω).comp (continuous_const.add (continuous_id.smul continuous_const))
    obtain ⟨t,_,ht0⟩ := intermediate_value_Icc' zero_le_one hcont.continuousOn ⟨h1,h0.le⟩
    exact ⟨γ t,(sd_eq_zero_iff hΩ).mp ht0⟩
  have hFne : F.Nonempty := by
    obtain ⟨y,hy⟩ := hfr_ne
    obtain ⟨p,hpF,_⟩ := mem_iUnion₂.mp (hFcov hy)
    exact ⟨p,hpF⟩
  let δ₀ : ℝ := F.inf' hFne rp
  have hδ₀ : 0 < δ₀ := (Finset.lt_inf'_iff hFne).mpr fun p _ => hrp p
  let M₀ : ℝ := F.sup' hFne fun p => (ext p).M
  have hM₀ : 1 ≤ M₀ := by
    obtain ⟨p,hpF⟩ := hFne
    exact (ext p).hM.trans (Finset.le_sup' (fun q => (ext q).M) hpF)
  -- Check that for EVERY `y ∈ frontier Ω` and ANY `p ∈ F` with `y ∈ ball p.1 (2 * rp p)`:
  -- `ball (r2c y) (2 * δ₀) ⊆ ball (r2c p.1) ((ext p).ρ / 2)` AND real points in `ball (r2c y) (2 * δ₀)` stay inside `ball p.1 (ext p).ρ`
  have hpatch_in : ∀ {y : V d} {p : frontier Ω}, p ∈ F → ‖y - p.1‖ < 2 * rp p →
      ∀ w ∈ ball (r2c y) (2 * δ₀), w ∈ ball (r2c p.1) ((ext p).ρ / 2) := by
    intro y p hpF hyp w hw
    have hδp : δ₀ ≤ rp p := Finset.inf'_le rp hpF
    rw [mem_ball,dist_eq_norm] at hw ⊢
    have htri : ‖w - r2c p.1‖ ≤ ‖w - r2c y‖ + ‖r2c y - r2c p.1‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (w - r2c y) (r2c y - r2c p.1)
    have hr2 : ‖r2c y - r2c p.1‖ ≤ ‖y - p.1‖ := by rw [← r2c_sub]; exact norm_r2c_le _
    have h4 : 4 * rp p ≤ (ext p).ρ / 2 := by
      dsimp only [rp]
      have h1 : 4 * ((ext p).ρ / (16 * Real.sqrt d)) = (ext p).ρ / (4 * Real.sqrt d) := by ring
      rw [h1]
      exact div_le_div_of_nonneg_left (ext p).hρ.le (by norm_num) (by linarith)
    linarith
  have hpatch_real : ∀ {y : V d} {p : frontier Ω}, p ∈ F → ‖y - p.1‖ < 2 * rp p →
      ∀ x : V d, r2c x ∈ ball (r2c y) (2 * δ₀) → ‖x - p.1‖ < (ext p).ρ := by
    intro y p hpF hyp x hx
    have hδp : δ₀ ≤ rp p := Finset.inf'_le rp hpF
    have h1 : ‖x - y‖ ≤ Real.sqrt d * ‖r2c x - r2c y‖ := by
      rw [← r2c_sub]; exact norm_le_sqrt_mul_norm_r2c (x - y)
    have h2 : ‖r2c x - r2c y‖ < 2 * δ₀ := by simpa [mem_ball,dist_eq_norm] using hx
    have h3 : ‖x - p.1‖ ≤ ‖x - y‖ + ‖y - p.1‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (x - y) (y - p.1)
    have h4 : Real.sqrt d * (2 * rp p) + 2 * rp p < (ext p).ρ := by
      dsimp only [rp]
      have hne : Real.sqrt d ≠ 0 := by linarith
      have hmul : Real.sqrt d * (2 * ((ext p).ρ / (16 * Real.sqrt d))) = (ext p).ρ / 8 := by
        field_simp [hne]; ring
      have h2r : 2 * ((ext p).ρ / (16 * Real.sqrt d)) ≤ (ext p).ρ / 8 := by
        have : 2 * ((ext p).ρ / (16 * Real.sqrt d)) = (ext p).ρ / (8 * Real.sqrt d) := by ring
        rw [this]
        exact div_le_div_of_nonneg_left (ext p).hρ.le (by norm_num) (by linarith)
      linarith [(ext p).hρ]
    have h5 : Real.sqrt d * ‖r2c x - r2c y‖ < Real.sqrt d * (2 * rp p) :=
      mul_lt_mul_of_pos_left (lt_of_lt_of_le h2 (by linarith)) (by linarith)
    linarith
  -- Gluing: ANY two patches `p, q ∈ F` covering `y` within `2 * rp` agree identically on `ball (r2c y) (2 * δ₀)`!
  have hglue_f : ∀ {y : V d} {p q : frontier Ω}, p ∈ F → q ∈ F →
      ‖y - p.1‖ < 2 * rp p → ‖y - q.1‖ < 2 * rp q →
      ∀ w ∈ ball (r2c y) (2 * δ₀), (ext p).fC w = (ext q).fC w := by
    intro y p q hpF hqF hyp hyq
    refine polydisc_identity (by linarith : 0 < 2 * δ₀) ?_ ?_ ?_
    · intro w k hw
      have hmem : ∀ ζ ∈ ball (y k : ℂ) (2 * δ₀), Function.update w k ζ ∈ ball (r2c p.1) ((ext p).ρ) :=
        fun ζ hζ => by
          have hw' : Function.update w k ζ ∈ ball (r2c y) (2 * δ₀) := by
            rw [mem_ball,dist_eq_norm,pi_norm_lt_iff (by linarith)] at hw ⊢
            intro j; by_cases hj : j = k
            · subst hj; simpa [r2c,mem_ball,dist_eq_norm] using hζ
            · simpa [Function.update_of_ne hj] using hw j
          exact ball_subset_ball (by linarith [(ext p).hρ]) (hpatch_in hpF hyp _ hw')
      intro ζ hζ
      have hd_upd : ∀ ζ' ∈ ball (y k : ℂ) (2 * δ₀), ∀ i : Fin d,
          HasDerivAt (fun z => Function.update w k z i) (if i = k then 1 else 0) ζ' := fun ζ' _ i => by
        by_cases hi : i = k
        · subst hi; simpa using hasDerivAt_id' ζ'
        · simpa [Function.update_of_ne hi,hi] using hasDerivAt_const ζ' (w i)
      exact ((ext p).fC_deriv isOpen_ball hmem hd_upd ζ hζ).differentiableAt.differentiableWithinAt
    · intro w k hw
      have hmem : ∀ ζ ∈ ball (y k : ℂ) (2 * δ₀), Function.update w k ζ ∈ ball (r2c q.1) ((ext q).ρ) :=
        fun ζ hζ => by
          have hw' : Function.update w k ζ ∈ ball (r2c y) (2 * δ₀) := by
            rw [mem_ball,dist_eq_norm,pi_norm_lt_iff (by linarith)] at hw ⊢
            intro j; by_cases hj : j = k
            · subst hj; simpa [r2c,mem_ball,dist_eq_norm] using hζ
            · simpa [Function.update_of_ne hj] using hw j
          exact ball_subset_ball (by linarith [(ext q).hρ]) (hpatch_in hqF hyq _ hw')
      intro ζ hζ
      have hd_upd : ∀ ζ' ∈ ball (y k : ℂ) (2 * δ₀), ∀ i : Fin d,
          HasDerivAt (fun z => Function.update w k z i) (if i = k then 1 else 0) ζ' := fun ζ' _ i => by
        by_cases hi : i = k
        · subst hi; simpa using hasDerivAt_id' ζ'
        · simpa [Function.update_of_ne hi,hi] using hasDerivAt_const ζ' (w i)
      exact ((ext q).fC_deriv isOpen_ball hmem hd_upd ζ hζ).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(ext p).real_eq x (hpatch_real hpF hyp x hx),(ext q).real_eq x (hpatch_real hqF hyq x hx)]
  have hglue_g : ∀ {y : V d} {p q : frontier Ω}, p ∈ F → q ∈ F →
      ‖y - p.1‖ < 2 * rp p → ‖y - q.1‖ < 2 * rp q →
      ∀ w ∈ ball (r2c y) (2 * δ₀), (ext p).gC w = (ext q).gC w := by
    intro y p q hpF hqF hyp hyq w hw
    funext k
    have hupd_mem : ∀ ζ ∈ ball (y k : ℂ) (2 * δ₀), Function.update w k ζ ∈ ball (r2c y) (2 * δ₀) :=
      fun ζ hζ => by
        rw [mem_ball,dist_eq_norm,pi_norm_lt_iff (by linarith)] at hw ⊢
        intro j; by_cases hj : j = k
        · subst hj; simpa [r2c,mem_ball,dist_eq_norm] using hζ
        · simpa [Function.update_of_ne hj] using hw j
    have hwk : w k ∈ ball (y k : ℂ) (2 * δ₀) := by
      rw [mem_ball,dist_eq_norm,pi_norm_lt_iff (by linarith)] at hw
      simpa [mem_ball,dist_eq_norm,r2c] using hw k
    have hcongr : (fun ζ => (ext p).fC (Function.update w k ζ)) =ᶠ[𝓝 (w k)]
        fun ζ => (ext q).fC (Function.update w k ζ) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hwk) fun ζ hζ =>
        hglue_f hpF hqF hyp hyq _ (hupd_mem ζ hζ)
    have hd_upd : ∀ ζ ∈ ball (y k : ℂ) (2 * δ₀), ∀ i : Fin d,
        HasDerivAt (fun z => Function.update w k z i) (if i = k then 1 else 0) ζ := fun ζ _ i => by
      by_cases hi : i = k
      · subst hi; simpa using hasDerivAt_id' ζ
      · simpa [Function.update_of_ne hi,hi] using hasDerivAt_const ζ (w i)
    have hdp := (ext p).fC_deriv isOpen_ball
      (fun ζ hζ => ball_subset_ball (by linarith [(ext p).hρ]) (hpatch_in hpF hyp _ (hupd_mem ζ hζ)))
      hd_upd (w k) hwk
    have hdq := (ext q).fC_deriv isOpen_ball
      (fun ζ hζ => ball_subset_ball (by linarith [(ext q).hρ]) (hpatch_in hqF hyq _ (hupd_mem ζ hζ)))
      hd_upd (w k) hwk
    have hcdot_eq : ∀ g : CV d, cdot g (fun i => if i = k then 1 else 0) = g k := fun g => by
      unfold cdot
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hi; simp [hi]
      · intro h; exact (h (Finset.mem_univ k)).elim
    simp only [Function.update_eq_self,hcdot_eq] at hdp hdq
    rw [← hdp.deriv,← hdq.deriv,hcongr.deriv_eq]
  have hglue_h : ∀ {y : V d} {p q : frontier Ω}, p ∈ F → q ∈ F →
      ‖y - p.1‖ < 2 * rp p → ‖y - q.1‖ < 2 * rp q →
      ∀ w ∈ ball (r2c y) (2 * δ₀), ∀ i j, (ext p).hC w i j = (ext q).hC w i j := by
    intro y p q hpF hqF hyp hyq w hw i k
    have hupd_mem : ∀ ζ ∈ ball (y k : ℂ) (2 * δ₀), Function.update w k ζ ∈ ball (r2c y) (2 * δ₀) :=
      fun ζ hζ => by
        rw [mem_ball,dist_eq_norm,pi_norm_lt_iff (by linarith)] at hw ⊢
        intro j; by_cases hj : j = k
        · subst hj; simpa [r2c,mem_ball,dist_eq_norm] using hζ
        · simpa [Function.update_of_ne hj] using hw j
    have hwk : w k ∈ ball (y k : ℂ) (2 * δ₀) := by
      rw [mem_ball,dist_eq_norm,pi_norm_lt_iff (by linarith)] at hw
      simpa [mem_ball,dist_eq_norm,r2c] using hw k
    have hcongr : (fun ζ => (ext p).gC (Function.update w k ζ) i) =ᶠ[𝓝 (w k)]
        fun ζ => (ext q).gC (Function.update w k ζ) i :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hwk) fun ζ hζ =>
        congrFun (hglue_g hpF hqF hyp hyq _ (hupd_mem ζ hζ)) i
    have hd_upd : ∀ ζ ∈ ball (y k : ℂ) (2 * δ₀), ∀ j : Fin d,
        HasDerivAt (fun z => Function.update w k z j) (if j = k then 1 else 0) ζ := fun ζ _ j => by
      by_cases hj : j = k
      · subst hj; simpa using hasDerivAt_id' ζ
      · simpa [Function.update_of_ne hj,hj] using hasDerivAt_const ζ (w j)
    have hdp := (ext p).gC_deriv isOpen_ball
      (fun ζ hζ => ball_subset_ball (by linarith [(ext p).hρ]) (hpatch_in hpF hyp _ (hupd_mem ζ hζ)))
      hd_upd (w k) hwk i
    have hdq := (ext q).gC_deriv isOpen_ball
      (fun ζ hζ => ball_subset_ball (by linarith [(ext q).hρ]) (hpatch_in hqF hyq _ (hupd_mem ζ hζ)))
      hd_upd (w k) hwk i
    have hsum_eq : ∀ f : Fin d → ℂ, (∑ j : Fin d, f j * (if j = k then (1 : ℂ) else 0)) = f k := fun f => by
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact (h (Finset.mem_univ k)).elim
    simp only [Function.update_eq_self,hsum_eq] at hdp hdq
    rw [← hdp.deriv,← hdq.deriv,hcongr.deriv_eq]
  -- Shrink tubular radius to `δ₁ := δ₀ / (4 * √d)` so overlapping balls satisfy `‖y - y'‖ < δ₀ / 2 ≤ rp q / 2`!
  let δ₁ : ℝ := δ₀ / (4 * Real.sqrt d)
  have hδ₁ : 0 < δ₁ := by dsimp only [δ₁]; positivity
  have hδ₁_le : δ₁ ≤ δ₀ / 4 := by
    dsimp only [δ₁]
    exact div_le_div_of_nonneg_left hδ₀.le (by norm_num) (by linarith)
  let U₀ : Set (CV d) := ⋃ y ∈ frontier Ω, ball (r2c y) δ₁
  have hpick : ∀ w : CV d, w ∈ U₀ → ∃ p : frontier Ω, p ∈ F ∧ ∃ y ∈ frontier Ω,
      w ∈ ball (r2c y) δ₁ ∧ ‖y - p.1‖ < rp p := fun w hw => by
    obtain ⟨y,hy,hwy⟩ := mem_iUnion₂.mp hw
    obtain ⟨p,hpF,hyp⟩ := mem_iUnion₂.mp (hFcov hy)
    exact ⟨p,hpF,y,hy,hwy,by simpa [mem_ball,dist_eq_norm] using hyp⟩
  let rC : CV d → ℂ := fun w => if h : w ∈ U₀ then (ext (hpick w h).choose).fC w else 0
  let gC : CV d → CV d := fun w => if h : w ∈ U₀ then (ext (hpick w h).choose).gC w else 0
  let hC : CV d → Fin d → Fin d → ℂ := fun w i j =>
    if h : w ∈ U₀ then (ext (hpick w h).choose).hC w i j else 0
  have hmatch_patch : ∀ {y : V d} {p : frontier Ω}, y ∈ frontier Ω → p ∈ F → ‖y - p.1‖ < rp p →
      ∀ w ∈ ball (r2c y) δ₁,
        rC w = (ext p).fC w ∧ gC w = (ext p).gC w ∧ ∀ i j, hC w i j = (ext p).hC w i j := by
    intro y p hy hpF hyp w hw
    have hwU : w ∈ U₀ := mem_iUnion₂.mpr ⟨y,hy,hw⟩
    have hsp := (hpick w hwU).choose_spec
    let q := (hpick w hwU).choose
    obtain ⟨hqF,y',hy',hwy',hy'q⟩ := hsp
    have hdist_yy' : ‖y - y'‖ < δ₀ / 2 := by
      have h1 : ‖r2c y - r2c y'‖ < 2 * δ₁ := by
        have h1' : ‖w - r2c y‖ < δ₁ := by simpa [mem_ball,dist_eq_norm] using hw
        have h2' : ‖w - r2c y'‖ < δ₁ := by simpa [mem_ball,dist_eq_norm] using hwy'
        have htri : ‖r2c y - r2c y'‖ ≤ ‖w - r2c y‖ + ‖w - r2c y'‖ := by
          have : r2c y - r2c y' = (w - r2c y') - (w - r2c y) := by abel
          rw [this]; exact (norm_sub_le _ _).trans_eq (add_comm _ _)
        linarith
      rw [← r2c_sub] at h1
      have hmul : Real.sqrt d * (2 * δ₁) = δ₀ / 2 := by
        dsimp only [δ₁]; field_simp [show Real.sqrt d ≠ 0 by linarith]; ring
      calc ‖y - y'‖ ≤ Real.sqrt d * ‖r2c (y - y')‖ := norm_le_sqrt_mul_norm_r2c _
        _ < Real.sqrt d * (2 * δ₁) := mul_lt_mul_of_pos_left h1 (by linarith)
        _ = δ₀ / 2 := hmul
    have hyq : ‖y - q.1‖ < 2 * rp q := by
      have hδq : δ₀ ≤ rp q := Finset.inf'_le rp hqF
      have htri : ‖y - q.1‖ ≤ ‖y - y'‖ + ‖y' - q.1‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (y - y') (y' - q.1)
      linarith
    have hw2 : w ∈ ball (r2c y) (2 * δ₀) := ball_subset_ball (by linarith) hw
    have hr_eq : rC w = (ext q).fC w := by dsimp only [rC]; split_ifs; rfl
    have hg_eq : gC w = (ext q).gC w := by dsimp only [gC]; split_ifs; rfl
    have hh_eq : ∀ i j, hC w i j = (ext q).hC w i j := fun i j => by dsimp only [hC]; split_ifs; rfl
    refine ⟨hr_eq.trans (hglue_f hqF hpF hyq (by linarith [hrp p]) w hw2),
      hg_eq.trans (hglue_g hqF hpF hyq (by linarith [hrp p]) w hw2),
      fun i j => (hh_eq i j).trans (hglue_h hqF hpF hyq (by linarith [hrp p]) w hw2 i j)⟩
  -- Basic uniform bounds and Lipschitz bounds on `ball (r2c y) (δ₁ / 2)`
  have hlip_const : ∃ L₀ : ℝ, 1 ≤ L₀ ∧
      ∀ y ∈ frontier Ω, ∀ w₁ ∈ ball (r2c y) (δ₁ / 2), ∀ w₂ ∈ ball (r2c y) (δ₁ / 2),
        ‖rC w₁ - rC w₂‖ ≤ L₀ * ‖w₁ - w₂‖ ∧
        ‖gC w₁ - gC w₂‖ ≤ L₀ * ‖w₁ - w₂‖ ∧
        ∀ i j, ‖hC w₁ i j - hC w₂ i j‖ ≤ L₀ * ‖w₁ - w₂‖ := by
    let L₀ : ℝ := max 1 (4 * M₀ / δ₁)
    refine ⟨L₀,le_max_left _ _,fun y hy w₁ hw₁ w₂ hw₂ => ?_⟩
    obtain ⟨p,hpF,hyp⟩ := mem_iUnion₂.mp (hFcov hy)
    have hyp' : ‖y - p.1‖ < rp p := by simpa [mem_ball,dist_eq_norm] using hyp
    have hMp : (ext p).M ≤ M₀ := Finset.le_sup' (fun q => (ext q).M) hpF
    have hsub : ball (r2c y) δ₁ ⊆ ball (r2c p.1) ((ext p).ρ) := fun w hw =>
      ball_subset_ball (by linarith [(ext p).hρ]) (hpatch_in hpF (by linarith [hrp p]) w (ball_subset_ball (by linarith) hw))
    have hM_le : 4 * (ext p).M / δ₁ ≤ L₀ :=
      (div_le_div_of_nonneg_right (by linarith) hδ₁.le).trans (le_max_right _ _)
    have hr_lip : ‖rC w₁ - rC w₂‖ ≤ L₀ * ‖w₁ - w₂‖ := by
      have hm1 := (hmatch_patch hy hpF hyp' w₁ (ball_subset_ball (by linarith) hw₁)).1
      have hm2 := (hmatch_patch hy hpF hyp' w₂ (ball_subset_ball (by linarith) hw₂)).1
      rw [hm1,hm2]
      refine (cauchy_lipschitz_polydisc hδ₁ (by linarith [(ext p).hM]) (F := (ext p).fC)
        (fun {U} {γ} hU hγ_in hγ_hol => fun z hz => by
          have hd_i : ∀ w ∈ U, ∀ i : Fin d, HasDerivAt (fun ζ => γ ζ i) (deriv (fun ζ => γ ζ i) w) w :=
            fun w hw i => ((differentiableOn_cv_iff.mp hγ_hol i).differentiableAt (hU.mem_nhds hw)).hasDerivAt
          exact ((ext p).fC_deriv hU (fun w hw => hsub (hγ_in w hw)) hd_i z hz).differentiableAt.differentiableWithinAt)
        (fun w hw => (ext p).fC_bd w (hsub hw)) w₁ hw₁ w₂ hw₂).trans ?_
      exact mul_le_mul_of_nonneg_right hM_le (norm_nonneg _)
    have hg_lip : ‖gC w₁ - gC w₂‖ ≤ L₀ * ‖w₁ - w₂‖ := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      have hm1 := congrFun (hmatch_patch hy hpF hyp' w₁ (ball_subset_ball (by linarith) hw₁)).2.1 i
      have hm2 := congrFun (hmatch_patch hy hpF hyp' w₂ (ball_subset_ball (by linarith) hw₂)).2.1 i
      simp only [Pi.sub_apply]
      rw [hm1,hm2]
      refine (cauchy_lipschitz_polydisc hδ₁ (by linarith [(ext p).hM]) (F := fun w => (ext p).gC w i)
        (fun {U} {γ} hU hγ_in hγ_hol => fun z hz => by
          have hd_i : ∀ w ∈ U, ∀ j : Fin d, HasDerivAt (fun ζ => γ ζ j) (deriv (fun ζ => γ ζ j) w) w :=
            fun w hw j => ((differentiableOn_cv_iff.mp hγ_hol j).differentiableAt (hU.mem_nhds hw)).hasDerivAt
          exact ((ext p).gC_deriv hU (fun w hw => hsub (hγ_in w hw)) hd_i z hz i).differentiableAt.differentiableWithinAt)
        (fun w hw => (norm_le_pi_norm _ i).trans ((ext p).gC_bd w (hsub hw))) w₁ hw₁ w₂ hw₂).trans ?_
      exact mul_le_mul_of_nonneg_right hM_le (norm_nonneg _)
    have hh_lip : ∀ i j, ‖hC w₁ i j - hC w₂ i j‖ ≤ L₀ * ‖w₁ - w₂‖ := fun i j => by
      have hm1 := (hmatch_patch hy hpF hyp' w₁ (ball_subset_ball (by linarith) hw₁)).2.2 i j
      have hm2 := (hmatch_patch hy hpF hyp' w₂ (ball_subset_ball (by linarith) hw₂)).2.2 i j
      rw [hm1,hm2]
      refine (cauchy_lipschitz_polydisc hδ₁ (by linarith [(ext p).hM]) (F := fun w => (ext p).hC w i j)
        (fun hU hγ_in hγ_hol => (ext p).hC_hol hU (fun w hw => hsub (hγ_in w hw)) hγ_hol i j)
        (fun w hw => (ext p).hC_bd w (hsub hw) i j) w₁ hw₁ w₂ hw₂).trans ?_
      exact mul_le_mul_of_nonneg_right hM_le (norm_nonneg _)
    exact ⟨hr_lip,hg_lip,hh_lip⟩
  obtain ⟨L₀,hL₀,hLip0⟩ := hlip_const
  -- Choose final uniform radius `δ_c` inside the smooth collar `r_col` and small enough that `cdot (gC w) (gC w) ∈ ball 1 (1/2)`!
  obtain ⟨r_col,_,hr_col,_,hcol⟩ := uniform_collar_deriv_bound hΩ hana 2
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  let δ_c : ℝ := min (δ₁ / 2) (min r_col (1 / (8 * (d : ℝ) * M₀ * L₀)))
  have hδ_c : 0 < δ_c := by
    dsimp only [δ_c]
    exact lt_min (by positivity) (lt_min hr_col (by positivity))
  have hδc_le_half : δ_c ≤ δ₁ / 2 := min_le_left _ _
  have hδc_le_col : δ_c ≤ r_col := (min_le_right _ _).trans (min_le_left _ _)
  have hδc_le_norm : δ_c ≤ 1 / (8 * (d : ℝ) * M₀ * L₀) := (min_le_right _ _).trans (min_le_right _ _)
  have hreal_r : ∀ x : V d, (∃ y ∈ frontier Ω, ‖x - y‖ < δ_c) → rC (r2c x) = (sd Ω x : ℂ) := by
    rintro x ⟨y,hy,hxy⟩
    obtain ⟨p,hpF,hyp⟩ := mem_iUnion₂.mp (hFcov hy)
    have hyp' : ‖y - p.1‖ < rp p := by simpa [mem_ball,dist_eq_norm] using hyp
    have hx_in : r2c x ∈ ball (r2c y) δ₁ := by
      rw [mem_ball,dist_eq_norm,← r2c_sub]
      exact (norm_r2c_le _).trans_lt (by linarith)
    rw [(hmatch_patch hy hpF hyp' (r2c x) hx_in).1]
    exact (ext p).real_eq x (hpatch_real hpF (by linarith [hrp p]) x (ball_subset_ball (by linarith) hx_in))
  have hreal_g : ∀ x : V d, (∃ y ∈ frontier Ω, ‖x - y‖ < δ_c) →
      gC (r2c x) = r2c (gradient (sd Ω) x) := by
    rintro x ⟨y,hy,hxy⟩
    obtain ⟨p,hpF,hyp⟩ := mem_iUnion₂.mp (hFcov hy)
    have hyp' : ‖y - p.1‖ < rp p := by simpa [mem_ball,dist_eq_norm] using hyp
    have hsd_x : |sd Ω x| ≤ r_col := (abs_sd_le_dist_frontier hΩ hy).trans (hxy.le.trans hδc_le_col)
    have hdiff_x : DifferentiableAt ℝ (sd Ω) x := (hcol x hsd_x).1.differentiableAt (by simp)
    funext j
    have hε : 0 < δ_c - ‖x - y‖ := by linarith
    let ε : ℝ := δ_c - ‖x - y‖
    have hline_in : ∀ ζ ∈ ball (0 : ℂ) ε, r2c x + ζ • r2c (axis j) ∈ ball (r2c y) δ₁ := fun ζ hζ => by
      rw [mem_ball,dist_eq_norm] at hζ ⊢
      have hsub : (r2c x + ζ • r2c (axis j)) - r2c y = r2c (x - y) + ζ • r2c (axis j) := by
        rw [r2c_sub]; abel
      rw [hsub]
      calc ‖r2c (x - y) + ζ • r2c (axis j)‖
          ≤ ‖r2c (x - y)‖ + ‖ζ • r2c (axis j)‖ := norm_add_le _ _
        _ ≤ ‖x - y‖ + ‖ζ‖ * ‖r2c (axis j)‖ := by rw [norm_smul]; gcongr; exact norm_r2c_le _
        _ ≤ ‖x - y‖ + ‖ζ‖ * 1 := by
            gcongr; exact (norm_r2c_le (axis j)).trans (by simp [axis])
        _ < δ_c := by rw [mul_one]; linarith [show ‖ζ‖ < ε by simpa using hζ]
        _ < δ₁ := by linarith
    have hsub_p : ball (r2c y) δ₁ ⊆ ball (r2c p.1) ((ext p).ρ) := fun w hw =>
      ball_subset_ball (by linarith [(ext p).hρ])
        (hpatch_in hpF (by linarith [hrp p]) w (ball_subset_ball (by linarith) hw))
    have hγd : ∀ ζ ∈ ball (0 : ℂ) ε, ∀ i : Fin d,
        HasDerivAt (fun w : ℂ => (r2c x + w • r2c (axis j)) i) (r2c (axis j) i) ζ := fun ζ _ i => by
      have h1 : HasDerivAt (fun w : ℂ => w * r2c (axis j) i) (r2c (axis j) i) ζ := by
        simpa using (hasDerivAt_id' ζ).mul_const (r2c (axis j) i)
      simpa using h1.const_add (r2c x i)
    have hderC := (ext p).fC_deriv isOpen_ball (fun ζ hζ => hsub_p (hline_in ζ hζ)) hγd 0 (mem_ball_self hε)
    have hcdot_j : cdot ((ext p).gC (r2c x)) (r2c (axis j)) = (ext p).gC (r2c x) j := by
      unfold cdot r2c
      rw [Finset.sum_eq_single j]
      · simp [axis]
      · intro i _ hi; simp [axis,EuclideanSpace.single,hi]
      · intro h; exact (h (Finset.mem_univ j)).elim
    simp only [zero_smul,add_zero,hcdot_j] at hderC
    have hderR : HasDerivAt (fun t : ℝ => (ext p).fC (r2c x + (t : ℂ) • r2c (axis j)))
        ((ext p).gC (r2c x) j) 0 := hderC.comp_ofReal
    have hcongr : (fun t : ℝ => (ext p).fC (r2c x + (t : ℂ) • r2c (axis j))) =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ => (sd Ω (x + t • axis j) : ℂ) := by
      refine Metric.eventually_nhds_iff.mpr ⟨ε,hε,fun t ht => ?_⟩
      have ht_abs : |t| < ε := by simpa [Real.dist_eq] using ht
      have hxt_y : ‖(x + t • axis j) - y‖ < δ_c := by
        have hsub : (x + t • axis j) - y = (x - y) + t • axis j := by module
        rw [hsub]
        calc ‖(x - y) + t • axis j‖ ≤ ‖x - y‖ + ‖t • axis j‖ := norm_add_le _ _
          _ = ‖x - y‖ + |t| := by rw [norm_smul,Real.norm_eq_abs,show ‖(axis j : V d)‖ = 1 by simp [axis],mul_one]
          _ < δ_c := by linarith
      have hr1 := hreal_r (x + t • axis j) ⟨y,hy,hxt_y⟩
      have hmem1 : r2c x + (t : ℂ) • r2c (axis j) ∈ ball (r2c y) δ₁ := by
        rw [← r2c_smul,← r2c_add,mem_ball,dist_eq_norm,← r2c_sub]
        exact (norm_r2c_le _).trans_lt (by linarith)
      dsimp only
      rw [← (hmatch_patch hy hpF hyp' _ hmem1).1,← r2c_smul,← r2c_add,hr1]
    have hder_sd : HasDerivAt (fun t : ℝ => (sd Ω (x + t • axis j) : ℂ))
        ((gradient (sd Ω) x j : ℝ) : ℂ) 0 := by
      have hlineR : HasDerivAt (fun t : ℝ => x + t • axis j) (axis j) 0 := by
        have h1 := (hasDerivAt_id (0 : ℝ)).smul_const (axis j)
        rw [one_smul] at h1; exact h1.const_add x
      have h1 : HasDerivAt (fun t : ℝ => sd Ω (x + t • axis j)) (gradient (sd Ω) x j) 0 := by
        have ha := (show HasFDerivAt (sd Ω) (fderiv ℝ (sd Ω) x) (x + (0 : ℝ) • axis j) by
          simpa using hdiff_x.hasFDerivAt).comp_hasDerivAt 0 hlineR
        have heq : fderiv ℝ (sd Ω) x (axis j) = gradient (sd Ω) x j := by
          have h1 : ⟪gradient (sd Ω) x, axis j⟫ = fderiv ℝ (sd Ω) x (axis j) := by
            rw [gradient,InnerProductSpace.toDual_symm_apply]
          rw [← h1,EuclideanSpace.inner_eq_star_dotProduct]
          simp only [dotProduct,star_trivial,axis,EuclideanSpace.single]
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hk; simp [Ne.symm hk]
          · intro h; exact (h (Finset.mem_univ j)).elim
        rwa [heq] at ha
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h1
    have hgx_match := congrFun (hmatch_patch hy hpF hyp' (r2c x)
      (by rw [mem_ball,dist_eq_norm,← r2c_sub]; exact (norm_r2c_le _).trans_lt (by linarith))).2.1 j
    rw [hgx_match]
    exact (hderR.congr_of_eventuallyEq hcongr.symm).unique hder_sd
  have hreal_h : ∀ y ∈ frontier Ω, ∀ i j : Fin d,
      hC (r2c y) i j = (fderiv ℝ (gradient (sd Ω)) y (axis j) i : ℂ) := by
    intro y hy i j
    obtain ⟨p,hpF,hyp⟩ := mem_iUnion₂.mp (hFcov hy)
    have hyp' : ‖y - p.1‖ < rp p := by simpa [mem_ball,dist_eq_norm] using hyp
    have hcd_y : ContDiffAt ℝ ∞ (sd Ω) y := hΩ.2.2.2.2 y hy
    have hgd_y : DifferentiableAt ℝ (gradient (sd Ω)) y :=
      ((InnerProductSpace.toDual ℝ (V d)).symm.contDiff.contDiffAt.comp y
        (hcd_y.fderiv_right (m := 1) (by simp))).differentiableAt one_ne_zero
    have hline_in : ∀ ζ ∈ ball (0 : ℂ) δ_c, r2c y + ζ • r2c (axis j) ∈ ball (r2c y) δ₁ := fun ζ hζ => by
      rw [mem_ball,dist_eq_norm] at hζ ⊢
      rw [add_sub_cancel_left,norm_smul]
      calc ‖ζ‖ * ‖r2c (axis j)‖ ≤ ‖ζ‖ * 1 := mul_le_mul_of_nonneg_left
            ((norm_r2c_le (axis j)).trans (by simp [axis])) (norm_nonneg _)
        _ < δ_c := by rw [mul_one]; simpa using hζ
        _ < δ₁ := by linarith
    have hsub_p : ball (r2c y) δ₁ ⊆ ball (r2c p.1) ((ext p).ρ) := fun w hw =>
      ball_subset_ball (by linarith [(ext p).hρ])
        (hpatch_in hpF (by linarith [hrp p]) w (ball_subset_ball (by linarith) hw))
    have hγd : ∀ ζ ∈ ball (0 : ℂ) δ_c, ∀ k : Fin d,
        HasDerivAt (fun w : ℂ => (r2c y + w • r2c (axis j)) k) (r2c (axis j) k) ζ := fun ζ _ k => by
      have h1 : HasDerivAt (fun w : ℂ => w * r2c (axis j) k) (r2c (axis j) k) ζ := by
        simpa using (hasDerivAt_id' ζ).mul_const (r2c (axis j) k)
      simpa using h1.const_add (r2c y k)
    have hderC := (ext p).gC_deriv isOpen_ball (fun ζ hζ => hsub_p (hline_in ζ hζ)) hγd 0 (mem_ball_self hδ_c) i
    have hsum_j : ∑ k : Fin d, (ext p).hC (r2c y) i k * r2c (axis j) k = (ext p).hC (r2c y) i j := by
      unfold r2c
      rw [Finset.sum_eq_single j]
      · simp [axis]
      · intro k _ hk; simp [axis,EuclideanSpace.single,hk]
      · intro h; exact (h (Finset.mem_univ j)).elim
    simp only [zero_smul,add_zero,hsum_j] at hderC
    have hderR : HasDerivAt (fun t : ℝ => (ext p).gC (r2c y + (t : ℂ) • r2c (axis j)) i)
        ((ext p).hC (r2c y) i j) 0 := hderC.comp_ofReal
    have hcongr : (fun t : ℝ => (ext p).gC (r2c y + (t : ℂ) • r2c (axis j)) i) =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ => (gradient (sd Ω) (y + t • axis j) i : ℂ) := by
      refine Metric.eventually_nhds_iff.mpr ⟨δ_c,hδ_c,fun t ht => ?_⟩
      have ht_abs : |t| < δ_c := by simpa [Real.dist_eq] using ht
      have hyt_y : ‖(y + t • axis j) - y‖ < δ_c := by
        rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,show ‖(axis j : V d)‖ = 1 by simp [axis],mul_one]
        exact ht_abs
      have hg1 := congrFun (hreal_g (y + t • axis j) ⟨y,hy,hyt_y⟩) i
      have hmem1 : r2c (y + t • axis j) ∈ ball (r2c y) δ₁ := by
        rw [mem_ball,dist_eq_norm,← r2c_sub]; exact (norm_r2c_le _).trans_lt (by linarith)
      rw [r2c_add,r2c_smul] at hg1 hmem1
      dsimp only
      rw [← congrFun (hmatch_patch hy hpF hyp' _ hmem1).2.1 i,hg1]; rfl
    have hder_g : HasDerivAt (fun t : ℝ => (gradient (sd Ω) (y + t • axis j) i : ℂ))
        ((fderiv ℝ (gradient (sd Ω)) y (axis j) i : ℝ) : ℂ) 0 := by
      have hlineR : HasDerivAt (fun t : ℝ => y + t • axis j) (axis j) 0 := by
        have h1 := (hasDerivAt_id (0 : ℝ)).smul_const (axis j)
        rw [one_smul] at h1; exact h1.const_add y
      have h1 : HasDerivAt (fun t : ℝ => gradient (sd Ω) (y + t • axis j))
          (fderiv ℝ (gradient (sd Ω)) y (axis j)) 0 := by
        simpa [Function.comp_def] using (show HasFDerivAt (gradient (sd Ω)) (fderiv ℝ (gradient (sd Ω)) y)
          (y + (0 : ℝ) • axis j) by simpa using hgd_y.hasFDerivAt).comp_hasDerivAt 0 hlineR
      have h2 := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 h1
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h2
    rw [(hmatch_patch hy hpF hyp' (r2c y) (mem_ball_self hδ₁)).2.2 i j]
    exact (hderR.congr_of_eventuallyEq hcongr.symm).unique hder_g
  -- Bounds on `ball (r2c y) δ_c` for `rC, gC, hC`
  have hbd_all : ∀ y ∈ frontier Ω, ∀ w ∈ ball (r2c y) δ_c,
      ‖rC w‖ ≤ M₀ ∧ ‖gC w‖ ≤ M₀ ∧ ∀ i j, ‖hC w i j‖ ≤ M₀ := by
    intro y hy w hw
    obtain ⟨p,hpF,hyp⟩ := mem_iUnion₂.mp (hFcov hy)
    have hyp' : ‖y - p.1‖ < rp p := by simpa [mem_ball,dist_eq_norm] using hyp
    have hw1 : w ∈ ball (r2c y) δ₁ := ball_subset_ball (by linarith) hw
    have hwp : w ∈ ball (r2c p.1) ((ext p).ρ) :=
      ball_subset_ball (by linarith [(ext p).hρ])
        (hpatch_in hpF (by linarith [hrp p]) w (ball_subset_ball (by linarith) hw1))
    have hMp : (ext p).M ≤ M₀ := Finset.le_sup' (fun q => (ext q).M) hpF
    obtain ⟨hm1,hm2,hm3⟩ := hmatch_patch hy hpF hyp' w hw1
    refine ⟨by rw [hm1]; exact ((ext p).fC_bd w hwp).trans hMp,
      by rw [hm2]; exact ((ext p).gC_bd w hwp).trans hMp,
      fun i j => by rw [hm3 i j]; exact ((ext p).hC_bd w hwp i j).trans hMp⟩
  -- Define complex outward unit normal `nC w := -(csqrt (cdot (gC w) (gC w)))⁻¹ • gC w`
  have hcdot_ball : ∀ y ∈ frontier Ω, ∀ w ∈ ball (r2c y) δ_c,
      cdot (gC w) (gC w) ∈ ball (1 : ℂ) (1 / 2) := by
    intro y hy w hw
    have hgy : gC (r2c y) = r2c (gradient (sd Ω) y) := hreal_g y ⟨y,hy,by simp [hδ_c]⟩
    have hgy_sq : cdot (gC (r2c y)) (gC (r2c y)) = 1 := by
      rw [hgy,cdot_r2c,real_inner_self_eq_norm_sq]
      have hn1 : ‖gradient (sd Ω) y‖ = 1 := by
        have := normal_norm hΩ hy; rwa [normal,norm_neg] at this
      rw [hn1,one_pow,Complex.ofReal_one]
    rw [mem_ball,dist_eq_norm,← hgy_sq]
    have hdiff : cdot (gC w) (gC w) - cdot (gC (r2c y)) (gC (r2c y)) =
        cdot (gC w - gC (r2c y)) (gC w + gC (r2c y)) := by
      rw [cdot_sub_left,cdot_add_right,cdot_add_right,cdot_comm (gC (r2c y)) (gC w)]; ring
    rw [hdiff]
    have hgw := (hbd_all y hy w hw).2.1
    have hgy_bd := (hbd_all y hy (r2c y) (mem_ball_self hδ_c)).2.1
    have hlip := (hLip0 y hy w (ball_subset_ball hδc_le_half hw) (r2c y) (mem_ball_self (by positivity))).2.1
    have hwd : ‖w - r2c y‖ < δ_c := by simpa [mem_ball,dist_eq_norm] using hw
    have hsum_bd : ‖gC w + gC (r2c y)‖ ≤ 2 * M₀ := (norm_add_le _ _).trans (by linarith)
    calc ‖cdot (gC w - gC (r2c y)) (gC w + gC (r2c y))‖
        ≤ (d : ℝ) * ‖gC w - gC (r2c y)‖ * ‖gC w + gC (r2c y)‖ := norm_cdot_le _ _
      _ ≤ (d : ℝ) * (L₀ * ‖w - r2c y‖) * (2 * M₀) := by gcongr
      _ < (d : ℝ) * (L₀ * δ_c) * (2 * M₀) := by
          have hpos : 0 < (d : ℝ) * L₀ * (2 * M₀) := by positivity
          have : (d : ℝ) * (L₀ * ‖w - r2c y‖) * (2 * M₀) = ((d : ℝ) * L₀ * (2 * M₀)) * ‖w - r2c y‖ := by ring
          have : (d : ℝ) * (L₀ * δ_c) * (2 * M₀) = ((d : ℝ) * L₀ * (2 * M₀)) * δ_c := by ring
          nlinarith
      _ ≤ (d : ℝ) * (L₀ * (1 / (8 * (d : ℝ) * M₀ * L₀))) * (2 * M₀) := by gcongr
      _ = 1 / 4 := by field_simp [hd_pos.ne',show M₀ ≠ 0 by linarith,show L₀ ≠ 0 by linarith]; ring
      _ < 1 / 2 := by norm_num
  let nC : CV d → CV d := fun w => -((csqrt (cdot (gC w) (gC w)))⁻¹ • gC w)
  let M_c : ℝ := max (2 * M₀) (max L₀ (2 * L₀ + 8 * (d : ℝ) * M₀ ^ 2 * L₀))
  have hM_c : 1 ≤ M_c := le_trans (by linarith) (le_max_left _ _)
  have hreal_n : ∀ y ∈ frontier Ω, nC (r2c y) = r2c (normal Ω y) := fun y hy => by
    dsimp only [nC]
    have hgy : gC (r2c y) = r2c (gradient (sd Ω) y) := hreal_g y ⟨y,hy,by simp [hδ_c]⟩
    have hgy_sq : cdot (gC (r2c y)) (gC (r2c y)) = 1 := by
      rw [hgy,cdot_r2c,real_inner_self_eq_norm_sq]
      have hn1 : ‖gradient (sd Ω) y‖ = 1 := by
        have := normal_norm hΩ hy; rwa [normal,norm_neg] at this
      rw [hn1,one_pow,Complex.ofReal_one]
    rw [hgy_sq,show (1 : ℂ) = ((1 : ℝ) : ℂ) by simp,csqrt_ofReal zero_lt_one,Real.sqrt_one,
      Complex.ofReal_one,inv_one,one_smul,hgy,← r2c_neg]
    rfl
  have hnC_bd : ∀ y ∈ frontier Ω, ∀ w ∈ ball (r2c y) δ_c, ‖nC w‖ ≤ M_c := fun y hy w hw => by
    dsimp only [nC]
    rw [norm_neg,norm_smul,norm_inv]
    have h1 := norm_csqrt_ge (hcdot_ball y hy w hw)
    have hinv : ‖csqrt (cdot (gC w) (gC w))‖⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀' (by linarith)]; linarith
    have hgw := (hbd_all y hy w hw).2.1
    calc ‖csqrt (cdot (gC w) (gC w))‖⁻¹ * ‖gC w‖
        ≤ 2 * M₀ := mul_le_mul hinv hgw (norm_nonneg _) (by norm_num)
      _ ≤ M_c := le_max_left _ _
  have hnC_lip : ∀ y ∈ frontier Ω, ∀ w₁ ∈ ball (r2c y) δ_c, ∀ w₂ ∈ ball (r2c y) δ_c,
      ‖nC w₁ - nC w₂‖ ≤ M_c * ‖w₁ - w₂‖ := by
    intro y hy w₁ hw₁ w₂ hw₂
    dsimp only [nC]
    set s₁ : ℂ := (csqrt (cdot (gC w₁) (gC w₁)))⁻¹
    set s₂ : ℂ := (csqrt (cdot (gC w₂) (gC w₂)))⁻¹
    have hsub : -(s₁ • gC w₁) - -(s₂ • gC w₂) = (s₂ - s₁) • gC w₂ + s₁ • (gC w₂ - gC w₁) := by
      funext i; simp only [Pi.neg_apply,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
    rw [hsub]
    have hs1_bd : ‖s₁‖ ≤ 2 := by
      dsimp only [s₁]; rw [norm_inv]
      have h1 := norm_csqrt_ge (hcdot_ball y hy w₁ hw₁)
      rw [inv_le_iff_one_le_mul₀' (by linarith)]; linarith
    have hgw1 := (hbd_all y hy w₁ hw₁).2.1
    have hgw2 := (hbd_all y hy w₂ hw₂).2.1
    have hglip := (hLip0 y hy w₁ (ball_subset_ball hδc_le_half hw₁) w₂ (ball_subset_ball hδc_le_half hw₂)).2.1
    have hcdot_diff : ‖cdot (gC w₂) (gC w₂) - cdot (gC w₁) (gC w₁)‖ ≤
        2 * (d : ℝ) * M₀ * L₀ * ‖w₁ - w₂‖ := by
      have heq : cdot (gC w₂) (gC w₂) - cdot (gC w₁) (gC w₁) =
          cdot (gC w₂ - gC w₁) (gC w₂ + gC w₁) := by
        rw [cdot_sub_left,cdot_add_right,cdot_add_right,cdot_comm (gC w₁) (gC w₂)]; ring
      rw [heq]
      calc ‖cdot (gC w₂ - gC w₁) (gC w₂ + gC w₁)‖
          ≤ (d : ℝ) * ‖gC w₂ - gC w₁‖ * ‖gC w₂ + gC w₁‖ := norm_cdot_le _ _
        _ ≤ (d : ℝ) * (L₀ * ‖w₁ - w₂‖) * (2 * M₀) := by
            rw [norm_sub_rev (gC w₂)]; gcongr; exact (norm_add_le _ _).trans (by linarith)
        _ = 2 * (d : ℝ) * M₀ * L₀ * ‖w₁ - w₂‖ := by ring
    have hs_diff : ‖s₂ - s₁‖ ≤ 8 * (d : ℝ) * M₀ * L₀ * ‖w₁ - w₂‖ := by
      calc ‖s₂ - s₁‖ ≤ 4 * ‖cdot (gC w₂) (gC w₂) - cdot (gC w₁) (gC w₁)‖ :=
            csqrt_inv_lipschitz (hcdot_ball y hy w₂ hw₂) (hcdot_ball y hy w₁ hw₁)
        _ ≤ 4 * (2 * (d : ℝ) * M₀ * L₀ * ‖w₁ - w₂‖) := mul_le_mul_of_nonneg_left hcdot_diff (by norm_num)
        _ = 8 * (d : ℝ) * M₀ * L₀ * ‖w₁ - w₂‖ := by ring
    calc ‖(s₂ - s₁) • gC w₂ + s₁ • (gC w₂ - gC w₁)‖
        ≤ ‖(s₂ - s₁) • gC w₂‖ + ‖s₁ • (gC w₂ - gC w₁)‖ := norm_add_le _ _
      _ = ‖s₂ - s₁‖ * ‖gC w₂‖ + ‖s₁‖ * ‖gC w₁ - gC w₂‖ := by rw [norm_smul,norm_smul,norm_sub_rev (gC w₂)]
      _ ≤ (8 * (d : ℝ) * M₀ * L₀ * ‖w₁ - w₂‖) * M₀ + 2 * (L₀ * ‖w₁ - w₂‖) := by gcongr
      _ = (2 * L₀ + 8 * (d : ℝ) * M₀ ^ 2 * L₀) * ‖w₁ - w₂‖ := by ring
      _ ≤ M_c * ‖w₁ - w₂‖ := by
          gcongr; exact (le_max_right _ _).trans (le_max_right _ _)
  -- Chain rules on open `U ⊆ ℂ` mapping into `⋃ y ∈ frontier Ω, ball (r2c y) δ_c`
  have hrC_deriv : ∀ {U : Set ℂ} {γ γ' : ℂ → CV d}, IsOpen U →
      (∀ z ∈ U, ∃ y ∈ frontier Ω, γ z ∈ ball (r2c y) δ_c) →
      (∀ z ∈ U, ∀ i : Fin d, HasDerivAt (fun w => γ w i) (γ' z i) z) →
      ∀ z ∈ U, HasDerivAt (fun w => rC (γ w)) (cdot (gC (γ z)) (γ' z)) z := by
    intro U γ γ' hU hγ_in hγ_d z hz
    obtain ⟨y,hy,hγz⟩ := hγ_in z hz
    obtain ⟨p,hpF,hyp⟩ := mem_iUnion₂.mp (hFcov hy)
    have hyp' : ‖y - p.1‖ < rp p := by simpa [mem_ball,dist_eq_norm] using hyp
    have hγ_cont : ContinuousAt γ z := continuousAt_pi.mpr fun i => (hγ_d z hz i).continuousAt
    let V_z : Set ℂ := U ∩ γ ⁻¹' ball (r2c y) δ₁
    have hVz_nhds : V_z ∈ 𝓝 z :=
      Filter.inter_mem (hU.mem_nhds hz) (hγ_cont.preimage_mem_nhds (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hγz)))
    obtain ⟨ε,hε,hball_z⟩ := Metric.mem_nhds_iff.mp hVz_nhds
    have hsub_p : ball (r2c y) δ₁ ⊆ ball (r2c p.1) ((ext p).ρ) := fun w hw =>
      ball_subset_ball (by linarith [(ext p).hρ])
        (hpatch_in hpF (by linarith [hrp p]) w (ball_subset_ball (by linarith) hw))
    have hd_p := (ext p).fC_deriv (U := ball z ε) isOpen_ball
      (fun w hw => hsub_p (hball_z hw).2) (fun w hw i => hγ_d w (hball_z hw).1 i) z (mem_ball_self hε)
    have hcongr : (fun w => rC (γ w)) =ᶠ[𝓝 z] fun w => (ext p).fC (γ w) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hε)) fun w hw =>
        (hmatch_patch hy hpF hyp' (γ w) (hball_z hw).2).1
    have hgz := (hmatch_patch hy hpF hyp' (γ z) (ball_subset_ball (by linarith) hγz)).2.1
    rw [hgz]
    exact hd_p.congr_of_eventuallyEq hcongr
  have hgC_deriv : ∀ {U : Set ℂ} {γ γ' : ℂ → CV d}, IsOpen U →
      (∀ z ∈ U, ∃ y ∈ frontier Ω, γ z ∈ ball (r2c y) δ_c) →
      (∀ z ∈ U, ∀ i : Fin d, HasDerivAt (fun w => γ w i) (γ' z i) z) →
      ∀ z ∈ U, ∀ i : Fin d, HasDerivAt (fun w => gC (γ w) i) (∑ j : Fin d, hC (γ z) i j * γ' z j) z := by
    intro U γ γ' hU hγ_in hγ_d z hz i
    obtain ⟨y,hy,hγz⟩ := hγ_in z hz
    obtain ⟨p,hpF,hyp⟩ := mem_iUnion₂.mp (hFcov hy)
    have hyp' : ‖y - p.1‖ < rp p := by simpa [mem_ball,dist_eq_norm] using hyp
    have hγ_cont : ContinuousAt γ z := continuousAt_pi.mpr fun k => (hγ_d z hz k).continuousAt
    have hVz_nhds : (U ∩ γ ⁻¹' ball (r2c y) δ₁) ∈ 𝓝 z :=
      Filter.inter_mem (hU.mem_nhds hz) (hγ_cont.preimage_mem_nhds (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hγz)))
    obtain ⟨ε,hε,hball_z⟩ := Metric.mem_nhds_iff.mp hVz_nhds
    have hsub_p : ball (r2c y) δ₁ ⊆ ball (r2c p.1) ((ext p).ρ) := fun w hw =>
      ball_subset_ball (by linarith [(ext p).hρ])
        (hpatch_in hpF (by linarith [hrp p]) w (ball_subset_ball (by linarith) hw))
    have hd_p := (ext p).gC_deriv (U := ball z ε) isOpen_ball
      (fun w hw => hsub_p (hball_z hw).2) (fun w hw k => hγ_d w (hball_z hw).1 k) z (mem_ball_self hε) i
    have hcongr : (fun w => gC (γ w) i) =ᶠ[𝓝 z] fun w => (ext p).gC (γ w) i :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hε)) fun w hw =>
        congrFun (hmatch_patch hy hpF hyp' (γ w) (hball_z hw).2).2.1 i
    have hhz : ∀ j, hC (γ z) i j = (ext p).hC (γ z) i j := fun j =>
      (hmatch_patch hy hpF hyp' (γ z) (ball_subset_ball (by linarith) hγz)).2.2 i j
    simp_rw [hhz]
    exact hd_p.congr_of_eventuallyEq hcongr
  have hnC_hol : ∀ {U : Set ℂ} {γ : ℂ → CV d}, IsOpen U →
      (∀ z ∈ U, ∃ y ∈ frontier Ω, γ z ∈ ball (r2c y) δ_c) →
      DifferentiableOn ℂ γ U → DifferentiableOn ℂ (fun w => nC (γ w)) U := by
    intro U γ hU hγ_in hγ_hol
    have hg_hol : DifferentiableOn ℂ (fun w => gC (γ w)) U := by
      rw [differentiableOn_cv_iff]
      intro i z hz
      have hγd : ∀ w ∈ U, ∀ k : Fin d,
          HasDerivAt (fun ζ => γ ζ k) (deriv (fun ζ => γ ζ k) w) w := fun w hw k =>
        ((differentiableOn_cv_iff.mp hγ_hol k).differentiableAt (hU.mem_nhds hw)).hasDerivAt
      exact (hgC_deriv hU hγ_in hγd z hz i).differentiableAt.differentiableWithinAt
    have hsq_hol : DifferentiableOn ℂ (fun w => cdot (gC (γ w)) (gC (γ w))) U :=
      differentiableOn_cdot hg_hol hg_hol
    have hcsq_hol : DifferentiableOn ℂ (fun w => (csqrt (cdot (gC (γ w)) (gC (γ w))))⁻¹) U := by
      intro z hz
      obtain ⟨y,hy,hγz⟩ := hγ_in z hz
      have hmem := hcdot_ball y hy (γ z) hγz
      have hd1 : DifferentiableAt ℂ csqrt (cdot (gC (γ z)) (gC (γ z))) :=
        (hasDerivAt_csqrt hmem).differentiableAt
      have hne : csqrt (cdot (gC (γ z)) (gC (γ z))) ≠ 0 :=
        norm_ne_zero_iff.mp (by linarith [norm_csqrt_ge hmem])
      have hcomp : DifferentiableAt ℂ (csqrt ∘ fun w => cdot (gC (γ w)) (gC (γ w))) z :=
        hd1.comp z (hsq_hol.differentiableAt (hU.mem_nhds hz))
      exact (hcomp.inv hne).differentiableWithinAt
    have hpos := differentiableOn_cv_smul hcsq_hol hg_hol
    exact fun z hz => (hpos z hz).neg
  refine ⟨⟨δ_c,M_c,hδ_c,hM_c,rC,gC,nC,hC,hreal_r,hreal_g,hreal_n,hreal_h,
    fun y hy w hw => (hbd_all y hy w hw).1.trans (le_trans (by linarith) (le_max_left _ _)),
    fun y hy w hw => (hbd_all y hy w hw).2.1.trans (le_trans (by linarith) (le_max_left _ _)),
    hnC_bd,
    fun y hy w hw i j => (hbd_all y hy w hw).2.2 i j |>.trans (le_trans (by linarith) (le_max_left _ _)),
    fun y hy w₁ hw₁ w₂ hw₂ => ((hLip0 y hy w₁ (ball_subset_ball hδc_le_half hw₁) w₂
      (ball_subset_ball hδc_le_half hw₂)).1).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _)),
    fun y hy w₁ hw₁ w₂ hw₂ => ((hLip0 y hy w₁ (ball_subset_ball hδc_le_half hw₁) w₂
      (ball_subset_ball hδc_le_half hw₂)).2.1).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _)),
    hnC_lip,
    fun y hy w₁ hw₁ w₂ hw₂ i j => ((hLip0 y hy w₁ (ball_subset_ball hδc_le_half hw₁) w₂
      (ball_subset_ball hδc_le_half hw₂)).2.2 i j).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _)),
    hrC_deriv,hgC_deriv,hnC_hol,fun _ => rfl,hcdot_ball⟩⟩

/-- Second-order complex Taylor remainder for `rC` on any ball `ball (r2c y) δ_c`. -/
theorem rC_taylor_err {d : ℕ} {Ω : Set (V d)} (cd : ComplexBoundaryData d Ω)
    {y : V d} (hy : y ∈ frontier Ω)
    {w₁ w₂ : CV d} (hw₁ : w₁ ∈ ball (r2c y) cd.δ_c) (hw₂ : w₂ ∈ ball (r2c y) cd.δ_c) :
    ‖cd.rC w₂ - cd.rC w₁ - cdot (cd.gC w₁) (w₂ - w₁)‖ ≤ (d : ℝ) * cd.M_c * ‖w₂ - w₁‖ ^ 2 := by
  let v : CV d := w₂ - w₁
  let γ : ℂ → CV d := fun z => w₁ + z • v
  let U : Set ℂ := {z : ℂ | γ z ∈ ball (r2c y) cd.δ_c}
  have hU_open : IsOpen U :=
    isOpen_ball.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have hseg_in : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) ∈ U := fun t ht => by
    change w₁ + (t : ℂ) • (w₂ - w₁) ∈ ball (r2c y) cd.δ_c
    have hcomb : w₁ + (t : ℂ) • (w₂ - w₁) = (1 - t) • w₁ + t • w₂ := by
      funext i; simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,Complex.real_smul,smul_eq_mul]
      push_cast; ring
    rw [hcomb]
    exact convex_ball (r2c y) cd.δ_c hw₁ hw₂ (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hγd : ∀ z ∈ U, ∀ i : Fin d, HasDerivAt (fun ζ => γ ζ i) (v i) z := fun z _ i => by
    have h1 : HasDerivAt (fun ζ : ℂ => ζ * v i) (v i) z := by
      simpa using (hasDerivAt_id' z).mul_const (v i)
    exact h1.const_add (w₁ i)
  let R : ℝ → ℂ := fun t => cd.rC (γ (t : ℂ)) - cd.rC w₁ - (t : ℂ) * cdot (cd.gC w₁) v
  have hR_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt R (cdot (cd.gC (γ (t : ℂ)) - cd.gC w₁) v) (Icc 0 1) t := fun t ht => by
    have h1 := (cd.rC_deriv hU_open (fun z hz => ⟨y,hy,hz⟩) hγd (t : ℂ) (hseg_in t ht)).comp_ofReal
    have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * cdot (cd.gC w₁) v) (cdot (cd.gC w₁) v) t := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id' t)).mul_const (cdot (cd.gC w₁) v)
    have h3 := (h1.sub_const (cd.rC w₁)).sub h2
    rw [← cdot_sub_left] at h3
    exact h3.hasDerivWithinAt
  have hR_bd : ∀ t ∈ Icc (0 : ℝ) 1, ‖cdot (cd.gC (γ (t : ℂ)) - cd.gC w₁) v‖ ≤ (d : ℝ) * cd.M_c * ‖v‖ ^ 2 := by
    intro t ht
    have hgt : γ (t : ℂ) ∈ ball (r2c y) cd.δ_c := hseg_in t ht
    have hlip := cd.gC_lip y hy (γ (t : ℂ)) hgt w₁ hw₁
    have hdist : ‖γ (t : ℂ) - w₁‖ ≤ ‖v‖ := by
      rw [show γ (t : ℂ) - w₁ = (t : ℂ) • v by funext i; simp [γ],norm_smul,Complex.norm_real,
        Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    have hM0 : 0 ≤ cd.M_c := by linarith [cd.hM_c]
    calc ‖cdot (cd.gC (γ (t : ℂ)) - cd.gC w₁) v‖
        ≤ (d : ℝ) * ‖cd.gC (γ (t : ℂ)) - cd.gC w₁‖ * ‖v‖ := norm_cdot_le _ _
      _ ≤ (d : ℝ) * (cd.M_c * ‖γ (t : ℂ) - w₁‖) * ‖v‖ := by gcongr
      _ ≤ (d : ℝ) * (cd.M_c * ‖v‖) * ‖v‖ := by gcongr
      _ = (d : ℝ) * cd.M_c * ‖v‖ ^ 2 := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hR_deriv hR_bd (convex_Icc 0 1)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hR0 : R 0 = 0 := by simp [R,γ]
  have hR1 : R 1 = cd.rC w₂ - cd.rC w₁ - cdot (cd.gC w₁) v := by
    simp only [R,Complex.ofReal_one,one_mul]
    have hγ1 : γ 1 = w₂ := by funext i; simp [γ,v]
    rw [hγ1]
  rw [hR1,hR0,sub_zero] at hmvt
  simpa [v] using hmvt

end Analytic
end Weyl


