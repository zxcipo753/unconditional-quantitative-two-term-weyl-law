module

public import TwoTermWeylLawLean.AnalyticTubes

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal Classical

namespace Weyl
namespace Analytic

open Tubes

/-!
# Sharp Flat-Boundary Convex Real-Analytic Rate (`main.tex §§15.1–15.6`, exponent `-1`)

Closes the P1-2 flat-boundary analytic gap (`main.tex:366-370, 3081-3180`):
* Proves the adapted-norm uniform differential bound for the convex billiard map
  using `convex_chord_balance` (`eq:balance`: `ℓ_+ ≍ ℓ_-` and `shape Ω y' e_t ≤ C α' / ℓ_-`),
  eliminating the `1 / α` blowup even at flat (zero-curvature) boundary points.
* Combines the real/complexified differential bound with the 1-variable Cauchy quadratic
  remainder estimate and `one_step_complex_general_explicit` to prove
  `iterate_complex_extension_linear` (complex radius `exp (-C_ext * L)`, exponent `1`
  for ALL convex real-analytic domains, with or without positive curvature!).
* Plugs into `AnalyticTubes.analytic_tubes_sharp_of_linear_ext` and `analytic_optimization`
  (`k = 1`) to prove `|R t| ≤ C * t ^ (d - 1) * tripleLog t ^ (-1)` for EVERY remainder
  `R : ℝ → ℝ` satisfying `InfimumBound d R (dynamicCost Ω (1 / 4))` — completely
  independent of `[PW]`!
-/

/-! ## Hermitian `ℓ²` norm on `CV d`, real/imaginary parts, and adapted norms -/

def cRe {d : ℕ} (u : CV d) : V d := WithLp.toLp 2 (fun i => (u i).re)
def cIm {d : ℕ} (u : CV d) : V d := WithLp.toLp 2 (fun i => (u i).im)

def cNorm2 {d : ℕ} (u : CV d) : ℝ := ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Fin d))‖

def projPerp {d : ℕ} (v x : V d) : V d := x - ⟪x, v⟫ • v
def projPerpC {d : ℕ} (v : V d) (u : CV d) : CV d := u - (cdot (r2c v) u) • r2c v

def adaptNormR {d : ℕ} (Ω : Set (V d)) (w : V d × V d) (dy dv : V d) : ℝ :=
  ‖projPerp w.2 dy‖ + chordLen Ω w.1 w.2 * ‖dv‖

def adaptNorm {d : ℕ} (Ω : Set (V d)) (w : V d × V d) (dy dv : CV d) : ℝ :=
  cNorm2 (projPerpC w.2 dy) + chordLen Ω w.1 w.2 * cNorm2 dv

lemma cNorm2_nonneg {d : ℕ} (u : CV d) : 0 ≤ cNorm2 u := norm_nonneg _

lemma cNorm2_sq {d : ℕ} (u : CV d) : cNorm2 u ^ 2 = ∑ i : Fin d, ‖u i‖ ^ 2 := by
  unfold cNorm2
  rw [EuclideanSpace.norm_sq_eq]

lemma cNorm2_sq_re_im {d : ℕ} (u : CV d) : cNorm2 u ^ 2 = ‖cRe u‖ ^ 2 + ‖cIm u‖ ^ 2 := by
  rw [cNorm2_sq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ‖u i‖ ^ 2 = ‖(u i).re‖ ^ 2 + ‖(u i).im‖ ^ 2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, sq, sq]

lemma norm_cRe_le_cNorm2 {d : ℕ} (u : CV d) : ‖cRe u‖ ≤ cNorm2 u := by
  have h := cNorm2_sq_re_im u
  nlinarith [norm_nonneg (cRe u), cNorm2_nonneg u, sq_nonneg ‖cIm u‖]

lemma norm_cIm_le_cNorm2 {d : ℕ} (u : CV d) : ‖cIm u‖ ≤ cNorm2 u := by
  have h := cNorm2_sq_re_im u
  nlinarith [norm_nonneg (cIm u), cNorm2_nonneg u, sq_nonneg ‖cRe u‖]

lemma cNorm2_le_re_add_im {d : ℕ} (u : CV d) : cNorm2 u ≤ ‖cRe u‖ + ‖cIm u‖ := by
  have h := cNorm2_sq_re_im u
  nlinarith [norm_nonneg (cRe u), norm_nonneg (cIm u), cNorm2_nonneg u]

lemma cNorm2_add_le {d : ℕ} (u v : CV d) : cNorm2 (u + v) ≤ cNorm2 u + cNorm2 v := by
  unfold cNorm2
  exact norm_add_le (WithLp.toLp 2 u : EuclideanSpace ℂ (Fin d)) (WithLp.toLp 2 v)

lemma cNorm2_sub_le {d : ℕ} (u v : CV d) : cNorm2 (u - v) ≤ cNorm2 u + cNorm2 v := by
  unfold cNorm2
  exact norm_sub_le (WithLp.toLp 2 u : EuclideanSpace ℂ (Fin d)) (WithLp.toLp 2 v)

lemma norm_le_cNorm2 {d : ℕ} (u : CV d) : ‖u‖ ≤ cNorm2 u := by
  rw [pi_norm_le_iff_of_nonneg (cNorm2_nonneg u)]
  intro i
  exact PiLp.norm_apply_le (WithLp.toLp 2 u : EuclideanSpace ℂ (Fin d)) i

lemma cNorm2_le_sqrt_mul_norm {d : ℕ} (u : CV d) : cNorm2 u ≤ Real.sqrt d * ‖u‖ := by
  have hsq : cNorm2 u ^ 2 ≤ (Real.sqrt d * ‖u‖) ^ 2 := by
    rw [cNorm2_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ i : Fin d, ‖u i‖ ^ 2
        ≤ ∑ _i : Fin d, ‖u‖ ^ 2 := Finset.sum_le_sum fun i _ =>
          pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm u i) 2
      _ = (d : ℝ) * ‖u‖ ^ 2 := by simp
  nlinarith [cNorm2_nonneg u, mul_nonneg (Real.sqrt_nonneg d) (norm_nonneg u)]

lemma cNorm2_r2c {d : ℕ} (x : V d) : cNorm2 (r2c x) = ‖x‖ := by
  have hsq : cNorm2 (r2c x) ^ 2 = ‖x‖ ^ 2 := by
    rw [cNorm2_sq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [r2c, Complex.norm_real]
  nlinarith [cNorm2_nonneg (r2c x), norm_nonneg x]

lemma cRe_r2c_add_I {d : ℕ} (x y : V d) : cRe (r2c x + Complex.I • r2c y) = x := by
  ext i; simp [cRe, r2c]

lemma cIm_r2c_add_I {d : ℕ} (x y : V d) : cIm (r2c x + Complex.I • r2c y) = y := by
  ext i; simp [cIm, r2c]

lemma eq_r2c_re_add_I_im {d : ℕ} (u : CV d) : u = r2c (cRe u) + Complex.I • r2c (cIm u) := by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, r2c, cRe, cIm]
  exact (Complex.re_add_im (u i)).symm.trans (by ring)

lemma cdot_r2c_re_im {d : ℕ} (v : V d) (u : CV d) :
    cdot (r2c v) u = (⟪v, cRe u⟫ : ℂ) + Complex.I * (⟪v, cIm u⟫ : ℂ) := by
  conv_lhs => rw [eq_r2c_re_add_I_im u]
  rw [cdot_add_right, cdot_smul_right, cdot_r2c, cdot_r2c]

lemma cRe_projPerpC {d : ℕ} (v : V d) (u : CV d) : cRe (projPerpC v u) = projPerp v (cRe u) := by
  ext i
  simp only [projPerpC, projPerp, cRe, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, r2c,
    cdot_r2c_re_im, Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero,
    PiLp.sub_apply, PiLp.smul_apply, real_inner_comm v]

lemma cIm_projPerpC {d : ℕ} (v : V d) (u : CV d) : cIm (projPerpC v u) = projPerp v (cIm u) := by
  ext i
  simp only [projPerpC, projPerp, cIm, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, r2c,
    cdot_r2c_re_im, Complex.sub_im, Complex.mul_im, Complex.add_im, Complex.add_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
    one_mul, zero_add, PiLp.sub_apply, PiLp.smul_apply, real_inner_comm v]

lemma adaptNormR_re_le {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω) (hconv : Convex ℝ Ω)
    {w : V d × V d} (hw : Inward Ω w) (dy dv : CV d) :
    adaptNormR Ω w (cRe dy) (cRe dv) ≤ adaptNorm Ω w dy dv := by
  have hℓ : 0 ≤ chordLen Ω w.1 w.2 := (chordLen_spec hΩ hconv hw.1 hw.2.1 hw.2.2).1.le
  unfold adaptNormR adaptNorm
  rw [← cRe_projPerpC]
  exact add_le_add (norm_cRe_le_cNorm2 _) (mul_le_mul_of_nonneg_left (norm_cRe_le_cNorm2 _) hℓ)

lemma adaptNormR_im_le {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω) (hconv : Convex ℝ Ω)
    {w : V d × V d} (hw : Inward Ω w) (dy dv : CV d) :
    adaptNormR Ω w (cIm dy) (cIm dv) ≤ adaptNorm Ω w dy dv := by
  have hℓ : 0 ≤ chordLen Ω w.1 w.2 := (chordLen_spec hΩ hconv hw.1 hw.2.1 hw.2.2).1.le
  unfold adaptNormR adaptNorm
  rw [← cIm_projPerpC]
  exact add_le_add (norm_cIm_le_cNorm2 _) (mul_le_mul_of_nonneg_left (norm_cIm_le_cNorm2 _) hℓ)

lemma adaptNorm_le_re_add_im {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω) (hconv : Convex ℝ Ω)
    {w : V d × V d} (hw : Inward Ω w) (dy dv : CV d) :
    adaptNorm Ω w dy dv ≤ adaptNormR Ω w (cRe dy) (cRe dv) + adaptNormR Ω w (cIm dy) (cIm dv) := by
  have hℓ : 0 ≤ chordLen Ω w.1 w.2 := (chordLen_spec hΩ hconv hw.1 hw.2.1 hw.2.2).1.le
  unfold adaptNorm adaptNormR
  have h1 := cNorm2_le_re_add_im (projPerpC w.2 dy)
  rw [cRe_projPerpC, cIm_projPerpC] at h1
  have h2 := mul_le_mul_of_nonneg_left (cNorm2_le_re_add_im dv) hℓ
  linarith

lemma adaptNorm_add_le {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω) (hconv : Convex ℝ Ω)
    {w : V d × V d} (hw : Inward Ω w) (dy₁ dv₁ dy₂ dv₂ : CV d) :
    adaptNorm Ω w (dy₁ + dy₂) (dv₁ + dv₂) ≤ adaptNorm Ω w dy₁ dv₁ + adaptNorm Ω w dy₂ dv₂ := by
  have hℓ : 0 ≤ chordLen Ω w.1 w.2 := (chordLen_spec hΩ hconv hw.1 hw.2.1 hw.2.2).1.le
  unfold adaptNorm
  have hp : projPerpC w.2 (dy₁ + dy₂) = projPerpC w.2 dy₁ + projPerpC w.2 dy₂ := by
    unfold projPerpC; rw [cdot_add_right, add_smul]; funext i; simp; ring
  rw [hp]
  have h1 := cNorm2_add_le (projPerpC w.2 dy₁) (projPerpC w.2 dy₂)
  have h2 := mul_le_mul_of_nonneg_left (cNorm2_add_le dv₁ dv₂) hℓ
  linarith

lemma norm_projPerp_le {d : ℕ} {v : V d} (hv : ‖v‖ = 1) (x : V d) :
    ‖projPerp v x‖ ≤ ‖x‖ := by
  have hsq : ‖projPerp v x‖ ^ 2 + ⟪x, v⟫ ^ 2 = ‖x‖ ^ 2 := by
    unfold projPerp
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hv, mul_one, sq_abs, real_inner_smul_right]
    ring
  nlinarith [norm_nonneg (projPerp v x), norm_nonneg x, sq_nonneg ⟪x, v⟫]

lemma norm_reflect_eq_norm {d : ℕ} {N : V d} (hN : ‖N‖ = 1) (x : V d) :
    ‖reflect N x‖ = ‖x‖ := by
  have hsq : ‖reflect N x‖ ^ 2 = ‖x‖ ^ 2 := by
    unfold reflect
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hN, mul_one, sq_abs, real_inner_smul_right]
    ring
  nlinarith [norm_nonneg (reflect N x), norm_nonneg x]

lemma cNorm2_projPerpC_le {d : ℕ} {v : V d} (hv : ‖v‖ = 1) (u : CV d) :
    cNorm2 (projPerpC v u) ≤ cNorm2 u := by
  have hsq : cNorm2 (projPerpC v u) ^ 2 ≤ cNorm2 u ^ 2 := by
    rw [cNorm2_sq_re_im, cNorm2_sq_re_im, cRe_projPerpC, cIm_projPerpC]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (norm_projPerp_le hv _) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (norm_projPerp_le hv _) 2)
  nlinarith [cNorm2_nonneg (projPerpC v u), cNorm2_nonneg u]

/-! ## Real & complexified billiard differential in the adapted norm (`main.tex:3112-3135`) -/

def dBR {d : ℕ} (Ω : Set (V d)) (w : V d × V d) (dy dv : V d) : V d × V d :=
  let ℓ := chordLen Ω w.1 w.2
  let y' := w.1 + ℓ • w.2
  let N' := normal Ω y'
  let α' := ⟪w.2, N'⟫
  let dt := -⟪dy + ℓ • dv, N'⟫ / α'
  let dy' := dy + ℓ • dv + dt • w.2
  let dn' := projPerp N' (fderiv ℝ (normal Ω) y' dy')
  let dv' := reflect N' dv - (2 * ⟪w.2, dn'⟫) • N' - (2 * α') • dn'
  (dy', dv')

def dBC {d : ℕ} (Ω : Set (V d)) (w : V d × V d) (dy dv : CV d) : CV d × CV d :=
  let pR := dBR Ω w (cRe dy) (cRe dv)
  let pI := dBR Ω w (cIm dy) (cIm dv)
  (r2c pR.1 + Complex.I • r2c pI.1, r2c pR.2 + Complex.I • r2c pI.2)

set_option maxHeartbeats 600000 in
/-- Uniform `L`- and `α`-independent differential bound in the adapted norm (`main.tex:3112-3135`).
Holds for EVERY convex real-analytic domain, INCLUDING flat (zero-curvature) points, and for
ALL tangent/ambient vectors `(dy, dv) : V d × V d`! -/
theorem dBR_adapted_bound {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    (hconv : Convex ℝ Ω) (hana : ∀ y ∈ frontier Ω, AnalyticAt ℝ (sd Ω) y) :
    ∃ C_ad : ℝ, 1 ≤ C_ad ∧
      ∀ {w : V d × V d}, Inward Ω w →
        ∀ dy dv : V d,
          adaptNormR Ω (billiardNext Ω w) (dBR Ω w dy dv).1 (dBR Ω w dy dv).2 ≤
            C_ad * adaptNormR Ω w dy dv := by
  obtain ⟨c_bal, C_bal, hc_bal, hC_bal, hbal⟩ := convex_chord_balance hΩ hconv hana
  obtain ⟨r_c, M_c, hr_c, hM_c, hcol⟩ := uniform_collar_deriv_bound hΩ hana 2
  obtain ⟨RΩ, hRΩ⟩ := hΩ.2.2.2.1.subset_closedBall (0 : V d)
  let D : ℝ := max 1 (2 * RΩ)
  have hD1 : 1 ≤ D := le_max_left _ _
  have hD_diam : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖x - y‖ ≤ D := fun x hx y hy => by
    have hcl : closure Ω ⊆ closedBall (0 : V d) RΩ := closure_minimal hRΩ isClosed_closedBall
    have h1 : ‖x‖ ≤ RΩ := by simpa [mem_closedBall_zero_iff] using hcl hx
    have h2 : ‖y‖ ≤ RΩ := by simpa [mem_closedBall_zero_iff] using hcl hy
    exact (norm_sub_le x y).trans (by dsimp only [D]; linarith [le_max_right (1 : ℝ) (2 * RΩ)])
  let C_ad : ℝ := 1 + C_bal + C_bal * (4 * C_bal + 6 * M_c * D) + 8 * M_c * D
  have hC_ad : 1 ≤ C_ad := by
    have h0 : 0 ≤ C_bal + C_bal * (4 * C_bal + 6 * M_c * D) + 8 * M_c * D := by positivity
    dsimp only [C_ad]; linarith
  refine ⟨C_ad, hC_ad, fun {w} hw dy dv => ?_⟩
  let ℓ := chordLen Ω w.1 w.2
  let y' := w.1 + ℓ • w.2
  let N' := normal Ω y'
  let v' := reflect N' w.2
  let ℓ' := chordLen Ω y' v'
  let α' := ⟪w.2, N'⟫
  let dt := -⟪dy + ℓ • dv, N'⟫ / α'
  let dy' := dy + ℓ • dv + dt • w.2
  let dn' := projPerp N' (fderiv ℝ (normal Ω) y' dy')
  let dv' := reflect N' dv - (2 * ⟪w.2, dn'⟫) • N' - (2 * α') • dn'
  have hsp := chordLen_spec hΩ hconv hw.1 hw.2.1 hw.2.2
  have hy' : y' ∈ frontier Ω := hsp.2.1
  have hN' : ‖N'‖ = 1 := normal_norm hΩ hy'
  have hℓ_pos : 0 < ℓ := hsp.1
  have hα'_pos : 0 < α' := hsp.2.2.2.2
  have hα'_le1 : α' ≤ 1 := by
    have h1 := abs_real_inner_le_norm w.2 N'
    rw [hw.2.1, hN', mul_one] at h1
    exact (le_abs_self _).trans h1
  have hℓ_leD : ℓ ≤ D := by
    have : ‖y' - w.1‖ = ℓ := by
      dsimp only [y']; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hℓ_pos, hw.2.1, mul_one]
    rw [← this]; exact hD_diam y' hy'.1 w.1 hw.1.1
  have hb := hbal w.1 w.2 hw.1 hw.2.1 hw.2.2
  dsimp only at hb
  have hℓ'_le : ℓ' ≤ C_bal * ℓ := hb.2.1
  have hℓ'_leD : ℓ' ≤ D := by
    have hw' := (inward_billiardNext hΩ hconv hw).1
    have hsp' := chordLen_spec hΩ hconv hw'.1 hw'.2.1 hw'.2.2
    have hℓ'_p : 0 < ℓ' := hsp'.1
    have hv'_n : ‖v'‖ = 1 := hw'.2.1
    have : ‖(y' + ℓ' • v') - y'‖ = ℓ' := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hℓ'_p, hv'_n, mul_one]
    rw [← this]; exact hD_diam _ hsp'.2.1.1 y' hy'.1
  have hℓ'_pos : 0 < ℓ' := (chordLen_spec hΩ hconv (inward_billiardNext hΩ hconv hw).1.1
    (inward_billiardNext hΩ hconv hw).1.2.1 (inward_billiardNext hΩ hconv hw).1.2.2).1
  -- Step 1: `⟪dy', N'⟫ = 0`, `U := projPerp w.2 dy'`, `projPerp v' dy' = reflect N' U`!
  have hdy'_ortho : ⟪dy', N'⟫ = 0 := by
    dsimp only [dy', dt]
    rw [inner_add_left, real_inner_smul_left]
    change ⟪dy + ℓ • dv, N'⟫ + (-⟪dy + ℓ • dv, N'⟫ / α') * α' = 0
    rw [div_mul_cancel₀ _ hα'_pos.ne']
    ring
  let U : V d := projPerp w.2 dy'
  have hU_eq : U = projPerp w.2 dy + ℓ • projPerp w.2 dv := by
    dsimp only [U, dy', projPerp]
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hw.2.1, one_pow, mul_one]
    module
  have hU_le : ‖U‖ ≤ adaptNormR Ω w dy dv := by
    rw [hU_eq]
    calc ‖projPerp w.2 dy + ℓ • projPerp w.2 dv‖
        ≤ ‖projPerp w.2 dy‖ + ‖ℓ • projPerp w.2 dv‖ := norm_add_le _ _
      _ = ‖projPerp w.2 dy‖ + ℓ * ‖projPerp w.2 dv‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hℓ_pos]
      _ ≤ ‖projPerp w.2 dy‖ + ℓ * ‖dv‖ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_projPerp_le hw.2.1 dv) hℓ_pos.le)
  have hproj_v' : projPerp v' dy' = reflect N' U := by
    have hinner : ⟪dy', v'⟫ = ⟪dy', w.2⟫ := by
      dsimp only [v', reflect]
      rw [inner_sub_right, real_inner_smul_right, hdy'_ortho, mul_zero, sub_zero]
    have href_dy' : reflect N' dy' = dy' := by
      dsimp only [reflect]; rw [hdy'_ortho, mul_zero, zero_smul, sub_zero]
    dsimp only [U, projPerp, reflect]
    rw [inner_sub_left, real_inner_smul_left, hdy'_ortho]
    rw [hinner]
    change dy' - ⟪dy', w.2⟫ • (w.2 - (2 * α') • N') =
      (dy' - ⟪dy', w.2⟫ • w.2) - (2 * (0 - ⟪dy', w.2⟫ * α')) • N'
    module
  have hnorm_proj_v' : ‖projPerp v' dy'‖ = ‖U‖ := by
    rw [hproj_v', norm_reflect_eq_norm hN']
  -- Step 2: Bound `‖dy'‖ ≤ (2 / α') * ‖U‖` and `|⟪w.2, dn'⟫|` via `eq:balance`!
  have hfn_norm : ‖fderiv ℝ (normal Ω) y'‖ ≤ M_c := by
    have hsd0 : |sd Ω y'| ≤ r_c := by rw [sd_boundary hy', abs_zero]; exact hr_c.le
    have hfn : fderiv ℝ (normal Ω) y' = -fderiv ℝ (gradient (sd Ω)) y' := by
      have h1 : normal Ω = -gradient (sd Ω) := rfl
      rw [h1, fderiv_neg]
    rw [hfn, norm_neg]
    exact (hcol y' hsd0).2.1
  have hdy'_norm_le : α' * ‖dy'‖ ≤ ‖U‖ := by
    -- `dy' = U + ⟪dy', w.2⟫ • w.2`; dot with `N'` gives `0 = ⟪U, N'⟫ + ⟪dy', w.2⟫ * α'`!
    -- Even better: `‖dy'‖² = ‖U‖² + ⟪dy', w.2⟫²`, and `|⟪dy', w.2⟫| * α' = |⟪U, N'⟫| ≤ ‖U‖`!
    -- Actually `U = dy' - ⟪dy', w.2⟫ • w.2`, so `⟪U, N'⟫ = -⟪dy', w.2⟫ * α'`, AND `⟪U, w.2⟫ = 0`!
    -- Since `U ⊥ w.2`, `N' = (N' - α' w.2) + α' w.2` has `‖N' - α' w.2‖ = √(1 - α'²)`,
    -- so `|⟪U, N'⟫| = |⟪U, N' - α' w.2⟫| ≤ √(1 - α'²) * ‖U‖`, hence:
    -- `α'² ‖dy'‖² = α'² ‖U‖² + (α' ⟪dy', w.2⟫)² = α'² ‖U‖² + ⟪U, N'⟫² ≤ α'² ‖U‖² + (1 - α'²) ‖U‖² = ‖U‖²`!
    have hUw : ⟪U, w.2⟫ = 0 := by
      dsimp only [U, projPerp]
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hw.2.1, one_pow, mul_one, sub_self]
    have hdy'_sq : ‖dy'‖ ^ 2 = ‖U‖ ^ 2 + ⟪dy', w.2⟫ ^ 2 := by
      dsimp only [U, projPerp]
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hw.2.1, mul_one, sq_abs, real_inner_smul_right]
      ring
    have hUN' : ⟪U, N'⟫ = -⟪dy', w.2⟫ * α' := by
      dsimp only [U, projPerp, α']
      rw [inner_sub_left, hdy'_ortho, real_inner_smul_left]; ring
    have hUN'_sq : ⟪U, N'⟫ ^ 2 ≤ (1 - α' ^ 2) * ‖U‖ ^ 2 := by
      have h1 : ⟪U, N'⟫ = ⟪U, N' - α' • w.2⟫ := by
        rw [inner_sub_right, real_inner_smul_right, hUw, mul_zero, sub_zero]
      have h2 : ‖N' - α' • w.2‖ ^ 2 = 1 - α' ^ 2 := by
        rw [norm_sub_sq_real, hN', one_pow, norm_smul, Real.norm_eq_abs, hw.2.1, mul_one, sq_abs,
          real_inner_smul_right, real_inner_comm w.2 N']
        change 1 - 2 * (α' * α') + α' ^ 2 = 1 - α' ^ 2; ring
      have h3 : |⟪U, N' - α' • w.2⟫| ^ 2 ≤ ‖U‖ ^ 2 * ‖N' - α' • w.2‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm U (N' - α' • w.2)) 2
      rw [sq_abs, h2] at h3
      rw [h1]; linarith
    have hsq : (α' * ‖dy'‖) ^ 2 ≤ ‖U‖ ^ 2 := by
      calc (α' * ‖dy'‖) ^ 2 = α' ^ 2 * ‖U‖ ^ 2 + (-⟪dy', w.2⟫ * α') ^ 2 := by rw [mul_pow, hdy'_sq]; ring
        _ = α' ^ 2 * ‖U‖ ^ 2 + ⟪U, N'⟫ ^ 2 := by rw [hUN']
        _ ≤ α' ^ 2 * ‖U‖ ^ 2 + (1 - α' ^ 2) * ‖U‖ ^ 2 := add_le_add le_rfl hUN'_sq
        _ = ‖U‖ ^ 2 := by ring
    nlinarith [mul_nonneg hα'_pos.le (norm_nonneg dy'), norm_nonneg U]
  have hdn'_le : ‖dn'‖ ≤ M_c * ‖dy'‖ :=
    (norm_projPerp_le hN' _).trans
      (((fderiv ℝ (normal Ω) y').le_opNorm dy').trans (mul_le_mul_of_nonneg_right hfn_norm (norm_nonneg dy')))
  have hα_dn'_le : 2 * α' * ‖dn'‖ ≤ 2 * M_c * ‖U‖ := by
    calc 2 * α' * ‖dn'‖ ≤ 2 * α' * (M_c * ‖dy'‖) := mul_le_mul_of_nonneg_left hdn'_le (by positivity)
      _ = 2 * M_c * (α' * ‖dy'‖) := by ring
      _ ≤ 2 * M_c * ‖U‖ := mul_le_mul_of_nonneg_left hdy'_norm_le (by positivity)
  have hinner_dn'_le : |⟪w.2, dn'⟫| ≤ (2 * C_bal + 3 * M_c * D) * ‖U‖ / ℓ := by
    let e_t : V d := tang N' w.2
    have hdn'_ortho : ⟪dn', N'⟫ = 0 := by
      dsimp only [dn', projPerp]
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hN', one_pow, mul_one, sub_self]
    have hwdn' : ⟪w.2, dn'⟫ = ⟪e_t, fderiv ℝ (normal Ω) y' dy'⟫ := by
      have hw_split : w.2 = e_t + α' • N' := by dsimp only [e_t, tang, α']; module
      rw [hw_split, inner_add_left, real_inner_smul_left, real_inner_comm dn' N', hdn'_ortho,
        mul_zero, add_zero]
      dsimp only [dn', projPerp]
      have het_N' : ⟪e_t, N'⟫ = 0 := by
        dsimp only [e_t, tang]
        rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hN', one_pow, mul_one, sub_self]
      rw [inner_sub_right, real_inner_smul_right, het_N', mul_zero, sub_zero]
    rw [hwdn']
    by_cases hα_half : α' ≤ 1 / 2
    · -- Small/moderate incidence: decompose `dy' = t • e + z` with `e = ‖e_t‖⁻¹ • e_t`!
      have het_sq : ‖e_t‖ ^ 2 = 1 - α' ^ 2 := by
        dsimp only [e_t, tang, α']
        rw [norm_sub_sq_real, hw.2.1, one_pow, norm_smul, Real.norm_eq_abs, hN', mul_one,
          sq_abs, real_inner_smul_right]; ring
      have het_ge : (1 / 2 : ℝ) ≤ ‖e_t‖ := by nlinarith [norm_nonneg e_t, het_sq, hα_half, hα'_pos]
      have het_le1 : ‖e_t‖ ≤ 1 := by nlinarith [norm_nonneg e_t, het_sq]
      let e : V d := ‖e_t‖⁻¹ • e_t
      have he1 : ‖e‖ = 1 := by
        dsimp only [e]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith),
          inv_mul_cancel₀ (by linarith)]
      have he_N' : ⟪e, N'⟫ = 0 := by
        dsimp only [e, e_t, tang]
        rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
          hN', one_pow, mul_one, sub_self, mul_zero]
      let t : ℝ := ⟪dy', e⟫
      let z : V d := dy' - t • e
      have hz_e : ⟪z, e⟫ = 0 := by
        dsimp only [z, t]; rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he1,
          one_pow, mul_one, sub_self]
      have hz_N' : ⟪z, N'⟫ = 0 := by
        dsimp only [z]; rw [inner_sub_left, hdy'_ortho, real_inner_smul_left, he_N', mul_zero, sub_zero]
      have hz_w : ⟪z, w.2⟫ = 0 := by
        have hw_sp : w.2 = ‖e_t‖ • e + α' • N' := by
          have h1 : ‖e_t‖ • e = e_t := by
            dsimp only [e]; rw [smul_smul, mul_inv_cancel₀ (by linarith only [het_ge]), one_smul]
          rw [h1]; dsimp only [e_t, tang, α']; module
        rw [hw_sp, inner_add_right, real_inner_smul_right, hz_e, mul_zero, zero_add,
          real_inner_smul_right, hz_N', mul_zero]
      have hU_sq : ‖U‖ ^ 2 = α' ^ 2 * t ^ 2 + ‖z‖ ^ 2 := by
        have hw_sp : w.2 = ‖e_t‖ • e + α' • N' := by
          have h1 : ‖e_t‖ • e = e_t := by
            dsimp only [e]; rw [smul_smul, mul_inv_cancel₀ (by linarith only [het_ge]), one_smul]
          rw [h1]; dsimp only [e_t, tang, α']; module
        have hdy'_w : ⟪dy', w.2⟫ = t * ‖e_t‖ := by
          have : dy' = t • e + z := by dsimp only [z]; module
          rw [this, inner_add_left, hz_w, add_zero, real_inner_smul_left, hw_sp, inner_add_right,
            real_inner_smul_right, real_inner_self_eq_norm_sq, he1, one_pow, mul_one,
            real_inner_smul_right, he_N', mul_zero, add_zero]
        have hdy'_sq2 : ‖dy'‖ ^ 2 = t ^ 2 + ‖z‖ ^ 2 := by
          have h1 : dy' = t • e + z := by dsimp only [z]; module
          rw [h1, norm_add_sq_real, norm_smul, Real.norm_eq_abs, he1, mul_one, sq_abs,
            real_inner_smul_left, real_inner_comm z e, hz_e, mul_zero, mul_zero, add_zero]
        have hU_sq1 : ‖U‖ ^ 2 + ⟪dy', w.2⟫ ^ 2 = ‖dy'‖ ^ 2 := by
          dsimp only [U, projPerp]
          rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hw.2.1, mul_one, sq_abs, real_inner_smul_right]
          ring
        rw [hdy'_w, hdy'_sq2, mul_pow, het_sq] at hU_sq1
        linarith
      have ht_le : |t| * α' ≤ ‖U‖ := by
        have : (|t| * α') ^ 2 ≤ ‖U‖ ^ 2 := by rw [mul_pow, sq_abs]; nlinarith [sq_nonneg ‖z‖, hU_sq]
        nlinarith [mul_nonneg (abs_nonneg t) hα'_pos.le, norm_nonneg U]
      have hz_le : ‖z‖ ≤ ‖U‖ := by nlinarith [norm_nonneg z, norm_nonneg U, sq_nonneg (α' * t), hU_sq]
      have hsplit : ⟪e_t, fderiv ℝ (normal Ω) y' dy'⟫ =
          (t / ‖e_t‖) * shape Ω y' e_t + ⟪e_t, fderiv ℝ (normal Ω) y' z⟫ := by
        have hdy'_eq : dy' = (t / ‖e_t‖) • e_t + z := by
          dsimp only [z, e]; rw [div_eq_mul_inv, mul_smul]; module
        conv_lhs => rw [hdy'_eq, map_add, map_smul, inner_add_right, real_inner_smul_right]
        rw [real_inner_comm (fderiv ℝ (normal Ω) y' e_t) e_t]; rfl
      rw [hsplit]
      have hterm1 : |(t / ‖e_t‖) * shape Ω y' e_t| ≤ 2 * C_bal * ‖U‖ / ℓ := by
        rw [abs_mul, abs_div, abs_norm, abs_of_nonneg hb.2.2.1]
        have h1 : |t| / ‖e_t‖ ≤ 2 * |t| := by
          rw [div_le_iff₀ (by linarith)]; nlinarith [abs_nonneg t, het_ge]
        calc |t| / ‖e_t‖ * shape Ω y' e_t
            ≤ (2 * |t|) * (C_bal * α' / ℓ) :=
              mul_le_mul h1 hb.2.2.2 hb.2.2.1 (by positivity)
          _ = 2 * C_bal * (|t| * α') / ℓ := by ring
          _ ≤ 2 * C_bal * ‖U‖ / ℓ :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht_le (by positivity)) hℓ_pos.le
      have hterm2 : |⟪e_t, fderiv ℝ (normal Ω) y' z⟫| ≤ M_c * D * ‖U‖ / ℓ := by
        have h1 : |⟪e_t, fderiv ℝ (normal Ω) y' z⟫| ≤ M_c * ‖U‖ := by
          calc |⟪e_t, fderiv ℝ (normal Ω) y' z⟫|
              ≤ ‖e_t‖ * ‖fderiv ℝ (normal Ω) y' z‖ := abs_real_inner_le_norm _ _
            _ ≤ 1 * (M_c * ‖z‖) :=
                mul_le_mul het_le1 (((fderiv ℝ (normal Ω) y').le_opNorm z).trans
                  (mul_le_mul_of_nonneg_right hfn_norm (norm_nonneg z))) (norm_nonneg _) zero_le_one
            _ ≤ M_c * ‖U‖ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hz_le (by linarith)
        rw [le_div_iff₀ hℓ_pos]
        calc |⟪e_t, fderiv ℝ (normal Ω) y' z⟫| * ℓ ≤ (M_c * ‖U‖) * D :=
              mul_le_mul h1 hℓ_leD hℓ_pos.le (by positivity)
          _ = M_c * D * ‖U‖ := by ring
      calc |(t / ‖e_t‖) * shape Ω y' e_t + ⟪e_t, fderiv ℝ (normal Ω) y' z⟫|
          ≤ |(t / ‖e_t‖) * shape Ω y' e_t| + |⟪e_t, fderiv ℝ (normal Ω) y' z⟫| := abs_add_le _ _
        _ ≤ 2 * C_bal * ‖U‖ / ℓ + M_c * D * ‖U‖ / ℓ := add_le_add hterm1 hterm2
        _ ≤ (2 * C_bal + 3 * M_c * D) * ‖U‖ / ℓ := by
            rw [← add_div]
            have hMD : 0 ≤ M_c * D * ‖U‖ := by positivity
            exact div_le_div_of_nonneg_right (by linarith) hℓ_pos.le
    · -- Large incidence `α' > 1/2`: `‖dy'‖ ≤ 2 * ‖U‖` directly!
      have hα_gt : 1 / 2 < α' := lt_of_not_ge hα_half
      have hdy'_le2 : ‖dy'‖ ≤ 2 * ‖U‖ := by nlinarith [hdy'_norm_le, norm_nonneg dy', hα_gt]
      have het_le1 : ‖e_t‖ ≤ 1 := by
        have hsq : ‖e_t‖ ^ 2 = 1 - α' ^ 2 := by
          dsimp only [e_t, tang, α']
          rw [norm_sub_sq_real, hw.2.1, one_pow, norm_smul, Real.norm_eq_abs, hN', mul_one,
            sq_abs, real_inner_smul_right]; ring
        nlinarith [norm_nonneg e_t, sq_nonneg α']
      have h1 : |⟪e_t, fderiv ℝ (normal Ω) y' dy'⟫| ≤ 2 * M_c * ‖U‖ := by
        calc |⟪e_t, fderiv ℝ (normal Ω) y' dy'⟫|
            ≤ ‖e_t‖ * ‖fderiv ℝ (normal Ω) y' dy'‖ := abs_real_inner_le_norm _ _
          _ ≤ 1 * (M_c * ‖dy'‖) :=
              mul_le_mul het_le1 (((fderiv ℝ (normal Ω) y').le_opNorm dy').trans
                (mul_le_mul_of_nonneg_right hfn_norm (norm_nonneg dy'))) (norm_nonneg _) zero_le_one
          _ ≤ 2 * M_c * ‖U‖ := by rw [one_mul]; nlinarith [hdy'_le2, hM_c]
      rw [le_div_iff₀ hℓ_pos]
      calc |⟪e_t, fderiv ℝ (normal Ω) y' dy'⟫| * ℓ ≤ (2 * M_c * ‖U‖) * D :=
            mul_le_mul h1 hℓ_leD hℓ_pos.le (by positivity)
        _ ≤ (2 * C_bal + 3 * M_c * D) * ‖U‖ := by
          have hCU : 0 ≤ C_bal * ‖U‖ := by positivity
          have hMDU : 0 ≤ M_c * D * ‖U‖ := by positivity
          linarith
  -- Step 3: Assemble `‖projPerp v' dy'‖ + ℓ' * ‖dv'‖ ≤ C_ad * adaptNormR Ω w dy dv`!
  have hdv'_le : ‖dv'‖ ≤ ‖dv‖ + 2 * |⟪w.2, dn'⟫| + 2 * α' * ‖dn'‖ := by
    dsimp only [dv']
    calc ‖reflect N' dv - (2 * ⟪w.2, dn'⟫) • N' - (2 * α') • dn'‖
        ≤ ‖reflect N' dv - (2 * ⟪w.2, dn'⟫) • N'‖ + ‖(2 * α') • dn'‖ := norm_sub_le _ _
      _ ≤ ‖reflect N' dv‖ + ‖(2 * ⟪w.2, dn'⟫) • N'‖ + ‖(2 * α') • dn'‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
      _ = ‖dv‖ + 2 * |⟪w.2, dn'⟫| + 2 * α' * ‖dn'‖ := by
          rw [norm_reflect_eq_norm hN', norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            hN', mul_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hα'_pos]
  have hℓ'_dv' : ℓ' * ‖dv'‖ ≤
      C_bal * (ℓ * ‖dv‖) + (C_bal * (4 * C_bal + 6 * M_c * D) + 2 * M_c * D) * ‖U‖ := by
    have h1 : ℓ' * ‖dv‖ ≤ C_bal * (ℓ * ‖dv‖) := by
      calc ℓ' * ‖dv‖ ≤ (C_bal * ℓ) * ‖dv‖ := mul_le_mul_of_nonneg_right hℓ'_le (norm_nonneg _)
        _ = C_bal * (ℓ * ‖dv‖) := by ring
    have h2 : ℓ' * (2 * |⟪w.2, dn'⟫|) ≤ C_bal * (4 * C_bal + 6 * M_c * D) * ‖U‖ := by
      calc ℓ' * (2 * |⟪w.2, dn'⟫|)
          ≤ (C_bal * ℓ) * (2 * ((2 * C_bal + 3 * M_c * D) * ‖U‖ / ℓ)) :=
            mul_le_mul hℓ'_le (mul_le_mul_of_nonneg_left hinner_dn'_le (by norm_num))
              (by positivity) (by positivity)
        _ = C_bal * (4 * C_bal + 6 * M_c * D) * ‖U‖ := by field_simp [hℓ_pos.ne']; ring
    have h3 : ℓ' * (2 * α' * ‖dn'‖) ≤ 2 * M_c * D * ‖U‖ := by
      calc ℓ' * (2 * α' * ‖dn'‖) ≤ D * (2 * M_c * ‖U‖) :=
            mul_le_mul hℓ'_leD hα_dn'_le (by positivity) (by positivity)
        _ = 2 * M_c * D * ‖U‖ := by ring
    have hmul := mul_le_mul_of_nonneg_left hdv'_le hℓ'_pos.le
    linarith only [hmul, h1, h2, h3]
  change ‖projPerp v' dy'‖ + ℓ' * ‖dv'‖ ≤ C_ad * adaptNormR Ω w dy dv
  rw [hnorm_proj_v']
  have hℓdv_le : ℓ * ‖dv‖ ≤ adaptNormR Ω w dy dv :=
    le_add_of_nonneg_left (norm_nonneg _)
  have hU_nn : 0 ≤ ‖U‖ := norm_nonneg _
  have hC1 : 1 + (C_bal * (4 * C_bal + 6 * M_c * D) + 2 * M_c * D) + C_bal ≤ C_ad := by
    dsimp only [C_ad]; nlinarith [hM_c, hD1]
  have hcomb : ‖U‖ + ℓ' * ‖dv'‖ ≤
      (1 + (C_bal * (4 * C_bal + 6 * M_c * D) + 2 * M_c * D)) * ‖U‖ + C_bal * (ℓ * ‖dv‖) := by
    linarith only [hℓ'_dv']
  have hcomb2 : (1 + (C_bal * (4 * C_bal + 6 * M_c * D) + 2 * M_c * D)) * ‖U‖ + C_bal * (ℓ * ‖dv‖) ≤
      (1 + (C_bal * (4 * C_bal + 6 * M_c * D) + 2 * M_c * D) + C_bal) * adaptNormR Ω w dy dv := by
    have hpos1 : 0 ≤ 1 + (C_bal * (4 * C_bal + 6 * M_c * D) + 2 * M_c * D) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hU_le hpos1, mul_le_mul_of_nonneg_left hℓdv_le hC_bal.le]
  have had_nn : 0 ≤ adaptNormR Ω w dy dv := add_nonneg (norm_nonneg _) (mul_nonneg hℓ_pos.le (norm_nonneg _))
  exact (hcomb.trans hcomb2).trans (mul_le_mul_of_nonneg_right hC1 had_nn)

/-- Complexified adapted-norm differential bound (`main.tex:3173`): direct 3-line corollary
of `dBR_adapted_bound` via real and imaginary parts! -/
theorem dBC_adapted_bound {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    (hconv : Convex ℝ Ω) (hana : ∀ y ∈ frontier Ω, AnalyticAt ℝ (sd Ω) y) :
    ∃ C_ad : ℝ, 1 ≤ C_ad ∧
      ∀ {w : V d × V d}, Inward Ω w →
        ∀ dy dv : CV d,
          adaptNorm Ω (billiardNext Ω w) (dBC Ω w dy dv).1 (dBC Ω w dy dv).2 ≤
            C_ad * adaptNorm Ω w dy dv := by
  obtain ⟨C₀, hC₀, hR⟩ := dBR_adapted_bound hΩ hconv hana
  refine ⟨2 * C₀, by linarith, fun {w} hw dy dv => ?_⟩
  have hw' := (inward_billiardNext hΩ hconv hw).1
  have h1 := adaptNorm_le_re_add_im hΩ hconv hw' (dBC Ω w dy dv).1 (dBC Ω w dy dv).2
  have hre1 : cRe (dBC Ω w dy dv).1 = (dBR Ω w (cRe dy) (cRe dv)).1 := cRe_r2c_add_I _ _
  have him1 : cIm (dBC Ω w dy dv).1 = (dBR Ω w (cIm dy) (cIm dv)).1 := cIm_r2c_add_I _ _
  have hre2 : cRe (dBC Ω w dy dv).2 = (dBR Ω w (cRe dy) (cRe dv)).2 := cRe_r2c_add_I _ _
  have him2 : cIm (dBC Ω w dy dv).2 = (dBR Ω w (cIm dy) (cIm dv)).2 := cIm_r2c_add_I _ _
  rw [hre1, him1, hre2, him2] at h1
  have h2 := (hR hw (cRe dy) (cRe dv)).trans
    (mul_le_mul_of_nonneg_left (adaptNormR_re_le hΩ hconv hw dy dv) (by linarith))
  have h3 := (hR hw (cIm dy) (cIm dv)).trans
    (mul_le_mul_of_nonneg_left (adaptNormR_im_le hΩ hconv hw dy dv) (by linarith))
  linarith

/-! ## 1-Variable Cauchy quadratic remainder and ray derivative identification -/

/-- 1-variable holomorphic Taylor quadratic remainder on `ball (0 : ℂ) R` (`R ≥ 2`):
uses `Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le` at order `2` + real MVT. -/
lemma cauchy_quad_remainder {d : ℕ} {R M : ℝ} (hR : 2 < R) (hM : 0 ≤ M)
    {f : ℂ → CV d} {f' : CV d}
    (hf_hol : DifferentiableOn ℂ f (ball (0 : ℂ) R))
    (hf0 : f 0 = 0)
    (hf'_eq : ∀ i : Fin d, HasDerivAt (fun ζ => f ζ i) (f' i) 0)
    (hf_bd : ∀ ζ ∈ ball (0 : ℂ) R, ‖f ζ‖ ≤ M) :
    ‖f 1 - f'‖ ≤ 8 * M / R ^ 2 := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  let g : ℂ → ℂ := fun ζ => f ζ i
  have hg_hol : DifferentiableOn ℂ g (ball (0 : ℂ) R) := (differentiableOn_cv_iff.mp hf_hol) i
  have hg0 : g 0 = 0 := by dsimp only [g]; rw [hf0]; rfl
  have hg'_eq : deriv g 0 = f' i := (hf'_eq i).deriv
  have hg_bd : ∀ ζ ∈ ball (0 : ℂ) R, ‖g ζ‖ ≤ M := fun ζ hζ =>
    (norm_le_pi_norm (f ζ) i).trans (hf_bd ζ hζ)
  -- Step 1: On `[0, 1]`, `‖iteratedDeriv 2 g (s : ℂ)‖ ≤ 8 * M / R ^ 2` via `ball (s : ℂ) (R / 2) ⊆ ball 0 R`
  have h2_le : ∀ s ∈ Icc (0 : ℝ) 1, ‖iteratedDeriv 2 g (s : ℂ)‖ ≤ 8 * M / R ^ 2 := by
    intro s hs
    have hsub : closedBall (s : ℂ) (R / 2) ⊆ ball (0 : ℂ) R := fun w hw => by
      rw [mem_closedBall, dist_eq_norm] at hw
      rw [mem_ball, dist_eq_norm, sub_zero]
      have hs_norm : ‖(s : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]; exact hs.2
      calc ‖w‖ = ‖(w - (s : ℂ)) + (s : ℂ)‖ := by ring_nf
        _ ≤ ‖w - (s : ℂ)‖ + ‖(s : ℂ)‖ := norm_add_le _ _
        _ ≤ R / 2 + 1 := add_le_add hw hs_norm
        _ < R := by linarith
    have hdiff_c : DiffContOnCl ℂ g (ball (s : ℂ) (R / 2)) := by
      have h1 := hg_hol.mono hsub
      exact ⟨h1.mono ball_subset_closedBall,
        (closure_ball (s : ℂ) (by positivity : R / 2 ≠ 0)).symm ▸ h1.continuousOn⟩
    have hsph : ∀ w ∈ sphere (s : ℂ) (R / 2), ‖g w‖ ≤ M := fun w hw =>
      hg_bd w (hsub (sphere_subset_closedBall hw))
    have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2
      (by positivity : 0 < R / 2) hdiff_c hsph
    refine hc.trans_eq ?_
    have hR0 : R ≠ 0 := by linarith
    simp only [Nat.factorial_two, Nat.cast_ofNat]
    field_simp [hR0]; ring
  -- Step 2: Real MVT on `deriv g (t : ℂ)` gives `‖deriv g (t : ℂ) - deriv g 0‖ ≤ 8 * M / R ^ 2`
  have h1_le : ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv g (t : ℂ) - deriv g 0‖ ≤ 8 * M / R ^ 2 := by
    intro t ht
    have hdiff_d : ∀ s ∈ Icc (0 : ℝ) t,
        HasDerivWithinAt (fun u : ℝ => deriv g (u : ℂ)) (iteratedDeriv 2 g (s : ℂ)) (Icc 0 t) s := by
      intro s hs
      have hs_mem : (s : ℂ) ∈ ball (0 : ℂ) R := by
        rw [mem_ball, dist_eq_norm, sub_zero, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hs.1]
        linarith [hs.2, ht.2]
      have hdg_an : AnalyticAt ℂ (deriv g) (s : ℂ) :=
        (hg_hol.analyticAt (isOpen_ball.mem_nhds hs_mem)).deriv
      have h1 : HasDerivAt (deriv g) (iteratedDeriv 2 g (s : ℂ)) (s : ℂ) := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact hdg_an.differentiableAt.hasDerivAt
      exact h1.comp_ofReal.hasDerivWithinAt
    have hbd_d : ∀ s ∈ Icc (0 : ℝ) t, ‖iteratedDeriv 2 g (s : ℂ)‖ ≤ 8 * M / R ^ 2 := fun s hs =>
      h2_le s ⟨hs.1, hs.2.trans ht.2⟩
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hdiff_d hbd_d (convex_Icc 0 t)
      (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
    have htn : ‖t - 0‖ ≤ 1 := by
      rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1]; exact ht.2
    simpa only [Complex.ofReal_zero] using hmvt.trans (mul_le_of_le_one_right (by positivity) htn)
  -- Step 3: Real MVT on `h(t) = g (t : ℂ) - (t : ℂ) * deriv g 0` gives `‖g 1 - deriv g 0‖ ≤ 8 * M / R ^ 2`
  let h : ℝ → ℂ := fun t => g (t : ℂ) - (t : ℂ) * deriv g 0
  have hh_diff : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt h (deriv g (t : ℂ) - deriv g 0) (Icc 0 1) t := by
    intro t ht
    have ht_mem : (t : ℂ) ∈ ball (0 : ℂ) R := by
      rw [mem_ball, dist_eq_norm, sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      linarith [ht.2]
    have h1 : HasDerivAt (fun u : ℝ => g (u : ℂ)) (deriv g (t : ℂ)) t :=
      (hg_hol.differentiableAt (isOpen_ball.mem_nhds ht_mem)).hasDerivAt.comp_ofReal
    have h2 : HasDerivAt (fun u : ℝ => (u : ℂ) * deriv g 0) (deriv g 0) t := by
      simpa [one_mul] using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (deriv g 0)
    exact (h1.sub h2).hasDerivWithinAt
  have hmvt2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hh_diff h1_le (convex_Icc 0 1)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hh1 : h 1 - h 0 = g 1 - f' i := by
    dsimp only [h]; rw [Complex.ofReal_one, Complex.ofReal_zero, hg0, hg'_eq]; ring
  rw [hh1] at hmvt2
  simpa [sub_zero, norm_one, mul_one, g] using hmvt2

/-- Identify the `ℂ`-derivative at `ζ = 0` of the one-step ray extension with `dBC Ω w₀ (dy, dv)`. -/
lemma deriv_one_step_ray_eq_dBC {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω) (hconv : Convex ℝ Ω)
    (cd : ComplexBoundaryData d Ω) {w₀ : V d × V d} (hw₀ : Inward Ω w₀)
    {dy dv : CV d} {R : ℝ} (hR : 0 < R)
    {T : ℂ → ℂ} {y' v' : ℂ → CV d}
    (hT_hol : DifferentiableOn ℂ T (ball (0 : ℂ) R))
    (hy'_hol : DifferentiableOn ℂ y' (ball (0 : ℂ) R))
    (hT0 : T 0 = (chordLen Ω w₀.1 w₀.2 : ℂ))
    (hy'_eq : ∀ ζ ∈ ball (0 : ℂ) R, y' ζ = (r2c w₀.1 + ζ • dy) + T ζ • (r2c w₀.2 + ζ • dv))
    (hv'_eq : ∀ ζ ∈ ball (0 : ℂ) R, v' ζ = reflectC (cd.nC (y' ζ)) (r2c w₀.2 + ζ • dv))
    (hy'_in : ∀ ζ ∈ ball (0 : ℂ) R, y' ζ ∈ ball (r2c (billiardNext Ω w₀).1) cd.δ_c)
    (hr'_zero : ∀ ζ ∈ ball (0 : ℂ) R, cd.rC (y' ζ) = 0) :
    (∀ i : Fin d, HasDerivAt (fun ζ => (y' ζ - r2c (billiardNext Ω w₀).1) i)
      ((dBC Ω w₀ dy dv).1 i) 0) ∧
    (∀ i : Fin d, HasDerivAt (fun ζ => (v' ζ - r2c (billiardNext Ω w₀).2) i)
      ((dBC Ω w₀ dy dv).2 i) 0) := by
  let ℓ := chordLen Ω w₀.1 w₀.2
  let w₁ := billiardNext Ω w₀
  let y₁ := w₁.1
  let N₁ := normal Ω y₁
  let α₁ := ⟪w₀.2, N₁⟫
  have hw₁ : Inward Ω w₁ := (inward_billiardNext hΩ hconv hw₀).1
  have hy₁ : y₁ ∈ frontier Ω := hw₁.1
  have hα₁_pos : 0 < α₁ := (chordLen_spec hΩ hconv hw₀.1 hw₀.2.1 hw₀.2.2).2.2.2.2
  have hN₁ : ‖N₁‖ = 1 := normal_norm hΩ hy₁
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hR
  have hT_d : HasDerivAt T (deriv T 0) 0 :=
    (hT_hol.differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasDerivAt
  have hy'_0 : y' 0 = r2c y₁ := by
    rw [hy'_eq 0 h0_mem, zero_smul, add_zero, zero_smul, add_zero, hT0, ← r2c_smul, ← r2c_add]; rfl
  -- Derivative of `y'` at `0` in terms of `T' := deriv T 0`
  let dy'_raw : CV d := dy + (ℓ : ℂ) • dv + deriv T 0 • r2c w₀.2
  have hy'_deriv_raw : ∀ i : Fin d, HasDerivAt (fun ζ => y' ζ i) (dy'_raw i) 0 := by
    intro i
    have hev : (fun ζ => y' ζ i) =ᶠ[𝓝 (0 : ℂ)]
        fun ζ => (r2c w₀.1 i + ζ * dy i) + T ζ * (r2c w₀.2 i + ζ * dv i) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds h0_mem) fun ζ hζ => by
        simp only [hy'_eq ζ hζ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : HasDerivAt (fun ζ : ℂ => r2c w₀.1 i + ζ * dy i) (dy i) 0 := by
      simpa [one_mul] using (hasDerivAt_id (0 : ℂ) |>.mul_const (dy i)).const_add (r2c w₀.1 i)
    have h2 : HasDerivAt (fun ζ : ℂ => r2c w₀.2 i + ζ * dv i) (dv i) 0 := by
      simpa [one_mul] using (hasDerivAt_id (0 : ℂ) |>.mul_const (dv i)).const_add (r2c w₀.2 i)
    have hprod := hT_d.mul h2
    have hsum := h1.add hprod
    refine (hsum.congr_of_eventuallyEq hev).congr_deriv ?_
    simp only [dy'_raw, hT0, zero_mul, add_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  -- Differentiate `cd.rC (y' ζ) = 0` at `0` to solve for `deriv T 0`!
  have hrC_d0 : HasDerivAt (fun ζ => cd.rC (y' ζ)) (cdot (cd.gC (r2c y₁)) dy'_raw) 0 := by
    have hγd : ∀ ζ ∈ ball (0 : ℂ) R, ∀ i : Fin d,
        HasDerivAt (fun w => y' w i) (deriv (fun w => y' w i) ζ) ζ :=
      fun ζ hζ i => ((differentiableOn_cv_iff.mp hy'_hol i).differentiableAt
        (isOpen_ball.mem_nhds hζ)).hasDerivAt
    have hd := cd.rC_deriv isOpen_ball (fun ζ hζ => ⟨y₁, hy₁, hy'_in ζ hζ⟩) hγd 0 h0_mem
    rw [hy'_0] at hd
    have hdeq : (fun i : Fin d => deriv (fun w => y' w i) 0) = dy'_raw :=
      funext fun i => (hy'_deriv_raw i).deriv
    rwa [hdeq] at hd
  have hrC_zero_d0 : HasDerivAt (fun ζ => cd.rC (y' ζ)) 0 0 :=
    (hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds h0_mem) fun ζ hζ => hr'_zero ζ hζ)
  have hcdot_zero : cdot (cd.gC (r2c y₁)) dy'_raw = 0 := hrC_d0.unique hrC_zero_d0
  have hgC_y1 : cd.gC (r2c y₁) = -r2c N₁ := by
    rw [cd.real_gC y₁ ⟨y₁, hy₁, by simpa using cd.hδ_c⟩, ← r2c_neg]
    congr 1; unfold N₁ normal; rw [neg_neg]
  rw [hgC_y1] at hcdot_zero
  have hN1_dot : cdot (r2c N₁) dy'_raw = 0 := by
    have h1 : cdot (-r2c N₁) dy'_raw = -cdot (r2c N₁) dy'_raw := by
      unfold cdot; simp [neg_mul]
    rw [h1] at hcdot_zero; exact neg_eq_zero.mp hcdot_zero
  have hT'_eq : deriv T 0 = -cdot (r2c N₁) (dy + (ℓ : ℂ) • dv) / (α₁ : ℂ) := by
    have hexp : cdot (r2c N₁) dy'_raw =
        cdot (r2c N₁) (dy + (ℓ : ℂ) • dv) + deriv T 0 * (α₁ : ℂ) := by
      dsimp only [dy'_raw]
      rw [cdot_add_right, cdot_smul_right, cdot_r2c, real_inner_comm w₀.2 N₁]
    rw [hexp] at hN1_dot
    have hne : (α₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα₁_pos.ne'
    apply eq_div_of_mul_eq hne
    linear_combination hN1_dot
  -- Confirm `dy'_raw = (dBC Ω w₀ dy dv).1`!
  have hdy'_eq_dBC : dy'_raw = (dBC Ω w₀ dy dv).1 := by
    have hdt_re : (deriv T 0).re = -⟪cRe dy + ℓ • cRe dv, N₁⟫ / α₁ := by
      rw [hT'_eq, Complex.div_ofReal_re, Complex.neg_re, cdot_add_right, cdot_smul_right,
        cdot_r2c_re_im, cdot_r2c_re_im, inner_add_left, real_inner_smul_left,
        real_inner_comm (cRe dy) N₁, real_inner_comm (cRe dv) N₁]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    have hdt_im : (deriv T 0).im = -⟪cIm dy + ℓ • cIm dv, N₁⟫ / α₁ := by
      rw [hT'_eq, Complex.div_ofReal_im, Complex.neg_im, cdot_add_right, cdot_smul_right,
        cdot_r2c_re_im, cdot_r2c_re_im, inner_add_left, real_inner_smul_left,
        real_inner_comm (cIm dy) N₁, real_inner_comm (cIm dv) N₁]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, one_mul, add_zero, zero_add]
    funext i
    apply Complex.ext
    · simp only [dy'_raw, dBC, dBR, Pi.add_apply, Pi.smul_apply, smul_eq_mul, r2c, cRe,
        Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, hdt_re]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rfl
    · simp only [dy'_raw, dBC, dBR, Pi.add_apply, Pi.smul_apply, smul_eq_mul, r2c, cIm,
        Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_zero, zero_mul, one_mul, add_zero, zero_add, hdt_im]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rfl
  have hy'_d : ∀ i : Fin d, HasDerivAt (fun ζ => (y' ζ - r2c y₁) i) ((dBC Ω w₀ dy dv).1 i) 0 := by
    intro i
    rw [← hdy'_eq_dBC]
    simpa using (hy'_deriv_raw i).sub_const (r2c y₁ i)
  -- Step 2: Differentiate `cd.gC (y' ζ)` and `cd.nC (y' ζ)` at `ζ = 0`!
  let dg' : CV d := fun i => ∑ j : Fin d, cd.hC (r2c y₁) i j * dy'_raw j
  have hgC_d0 : ∀ i : Fin d, HasDerivAt (fun ζ => cd.gC (y' ζ) i) (dg' i) 0 := by
    intro i
    have hγd : ∀ ζ ∈ ball (0 : ℂ) R, ∀ k : Fin d,
        HasDerivAt (fun w => y' w k) (deriv (fun w => y' w k) ζ) ζ :=
      fun ζ hζ k => ((differentiableOn_cv_iff.mp hy'_hol k).differentiableAt
        (isOpen_ball.mem_nhds hζ)).hasDerivAt
    have hd := cd.gC_deriv isOpen_ball (fun ζ hζ => ⟨y₁, hy₁, hy'_in ζ hζ⟩) hγd 0 h0_mem i
    rw [hy'_0] at hd
    have hdeq : ∀ j : Fin d, deriv (fun w => y' w j) 0 = dy'_raw j := fun j => (hy'_deriv_raw j).deriv
    simpa only [hdeq, dg'] using hd
  -- `dg' = -(r2c (fderiv (normal Ω) y₁ (cRe dy'_raw)) + I • r2c (fderiv (normal Ω) y₁ (cIm dy'_raw)))`
  have hdg'_eq : ∀ x : V d, (fun i : Fin d => ∑ j : Fin d, cd.hC (r2c y₁) i j * r2c x j) =
      -r2c (fderiv ℝ (normal Ω) y₁ x) := by
    intro x
    funext i
    have hfn : fderiv ℝ (normal Ω) y₁ x = -fderiv ℝ (gradient (sd Ω)) y₁ x := by
      have h1 : normal Ω = -gradient (sd Ω) := rfl
      rw [h1, fderiv_neg]; rfl
    have hx_exp : x = ∑ j : Fin d, x j • axis j := by
      ext k
      simp [WithLp.ofLp_sum, Finset.sum_apply, axis, EuclideanSpace.single,
        Pi.single_apply]
    have hfx : fderiv ℝ (gradient (sd Ω)) y₁ x i =
        ∑ j : Fin d, fderiv ℝ (gradient (sd Ω)) y₁ (axis j) i * x j := by
      conv_lhs => rw [hx_exp, map_sum]
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, PiLp.smul_apply, smul_eq_mul, mul_comm]
    simp only [Pi.neg_apply, r2c, hfn, PiLp.neg_apply, Complex.ofReal_neg, neg_neg, hfx,
      Complex.ofReal_sum, Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cd.real_hC y₁ hy₁ i j]
  -- Differentiate `s(ζ) := (csqrt (cdot (cd.gC (y' ζ)) (cd.gC (y' ζ))))⁻¹` at `ζ = 0`!
  have hsq_d0 : HasDerivAt (fun ζ => cdot (cd.gC (y' ζ)) (cd.gC (y' ζ)))
      (2 * cdot (cd.gC (r2c y₁)) dg') 0 := by
    have h1 : (fun ζ => cdot (cd.gC (y' ζ)) (cd.gC (y' ζ))) =
        fun ζ => ∑ i : Fin d, cd.gC (y' ζ) i * cd.gC (y' ζ) i := rfl
    rw [h1]
    have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin d)))
      (fun i _ => (hgC_d0 i).mul (hgC_d0 i))
    refine hsum.congr_deriv ?_
    rw [hy'_0]
    unfold cdot
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hsq_0 : cdot (cd.gC (y' 0)) (cd.gC (y' 0)) = 1 := by
    rw [hy'_0, hgC_y1]
    have : cdot (-r2c N₁) (-r2c N₁) = cdot (r2c N₁) (r2c N₁) := by unfold cdot; simp
    rw [this, cdot_r2c, real_inner_self_eq_norm_sq, hN₁, one_pow, Complex.ofReal_one]
  have hcsqrt_d0 : HasDerivAt (fun ζ => (csqrt (cdot (cd.gC (y' ζ)) (cd.gC (y' ζ))))⁻¹)
      (cdot (r2c N₁) dg') 0 := by
    have h1 : HasDerivAt csqrt ((2 * csqrt 1)⁻¹) (cdot (cd.gC (y' 0)) (cd.gC (y' 0))) := by
      rw [hsq_0]; exact hasDerivAt_csqrt (mem_ball_self (by norm_num))
    have hcs1 : csqrt 1 = 1 := by
      rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by simp, csqrt_ofReal zero_lt_one, Real.sqrt_one, Complex.ofReal_one]
    have hcomp := h1.comp 0 hsq_d0
    have hinv := hcomp.inv (by dsimp only [Function.comp_apply]; rw [hsq_0, hcs1]; exact one_ne_zero)
    refine hinv.congr_deriv ?_
    dsimp only [Function.comp_apply]
    rw [hsq_0, hcs1, hgC_y1]
    have : cdot (-r2c N₁) dg' = -cdot (r2c N₁) dg' := by unfold cdot; simp [neg_mul]
    rw [this]; ring
  let dn'_C : CV d := projPerpC N₁ (-dg')
  have hnC_d0 : ∀ i : Fin d, HasDerivAt (fun ζ => cd.nC (y' ζ) i) (dn'_C i) 0 := by
    intro i
    have heq : (fun ζ => cd.nC (y' ζ) i) =
        fun ζ => -((csqrt (cdot (cd.gC (y' ζ)) (cd.gC (y' ζ))))⁻¹ * cd.gC (y' ζ) i) :=
      funext fun ζ => by rw [cd.nC_eq]; simp
    rw [heq]
    have h1 := (hcsqrt_d0.mul (hgC_d0 i)).neg
    refine h1.congr_deriv ?_
    have hcs1 : csqrt (cdot (cd.gC (y' 0)) (cd.gC (y' 0))) = 1 := by
      rw [hsq_0, show (1 : ℂ) = ((1 : ℝ) : ℂ) by simp, csqrt_ofReal zero_lt_one, Real.sqrt_one, Complex.ofReal_one]
    rw [hcs1, inv_one, hy'_0, hgC_y1]
    have hcdot_neg : cdot (r2c N₁) (-dg') = -cdot (r2c N₁) dg' := by unfold cdot; simp [mul_neg]
    simp only [dn'_C, projPerpC, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, hcdot_neg]
    ring
  -- Check `dn'_C = r2c (projPerp N₁ (fderiv (normal Ω) y₁ (cRe dy'_raw))) + I • r2c (...)`
  have hdn'_C_eq : dn'_C =
      r2c (projPerp N₁ (fderiv ℝ (normal Ω) y₁ (cRe dy'_raw))) +
        Complex.I • r2c (projPerp N₁ (fderiv ℝ (normal Ω) y₁ (cIm dy'_raw))) := by
    have hdg_split : -dg' =
        r2c (fderiv ℝ (normal Ω) y₁ (cRe dy'_raw)) +
          Complex.I • r2c (fderiv ℝ (normal Ω) y₁ (cIm dy'_raw)) := by
      have h1 : dg' = -r2c (fderiv ℝ (normal Ω) y₁ (cRe dy'_raw)) +
          Complex.I • (-r2c (fderiv ℝ (normal Ω) y₁ (cIm dy'_raw))) := by
        rw [← hdg'_eq (cRe dy'_raw), ← hdg'_eq (cIm dy'_raw)]
        funext i
        dsimp only [dg']
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj := congrFun (eq_r2c_re_add_I_im dy'_raw) j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj
        conv_lhs => rw [hj]
        ring
      rw [h1]; funext i; simp; ring
    rw [eq_r2c_re_add_I_im dn'_C]
    dsimp only [dn'_C]
    rw [cRe_projPerpC, cIm_projPerpC, hdg_split, cRe_r2c_add_I, cIm_r2c_add_I]
  -- Finally differentiate `v' ζ = reflectC (cd.nC (y' ζ)) (r2c w₀.2 + ζ • dv)` at `ζ = 0`!
  refine ⟨hy'_d, fun i => ?_⟩
  let v_in : ℂ → CV d := fun ζ => r2c w₀.2 + ζ • dv
  have hv_in_d : ∀ j : Fin d, HasDerivAt (fun ζ => v_in ζ j) (dv j) 0 := fun j => by
    simpa [v_in, one_mul] using (hasDerivAt_id (0 : ℂ) |>.mul_const (dv j)).const_add (r2c w₀.2 j)
  have hv_in_0 : v_in 0 = r2c w₀.2 := by funext j; simp [v_in]
  have hnC_0 : cd.nC (y' 0) = r2c N₁ := by rw [hy'_0, cd.real_nC y₁ hy₁]
  have hdot_d : HasDerivAt (fun ζ => cdot (v_in ζ) (cd.nC (y' ζ)))
      (cdot dv (r2c N₁) + cdot (r2c w₀.2) dn'_C) 0 := by
    have h1 : (fun ζ => cdot (v_in ζ) (cd.nC (y' ζ))) =
        fun ζ => ∑ j : Fin d, v_in ζ j * cd.nC (y' ζ) j := rfl
    rw [h1]
    have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin d)))
      (fun j _ => (hv_in_d j).mul (hnC_d0 j))
    refine hsum.congr_deriv ?_
    rw [hv_in_0, hnC_0]
    unfold cdot
    rw [← Finset.sum_add_distrib]
  have hv'_ev : (fun ζ => (v' ζ - r2c w₁.2) i) =ᶠ[𝓝 (0 : ℂ)]
      fun ζ => (v_in ζ i - (2 * cdot (v_in ζ) (cd.nC (y' ζ))) * cd.nC (y' ζ) i) - r2c w₁.2 i :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds h0_mem) fun ζ hζ => by
      simp [hv'_eq ζ hζ, reflectC, v_in]
  have hterm_d := ((hdot_d.const_mul (2 : ℂ)).mul (hnC_d0 i))
  have hfull_d := ((hv_in_d i).sub hterm_d).sub_const (r2c w₁.2 i)
  refine (hfull_d.congr_of_eventuallyEq hv'_ev).congr_deriv ?_
  rw [hv_in_0, hnC_0, cdot_r2c]
  change dv i - (2 * (cdot dv (r2c N₁) + cdot (r2c w₀.2) dn'_C) * r2c N₁ i +
      2 * (α₁ : ℂ) * dn'_C i) = (dBC Ω w₀ dy dv).2 i
  have hre_dy' : cRe dy'_raw = (dBR Ω w₀ (cRe dy) (cRe dv)).1 := by
    rw [hdy'_eq_dBC]; exact cRe_r2c_add_I _ _
  have him_dy' : cIm dy'_raw = (dBR Ω w₀ (cIm dy) (cIm dv)).1 := by
    rw [hdy'_eq_dBC]; exact cIm_r2c_add_I _ _
  rw [hdn'_C_eq, hre_dy', him_dy']
  have hdot_dv : cdot dv (r2c N₁) = (⟪cRe dv, N₁⟫ : ℂ) + Complex.I * (⟪cIm dv, N₁⟫ : ℂ) := by
    rw [cdot_comm, cdot_r2c_re_im, real_inner_comm N₁, real_inner_comm N₁]
  have hdot_dn : cdot (r2c w₀.2)
      (r2c (projPerp N₁ (fderiv ℝ (normal Ω) y₁ (dBR Ω w₀ (cRe dy) (cRe dv)).1)) +
        Complex.I • r2c (projPerp N₁ (fderiv ℝ (normal Ω) y₁ (dBR Ω w₀ (cIm dy) (cIm dv)).1))) =
      (⟪w₀.2, projPerp N₁ (fderiv ℝ (normal Ω) y₁ (dBR Ω w₀ (cRe dy) (cRe dv)).1)⟫ : ℂ) +
        Complex.I * (⟪w₀.2, projPerp N₁ (fderiv ℝ (normal Ω) y₁ (dBR Ω w₀ (cIm dy) (cIm dv)).1)⟫ : ℂ) := by
    rw [cdot_add_right, cdot_smul_right, cdot_r2c, cdot_r2c]
  rw [hdot_dv, hdot_dn]
  apply Complex.ext
  · simp only [dBC, dBR, reflect, r2c, cRe, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, sub_zero, add_zero, zero_add, one_mul, Complex.re_ofNat,
      Complex.im_ofNat, PiLp.sub_apply, PiLp.smul_apply]
    dsimp only [α₁, N₁, y₁, w₁, billiardNext]
    ring
  · simp only [dBC, dBR, reflect, r2c, cIm, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.add_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, one_mul, sub_zero, add_zero, zero_add, Complex.re_ofNat,
      Complex.im_ofNat, PiLp.sub_apply, PiLp.smul_apply]
    dsimp only [α₁, N₁, y₁, w₁, billiardNext]
    ring

/-! ## Euclidean control from adapted norm on `{cd.rC = 0}` and linear-exponent iteration -/

/-- On the complex boundary `{cd.rC y = 0}`, small Euclidean position deviation `‖dy‖`
is controlled by `(C / α) * cNorm2 (projPerpC v dy)` (`main.tex:3171-3172`). -/
lemma norm_dy_le_of_rC_zero {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    (cd : ComplexBoundaryData d Ω) {w : V d × V d} (hw : Inward Ω w) {y : CV d}
    (hy_in : y ∈ ball (r2c w.1) cd.δ_c) (hy_r0 : cd.rC y = 0)
    (hy_small : ‖y - r2c w.1‖ ≤ inc Ω w / (2 * ((d : ℝ) ^ 2 * cd.M_c))) :
    ‖y - r2c w.1‖ ≤ (2 * (1 + Real.sqrt d) / inc Ω w) * cNorm2 (projPerpC w.2 (y - r2c w.1)) := by
  set dy := y - r2c w.1
  set α := inc Ω w
  have hα_pos : 0 < α := inc_pos_of_inward hw
  have hα_le1 : α ≤ 1 := inc_le_one hΩ hw
  have hM : 1 ≤ cd.M_c := cd.hM_c
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by have := hΩ.1; omega)
  have hsqd : (1 : ℝ) ≤ Real.sqrt d := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ d by have := hΩ.1; omega))
  -- From `rC_taylor_err`: `‖cdot (r2c (normal Ω w.1)) dy‖ ≤ d^2 * M_c * ‖dy‖^2`!
  have htay := rC_taylor_err cd hw.1 (mem_ball_self cd.hδ_c) hy_in
  rw [hy_r0, cd.real_rC w.1 ⟨w.1, hw.1, by simpa using cd.hδ_c⟩, sd_boundary hw.1,
    Complex.ofReal_zero, sub_zero, zero_sub, norm_neg,
    cd.real_gC w.1 ⟨w.1, hw.1, by simpa using cd.hδ_c⟩] at htay
  have hN_dot_le : ‖cdot (r2c (normal Ω w.1)) dy‖ ≤ (d : ℝ) ^ 2 * cd.M_c * ‖dy‖ ^ 2 := by
    have h1 : cdot (r2c (normal Ω w.1)) dy = -cdot (r2c (gradient (sd Ω) w.1)) dy := by
      unfold normal; rw [r2c_neg]; unfold cdot; simp [neg_mul]
    rw [h1, norm_neg]
    have hd1 : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith [show (1 : ℝ) ≤ (d : ℝ) by exact_mod_cast (show 1 ≤ d by have := hΩ.1; omega)]
    exact htay.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd1 (by linarith)) (sq_nonneg _))
  -- Split `dy = projPerpC w.2 dy + c • r2c w.2` with `c = cdot (r2c w.2) dy`
  let c : ℂ := cdot (r2c w.2) dy
  have hsplit : dy = projPerpC w.2 dy + c • r2c w.2 := by
    unfold projPerpC; funext i; simp [c]
  have hdot_split : cdot (r2c (normal Ω w.1)) dy =
      cdot (r2c (normal Ω w.1)) (projPerpC w.2 dy) - (α : ℂ) * c := by
    conv_lhs => rw [hsplit]
    rw [cdot_add_right, cdot_smul_right, cdot_r2c, real_inner_comm w.2 (normal Ω w.1)]
    have hα_eq : ⟪w.2, normal Ω w.1⟫ = -α := by dsimp only [α, inc]; ring
    rw [hα_eq, Complex.ofReal_neg]; ring
  have hN_proj_le : ‖cdot (r2c (normal Ω w.1)) (projPerpC w.2 dy)‖ ≤
      Real.sqrt d * cNorm2 (projPerpC w.2 dy) := by
    -- By Cauchy–Schwarz on `Fin d`, `|∑ N_i u_i| ≤ ‖N‖_2 * ‖u‖_2 = 1 * cNorm2 u ≤ √d * cNorm2 u`!
    have hcs : ‖cdot (r2c (normal Ω w.1)) (projPerpC w.2 dy)‖ ≤ cNorm2 (projPerpC w.2 dy) := by
      have h1 := norm_inner_le_norm (𝕜 := ℂ)
        (WithLp.toLp 2 (r2c (normal Ω w.1)) : EuclideanSpace ℂ (Fin d))
        (WithLp.toLp 2 (projPerpC w.2 dy) : EuclideanSpace ℂ (Fin d))
      have hin : inner ℂ (WithLp.toLp 2 (r2c (normal Ω w.1)) : EuclideanSpace ℂ (Fin d))
          (WithLp.toLp 2 (projPerpC w.2 dy)) = cdot (r2c (normal Ω w.1)) (projPerpC w.2 dy) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, r2c, Pi.star_apply, Complex.star_def, Complex.conj_ofReal, cdot]
        refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hin] at h1
      have hN2 : ‖(WithLp.toLp 2 (r2c (normal Ω w.1)) : EuclideanSpace ℂ (Fin d))‖ = 1 := by
        change cNorm2 (r2c (normal Ω w.1)) = 1
        rw [cNorm2_r2c, normal_norm hΩ hw.1]
      rw [hN2, one_mul] at h1
      exact h1
    exact hcs.trans (le_mul_of_one_le_left (cNorm2_nonneg _) hsqd)
  have hαc_le : α * ‖c‖ ≤ Real.sqrt d * cNorm2 (projPerpC w.2 dy) + (d : ℝ) ^ 2 * cd.M_c * ‖dy‖ ^ 2 := by
    have h1 : (α : ℂ) * c = cdot (r2c (normal Ω w.1)) (projPerpC w.2 dy) -
        cdot (r2c (normal Ω w.1)) dy := by linear_combination hdot_split
    have h2 : α * ‖c‖ = ‖(α : ℂ) * c‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα_pos]
    rw [h2, h1]
    exact (norm_sub_le _ _).trans (add_le_add hN_proj_le hN_dot_le)
  have hdy_tri : ‖dy‖ ≤ cNorm2 (projPerpC w.2 dy) + ‖c‖ := by
    conv_lhs => rw [hsplit]
    calc ‖projPerpC w.2 dy + c • r2c w.2‖
        ≤ ‖projPerpC w.2 dy‖ + ‖c • r2c w.2‖ := norm_add_le _ _
      _ ≤ cNorm2 (projPerpC w.2 dy) + ‖c‖ * 1 := by
          apply add_le_add (norm_le_cNorm2 _)
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left ((norm_r2c_le w.2).trans hw.2.1.le) (norm_nonneg _)
      _ = cNorm2 (projPerpC w.2 dy) + ‖c‖ := by ring
  have hα_dy_le : α * ‖dy‖ ≤ (1 + Real.sqrt d) * cNorm2 (projPerpC w.2 dy) + (α / 2) * ‖dy‖ := by
    have hquad : (d : ℝ) ^ 2 * cd.M_c * ‖dy‖ ^ 2 ≤ (α / 2) * ‖dy‖ := by
      have h1 : (d : ℝ) ^ 2 * cd.M_c * ‖dy‖ ≤ α / 2 := by
        have hpos : (0 : ℝ) < (d : ℝ) ^ 2 * cd.M_c := by positivity
        have hm := mul_le_mul_of_nonneg_left hy_small hpos.le
        have hrhs : (d : ℝ) ^ 2 * cd.M_c * (α / (2 * ((d : ℝ) ^ 2 * cd.M_c))) = α / 2 := by
          field_simp [hpos.ne']
        linarith
      calc (d : ℝ) ^ 2 * cd.M_c * ‖dy‖ ^ 2 = ((d : ℝ) ^ 2 * cd.M_c * ‖dy‖) * ‖dy‖ := by ring
        _ ≤ (α / 2) * ‖dy‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left hdy_tri hα_pos.le
    have hα_cN : α * cNorm2 (projPerpC w.2 dy) ≤ 1 * cNorm2 (projPerpC w.2 dy) :=
      mul_le_mul_of_nonneg_right hα_le1 (cNorm2_nonneg _)
    linarith only [hmul, hαc_le, hquad, hα_cN]
  rw [div_mul_eq_mul_div, le_div_iff₀' hα_pos]
  linarith only [hα_dy_le]

set_option maxHeartbeats 1200000 in
/-- Main linear-exponent complex neighborhood extension theorem (`main.tex §15.3`, eq. `eq:radius`):
for EVERY convex real-analytic domain `Ω` (INCLUDING domains with zero curvature!),
`F_q = B^q - id` extends holomorphically to complex balls of radius `exp (-C_ext * L)`
(exponent `1`, NOT `L ^ 2`!) with a uniform bound `M_bd` independent of `L, q, w₀`. -/
theorem iterate_complex_extension_linear {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    (hconv : Convex ℝ Ω) (hana : ∀ y ∈ frontier Ω, AnalyticAt ℝ (sd Ω) y)
    (cd : ComplexBoundaryData d Ω) {K₀ : ℝ} (hK₀ : 0 < K₀) :
    ∃ (C_ext M_bd : ℝ), 1 ≤ C_ext ∧ 1 ≤ M_bd ∧
      ∀ (L q : ℕ), 1 ≤ L → q ≤ L →
        ∀ {w₀ : V d × V d}, Inward Ω w₀ → Real.exp (-K₀ * (L : ℝ)) ≤ inc Ω w₀ →
        ∀ {U : Set ℂ} {y v : ℂ → CV d}, IsOpen U →
          DifferentiableOn ℂ y U → DifferentiableOn ℂ v U →
          (∀ z ∈ U, cd.rC (y z) = 0) →
          (∀ z ∈ U, ‖y z - r2c w₀.1‖ < Real.exp (-C_ext * (L : ℝ))) →
          (∀ z ∈ U, ‖v z - r2c w₀.2‖ < Real.exp (-C_ext * (L : ℝ))) →
          ∃ y_q v_q : ℂ → CV d,
            DifferentiableOn ℂ y_q U ∧ DifferentiableOn ℂ v_q U ∧
            (∀ z ∈ U, ‖y_q z - y z‖ ≤ M_bd ∧ ‖v_q z - v z‖ ≤ M_bd) ∧
            (∀ z ∈ U, ∀ w : V d × V d, Inward Ω w →
              y z = r2c w.1 → v z = r2c w.2 →
              y_q z = r2c (billiardIter Ω q w).1 ∧ v_q z = r2c (billiardIter Ω q w).2) := by
  obtain ⟨RΩ, hRΩ⟩ := hΩ.2.2.2.1.subset_closedBall (0 : V d)
  let D : ℝ := max 1 (2 * RΩ)
  have hD1 : 1 ≤ D := le_max_left _ _
  have hD_diam : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖x - y‖ ≤ D := fun x hx y hy => by
    have hcl : closure Ω ⊆ closedBall (0 : V d) RΩ := closure_minimal hRΩ isClosed_closedBall
    have h1 : ‖x‖ ≤ RΩ := by simpa [mem_closedBall_zero_iff] using hcl hx
    have h2 : ‖y‖ ≤ RΩ := by simpa [mem_closedBall_zero_iff] using hcl hy
    exact (norm_sub_le x y).trans (by dsimp only [D]; linarith [le_max_right (1 : ℝ) (2 * RΩ)])
  let M_bd : ℝ := D + 4
  have hM_bd : 1 ≤ M_bd := by dsimp only [M_bd]; linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by have := hΩ.1; omega)
  have hsqd : (1 : ℝ) ≤ Real.sqrt d := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ d by have := hΩ.1; omega))
  obtain ⟨k₀, c₁, C₁, c₂, C₂, hk₀, hc₁, hC₁, hc₂, hC₂, hcomp⟩ := chord_comparable_bounds hΩ hconv hana
  obtain ⟨c_in, c_t, C_step, hc_in, hc_t, hC_step, hstep_gen⟩ :=
    one_step_complex_general_explicit hΩ hconv hana cd
  obtain ⟨C_ad, hC_ad, hdBC_bd⟩ := dBC_adapted_bound hΩ hconv hana
  let c₂' : ℝ := min 1 c₂
  have hc₂' : 0 < c₂' := lt_min one_pos hc₂
  have hc₂'_le1 : c₂' ≤ 1 := min_le_left _ _
  let K₁ : ℝ := K₀ + max 0 (Real.log c₂'⁻¹) + 1
  have hK₁ : 1 ≤ K₁ := by dsimp only [K₁]; linarith [hK₀, le_max_left (0 : ℝ) (Real.log c₂'⁻¹)]
  -- Uniform constants converting between Euclidean norm and adapted norm on the cap `inc ≥ exp(-K₁ L)`
  let E_fac : ℝ := max (2 * (1 + Real.sqrt d)) c₁⁻¹
  have hE_fac : 1 ≤ E_fac := le_trans (by linarith) (le_max_left _ _)
  let r_small_c : ℝ := min 1 (min cd.δ_c (min (c_in / 4) (1 / (2 * ((d : ℝ) ^ 2 * cd.M_c)))))
  have hr_small_c : 0 < r_small_c := by
    have := cd.hδ_c; have := cd.hM_c
    dsimp only [r_small_c]
    exact lt_min one_pos (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  let A_rad : ℝ := 2 * K₁ + max 0 (Real.log r_small_c⁻¹) + 1
  let A_euc : ℝ := K₁ + max 0 (Real.log E_fac) + 1
  let Q_const : ℝ := 16 * (1 + D) * Real.sqrt d * C_step
  have hQ_const : 1 ≤ Q_const := by
    have h1 : 1 ≤ 16 * (1 + D) := by linarith
    have h2 : 1 ≤ Real.sqrt d * C_step := by nlinarith [hsqd, hC_step]
    dsimp only [Q_const]
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (16 * (1 + D)) * (Real.sqrt d * C_step) := mul_le_mul h1 h2 zero_le_one (by linarith)
      _ = 16 * (1 + D) * Real.sqrt d * C_step := by ring
  let A_quad : ℝ := 2 * A_euc + A_rad + K₁ + max 0 (Real.log Q_const) + 2
  let C_growth : ℝ := 2 * C_ad
  have hC_growth : 2 ≤ C_growth := by dsimp only [C_growth]; linarith
  let A_t : ℝ := A_rad + A_euc + A_quad + 2
  let A_init : ℝ := A_t + Real.log C_growth + max 0 (Real.log ((1 + D) * Real.sqrt d)) + 2
  have hA_init : 1 ≤ A_init := by
    have hlogG : 0 ≤ Real.log C_growth := Real.log_nonneg (by linarith)
    have hA_rad0 : 0 ≤ A_rad := by dsimp only [A_rad]; linarith [hK₁, le_max_left (0 : ℝ) (Real.log r_small_c⁻¹)]
    have hA_euc0 : 0 ≤ A_euc := by dsimp only [A_euc]; linarith [hK₁, le_max_left (0 : ℝ) (Real.log E_fac)]
    have hA_quad0 : 0 ≤ A_quad := by dsimp only [A_quad]; linarith [hK₁, hA_rad0, hA_euc0, le_max_left (0 : ℝ) (Real.log Q_const)]
    dsimp only [A_init, A_t]
    linarith [le_max_left (0 : ℝ) (Real.log ((1 + D) * Real.sqrt d))]
  refine ⟨A_init, M_bd, hA_init, hM_bd, fun L q hL hqL w₀ hw₀ hinc₀ U y v hU hy_hol hv_hol hy_r0 hy_bd hv_bd => ?_⟩
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  -- Lower bound on every iterate incidence `inc Ω (billiardIter Ω m w₀) ≥ exp(-K₁ * L)` for `m ≤ L`
  have hinc_iter : ∀ m : ℕ, c₂' ^ m * inc Ω w₀ ≤ inc Ω (billiardIter Ω m w₀) := by
    intro m
    induction m with
    | zero => simp [billiardIter]
    | succ m ih =>
      have hwm := inward_billiardIter hΩ hconv hw₀ m
      have hnext : billiardIter Ω (m + 1) w₀ = billiardNext Ω (billiardIter Ω m w₀) := by
        simp [billiardIter, Function.iterate_succ_apply']
      rw [hnext, (inward_billiardNext hΩ hconv hwm).2]
      have hcm := (hcomp _ _ hwm.1 hwm.2.1 hwm.2.2).2.2.1
      calc c₂' ^ (m + 1) * inc Ω w₀ = c₂' * (c₂' ^ m * inc Ω w₀) := by rw [pow_succ']; ring
        _ ≤ c₂ * inc Ω (billiardIter Ω m w₀) :=
            mul_le_mul (min_le_right _ _) ih (mul_nonneg (pow_nonneg hc₂'.le m) (inc_pos_of_inward hw₀).le) hc₂.le
        _ ≤ _ := hcm
  have hinc_exp : ∀ m ≤ L, Real.exp (-K₁ * (L : ℝ)) ≤ inc Ω (billiardIter Ω m w₀) := fun m hm => by
    have hc2_pow : Real.exp (-(max 0 (Real.log c₂'⁻¹)) * (L : ℝ)) ≤ c₂' ^ m := by
      have h1 : c₂' ^ L ≤ c₂' ^ m := pow_le_pow_of_le_one hc₂'.le hc₂'_le1 hm
      refine le_trans ?_ h1
      have h2 : c₂' ^ L = Real.exp ((L : ℝ) * Real.log c₂') := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hc₂', mul_comm]
      rw [h2]
      apply Real.exp_le_exp.mpr
      have hlog : -max 0 (Real.log c₂'⁻¹) ≤ Real.log c₂' := by
        rw [Real.log_inv]; linarith [le_max_right (0 : ℝ) (-Real.log c₂')]
      nlinarith [hL_ge1]
    calc Real.exp (-K₁ * (L : ℝ))
        ≤ Real.exp (-(max 0 (Real.log c₂'⁻¹)) * (L : ℝ) + (-K₀ * (L : ℝ))) := by
          apply Real.exp_le_exp.mpr; dsimp only [K₁]; nlinarith [hL_ge1]
      _ = Real.exp (-(max 0 (Real.log c₂'⁻¹)) * (L : ℝ)) * Real.exp (-K₀ * (L : ℝ)) := Real.exp_add _ _
      _ ≤ c₂' ^ m * inc Ω w₀ := mul_le_mul hc2_pow hinc₀ (Real.exp_pos _).le (pow_nonneg hc₂'.le m)
      _ ≤ inc Ω (billiardIter Ω m w₀) := hinc_iter m
  have hexp_le_inv : ∀ {X : ℝ}, 0 < X → Real.exp (-(max 0 (Real.log X⁻¹)) * (L : ℝ)) ≤ X := fun {X} hX => by
    have h1 : Real.log X⁻¹ ≤ max 0 (Real.log X⁻¹) * (L : ℝ) :=
      (le_max_right 0 _).trans (le_mul_of_one_le_right (le_max_left _ _) hL_ge1)
    calc Real.exp (-(max 0 (Real.log X⁻¹)) * (L : ℝ))
        ≤ Real.exp (-Real.log X⁻¹) := Real.exp_le_exp.mpr (by linarith)
      _ = X := by rw [Real.log_inv, neg_neg, Real.exp_log hX]
  have hexp_ge : ∀ {X : ℝ}, 1 ≤ X → X ≤ Real.exp ((max 0 (Real.log X)) * (L : ℝ)) := fun {X} hX => by
    have h1 : Real.log X ≤ max 0 (Real.log X) * (L : ℝ) :=
      (le_max_right 0 _).trans (le_mul_of_one_le_right (le_max_left _ _) hL_ge1)
    calc X = Real.exp (Real.log X) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp ((max 0 (Real.log X)) * (L : ℝ)) := Real.exp_le_exp.mpr h1
  let r_step : ℝ := Real.exp (-A_rad * (L : ℝ))
  let K_euc : ℝ := Real.exp (A_euc * (L : ℝ))
  let t₀ : ℝ := Real.exp (-(A_t + Real.log C_growth) * (L : ℝ))
  have hr_step_pos : 0 < r_step := Real.exp_pos _
  have hr_step_le_small : ∀ m ≤ L,
      r_step ≤ r_small_c * (inc Ω (billiardIter Ω m w₀)) ^ 2 := fun m hm => by
    have hα := hinc_exp m hm
    have hr := hexp_le_inv hr_small_c
    calc r_step ≤ Real.exp (-(max 0 (Real.log r_small_c⁻¹)) * (L : ℝ) +
            (-K₁ * (L : ℝ)) + (-K₁ * (L : ℝ))) := by
          apply Real.exp_le_exp.mpr; dsimp only [A_rad]; nlinarith [hL_ge1]
      _ = Real.exp (-(max 0 (Real.log r_small_c⁻¹)) * (L : ℝ)) *
            (Real.exp (-K₁ * (L : ℝ)) * Real.exp (-K₁ * (L : ℝ))) := by
          rw [Real.exp_add, Real.exp_add, mul_assoc]
      _ ≤ r_small_c * (inc Ω (billiardIter Ω m w₀)) ^ 2 := by
          rw [sq]
          exact mul_le_mul hr (mul_le_mul hα hα (Real.exp_pos _).le
            (inc_pos_of_inward (inward_billiardIter hΩ hconv hw₀ m)).le) (by positivity) hr_small_c.le
  -- Inductively maintain BOTH `adaptNorm ≤ C_growth ^ j * t₀` AND `max ‖dy_j‖ ‖dv_j‖ < r_step`!
  have hiter : ∀ j ≤ q, ∃ yj vj : ℂ → CV d,
      DifferentiableOn ℂ yj U ∧ DifferentiableOn ℂ vj U ∧
      (∀ z ∈ U, cd.rC (yj z) = 0) ∧
      (∀ z ∈ U, adaptNorm Ω (billiardIter Ω j w₀) (yj z - r2c (billiardIter Ω j w₀).1)
          (vj z - r2c (billiardIter Ω j w₀).2) ≤ C_growth ^ j * t₀ ∧
        ‖yj z - r2c (billiardIter Ω j w₀).1‖ < r_step ∧
        ‖vj z - r2c (billiardIter Ω j w₀).2‖ < r_step) ∧
      (∀ z ∈ U, ∀ w : V d × V d, Inward Ω w →
        y z = r2c w.1 → v z = r2c w.2 →
        yj z = r2c (billiardIter Ω j w).1 ∧ vj z = r2c (billiardIter Ω j w).2) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨y, v, hy_hol, hv_hol, hy_r0, fun z hz => ?_, fun z _ w _ hyz hvz => by
        simpa [billiardIter] using ⟨hyz, hvz⟩⟩
      simp only [billiardIter, Function.iterate_zero, id_eq, pow_zero, one_mul]
      have hℓ0_leD : chordLen Ω w₀.1 w₀.2 ≤ D := by
        have hsp := chordLen_spec hΩ hconv hw₀.1 hw₀.2.1 hw₀.2.2
        have : ‖(w₀.1 + chordLen Ω w₀.1 w₀.2 • w₀.2) - w₀.1‖ = chordLen Ω w₀.1 w₀.2 := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hsp.1, hw₀.2.1, mul_one]
        rw [← this]; exact hD_diam _ hsp.2.1.1 w₀.1 hw₀.1.1
      have hℓ0_pos : 0 < chordLen Ω w₀.1 w₀.2 := (chordLen_spec hΩ hconv hw₀.1 hw₀.2.1 hw₀.2.2).1
      have had0 : adaptNorm Ω w₀ (y z - r2c w₀.1) (v z - r2c w₀.2) ≤ t₀ := by
        have h1 : cNorm2 (projPerpC w₀.2 (y z - r2c w₀.1)) ≤ Real.sqrt d * ‖y z - r2c w₀.1‖ :=
          (cNorm2_projPerpC_le hw₀.2.1 _).trans (cNorm2_le_sqrt_mul_norm _)
        have h2 : chordLen Ω w₀.1 w₀.2 * cNorm2 (v z - r2c w₀.2) ≤
            D * (Real.sqrt d * ‖v z - r2c w₀.2‖) :=
          mul_le_mul hℓ0_leD (cNorm2_le_sqrt_mul_norm _) (cNorm2_nonneg _) (by positivity)
        have h3 : (1 + D) * Real.sqrt d * Real.exp (-A_init * (L : ℝ)) ≤ t₀ := by
          have hge := hexp_ge (show 1 ≤ (1 + D) * Real.sqrt d by nlinarith [hD1, hsqd])
          calc (1 + D) * Real.sqrt d * Real.exp (-A_init * (L : ℝ))
              ≤ Real.exp (max 0 (Real.log ((1 + D) * Real.sqrt d)) * (L : ℝ)) *
                  Real.exp (-A_init * (L : ℝ)) :=
                mul_le_mul_of_nonneg_right hge (Real.exp_pos _).le
            _ = Real.exp ((max 0 (Real.log ((1 + D) * Real.sqrt d)) - A_init) * (L : ℝ)) := by
                rw [← Real.exp_add]; congr 1; ring
            _ ≤ t₀ := by
                apply Real.exp_le_exp.mpr; dsimp only [t₀, A_init]; nlinarith [hL_ge1]
        unfold adaptNorm
        have h4 : Real.sqrt d * ‖y z - r2c w₀.1‖ + D * (Real.sqrt d * ‖v z - r2c w₀.2‖) ≤
            (1 + D) * Real.sqrt d * Real.exp (-A_init * (L : ℝ)) := by
          have hy1 := (hy_bd z hz).le
          have hv1 := (hv_bd z hz).le
          nlinarith [mul_le_mul_of_nonneg_left hy1 (Real.sqrt_nonneg d),
            mul_le_mul_of_nonneg_left hv1 (mul_nonneg (by positivity : (0 : ℝ) ≤ D) (Real.sqrt_nonneg d))]
        linarith only [h1, h2, h3, h4]
      have hinit_lt_r : Real.exp (-A_init * (L : ℝ)) ≤ r_step := by
        apply Real.exp_le_exp.mpr
        have hlogG : 0 ≤ Real.log C_growth := Real.log_nonneg (by linarith)
        have hA_euc0 : 0 ≤ A_euc := by dsimp only [A_euc]; linarith [hK₁, le_max_left (0 : ℝ) (Real.log E_fac)]
        have hA_rad0 : 0 ≤ A_rad := by dsimp only [A_rad]; linarith [hK₁, le_max_left (0 : ℝ) (Real.log r_small_c⁻¹)]
        have hA_quad0 : 0 ≤ A_quad := by dsimp only [A_quad]; linarith [hK₁, hA_rad0, hA_euc0, le_max_left (0 : ℝ) (Real.log Q_const)]
        dsimp only [A_init, A_t]
        nlinarith [hL_ge1, le_max_left (0 : ℝ) (Real.log ((1 + D) * Real.sqrt d))]
      exact ⟨had0, (hy_bd z hz).trans_le hinit_lt_r, (hv_bd z hz).trans_le hinit_lt_r⟩
    | succ j ih =>
      intro hjq
      obtain ⟨yj, vj, hyj_hol, hvj_hol, hyj_r0, hyj_bd, hyj_real⟩ := ih (by omega)
      let wj := billiardIter Ω j w₀
      let wj1 := billiardNext Ω wj
      have hwj : Inward Ω wj := inward_billiardIter hΩ hconv hw₀ j
      have hwj1 : Inward Ω wj1 := (inward_billiardNext hΩ hconv hwj).1
      have hnext_eq : wj1 = billiardIter Ω (j + 1) w₀ := by
        simp [wj1, wj, billiardIter, Function.iterate_succ_apply']
      have hj1L : j + 1 ≤ L := by omega
      have hjL : j ≤ L := by omega
      have hαj1_exp : Real.exp (-K₁ * (L : ℝ)) ≤ inc Ω wj1 := hnext_eq ▸ hinc_exp (j + 1) hj1L
      have hαj_exp : Real.exp (-K₁ * (L : ℝ)) ≤ inc Ω wj := hinc_exp j hjL
      have hr_le_cin : r_step ≤ (c_in / 4) * (inc Ω wj1) ^ 2 := by
        have h1 : r_step ≤ r_small_c * (inc Ω wj1) ^ 2 := hnext_eq ▸ hr_step_le_small (j + 1) hj1L
        have h2 : r_small_c ≤ c_in / 4 :=
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
      have hr_lt_cin : r_step ≤ c_in * (inc Ω wj1) ^ 2 := by
        have h1 : c_in / 4 ≤ c_in := by linarith
        exact hr_le_cin.trans (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
      -- Apply `one_step_complex_general_explicit` on `U`!
      obtain ⟨T_u, yj1, vj1, hTu_hol, hyj1_hol, hvj1_hol, hprops_u, huniq_u, _, hdev_u, hreal_u⟩ :=
        hstep_gen hwj hU hyj_hol hvj_hol
          (fun z hz => (hyj_bd z hz).2.1.trans_le hr_lt_cin)
          (fun z hz => (hyj_bd z hz).2.2.trans_le hr_lt_cin)
      refine ⟨yj1, vj1, hyj1_hol, hvj1_hol, fun z hz => (hprops_u z hz).2.2.2.1, fun z hz => ?_,
        fun z hz w hw hyz hvz => ?_⟩
      · -- At fixed `z ∈ U`, bound `adaptNorm` at step `j + 1` via 1D ray + `cauchy_quad_remainder`!
        rw [← hnext_eq]
        set dy := yj z - r2c wj.1
        set dv := vj z - r2c wj.2
        set tj := C_growth ^ j * t₀
        have ht_le_exp : tj ≤ Real.exp (-A_t * (L : ℝ)) := by
          have hj_le_L : (j : ℝ) ≤ (L : ℝ) := by exact_mod_cast hjL
          have hCg_pow : C_growth ^ j ≤ Real.exp (Real.log C_growth * (L : ℝ)) := by
            have h1 : C_growth ^ j = Real.exp ((j : ℝ) * Real.log C_growth) := by
              rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith), mul_comm]
            rw [h1]; apply Real.exp_le_exp.mpr
            rw [mul_comm (Real.log C_growth)]
            exact mul_le_mul_of_nonneg_right hj_le_L (Real.log_nonneg (by linarith [hC_growth]))
          calc tj = C_growth ^ j * Real.exp (-(A_t + Real.log C_growth) * (L : ℝ)) := rfl
            _ ≤ Real.exp (Real.log C_growth * (L : ℝ)) *
                  Real.exp (-(A_t + Real.log C_growth) * (L : ℝ)) :=
                mul_le_mul_of_nonneg_right hCg_pow (Real.exp_pos _).le
            _ = Real.exp (-A_t * (L : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
        have had_z : adaptNorm Ω wj dy dv ≤ tj := (hyj_bd z hz).1
        -- Convert `adaptNorm` to Euclidean `m = max ‖dy‖ ‖dv‖ ≤ K_euc * tj` using `norm_dy_le_of_rC_zero`!
        have hm_le_euc : max ‖dy‖ ‖dv‖ ≤ K_euc * adaptNorm Ω wj dy dv := by
          have hdy_in_δ : yj z ∈ ball (r2c wj.1) cd.δ_c := by
            rw [mem_ball, dist_eq_norm]
            have h1 : r_step ≤ cd.δ_c * (inc Ω wj) ^ 2 :=
              (hr_step_le_small j hjL).trans (mul_le_mul_of_nonneg_right
                ((min_le_right _ _).trans (min_le_left _ _)) (sq_nonneg _))
            have h2 : (inc Ω wj) ^ 2 ≤ 1 := by
              have hle := inc_le_one hΩ hwj
              nlinarith [inc_pos_of_inward hwj]
            exact (hyj_bd z hz).2.1.trans_le (h1.trans (mul_le_of_le_one_right cd.hδ_c.le h2))
          have hdy_small : ‖dy‖ ≤ inc Ω wj / (2 * ((d : ℝ) ^ 2 * cd.M_c)) := by
            have h1 : r_step ≤ (1 / (2 * ((d : ℝ) ^ 2 * cd.M_c))) * (inc Ω wj) ^ 2 :=
              (hr_step_le_small j hjL).trans (mul_le_mul_of_nonneg_right
                ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) (sq_nonneg _))
            have h2 : (inc Ω wj) ^ 2 ≤ inc Ω wj := by
              have hle := inc_le_one hΩ hwj
              nlinarith [inc_pos_of_inward hwj]
            have h3 : (1 / (2 * ((d : ℝ) ^ 2 * cd.M_c))) * (inc Ω wj) ^ 2 ≤
                inc Ω wj / (2 * ((d : ℝ) ^ 2 * cd.M_c)) := by
              rw [one_div_mul_eq_div]
              exact div_le_div_of_nonneg_right h2 (by have := cd.hM_c; positivity)
            exact (hyj_bd z hz).2.1.le.trans (h1.trans h3)
          have hdy_ad := norm_dy_le_of_rC_zero hΩ cd hwj hdy_in_δ (hyj_r0 z hz) hdy_small
          have hE_le_Keuc : E_fac / inc Ω wj ≤ K_euc := by
            rw [div_le_iff₀ (inc_pos_of_inward hwj)]
            have hE1 := hexp_ge hE_fac
            calc E_fac ≤ Real.exp (max 0 (Real.log E_fac) * (L : ℝ)) := hE1
              _ = Real.exp ((max 0 (Real.log E_fac) + K₁) * (L : ℝ)) * Real.exp (-K₁ * (L : ℝ)) := by
                  rw [← Real.exp_add]; congr 1; ring
              _ ≤ K_euc * inc Ω wj :=
                  mul_le_mul (Real.exp_le_exp.mpr (by dsimp only [A_euc]; nlinarith [hL_ge1]))
                    hαj_exp (Real.exp_pos _).le (Real.exp_pos _).le
          have hdy_K : ‖dy‖ ≤ K_euc * adaptNorm Ω wj dy dv := by
            have h1 : 2 * (1 + Real.sqrt d) / inc Ω wj ≤ K_euc :=
              (div_le_div_of_nonneg_right (le_max_left _ _) (inc_pos_of_inward hwj).le).trans hE_le_Keuc
            have h2 : cNorm2 (projPerpC wj.2 dy) ≤ adaptNorm Ω wj dy dv :=
              le_add_of_nonneg_right (mul_nonneg (chordLen_spec hΩ hconv hwj.1 hwj.2.1 hwj.2.2).1.le
                (cNorm2_nonneg _))
            exact hdy_ad.trans (mul_le_mul h1 h2 (cNorm2_nonneg _) (Real.exp_pos _).le)
          have hdv_K : ‖dv‖ ≤ K_euc * adaptNorm Ω wj dy dv := by
            have hℓ_lo : c₁ * inc Ω wj ≤ chordLen Ω wj.1 wj.2 := (hcomp _ _ hwj.1 hwj.2.1 hwj.2.2).1
            have hℓ_pos : 0 < chordLen Ω wj.1 wj.2 := (chordLen_spec hΩ hconv hwj.1 hwj.2.1 hwj.2.2).1
            have h1 : (chordLen Ω wj.1 wj.2)⁻¹ ≤ K_euc := by
              calc (chordLen Ω wj.1 wj.2)⁻¹ ≤ (c₁ * inc Ω wj)⁻¹ := inv_anti₀ (mul_pos hc₁ (inc_pos_of_inward hwj)) hℓ_lo
                _ = c₁⁻¹ / inc Ω wj := by rw [mul_inv, div_eq_mul_inv]
                _ ≤ E_fac / inc Ω wj :=
                    div_le_div_of_nonneg_right (le_max_right _ _) (inc_pos_of_inward hwj).le
                _ ≤ K_euc := hE_le_Keuc
            have h2 : ‖dv‖ ≤ (chordLen Ω wj.1 wj.2)⁻¹ * (chordLen Ω wj.1 wj.2 * cNorm2 dv) := by
              rw [← mul_assoc, inv_mul_cancel₀ hℓ_pos.ne', one_mul]; exact norm_le_cNorm2 dv
            have h3 : chordLen Ω wj.1 wj.2 * cNorm2 dv ≤ adaptNorm Ω wj dy dv :=
              le_add_of_nonneg_left (cNorm2_nonneg _)
            exact h2.trans (mul_le_mul h1 h3 (mul_nonneg hℓ_pos.le (cNorm2_nonneg dv)) (Real.exp_pos _).le)
          exact max_le hdy_K hdv_K
        set m := max ‖dy‖ ‖dv‖
        have hm_nn : 0 ≤ m := le_trans (norm_nonneg _) (le_max_left _ _)
        -- Compute `adaptNorm Ω wj1 (yj1 z - r2c wj1.1) (vj1 z - r2c wj1.2) ≤ C_growth * tj`!
        have had_next : adaptNorm Ω wj1 (yj1 z - r2c wj1.1) (vj1 z - r2c wj1.2) ≤ C_growth * tj := by
          by_cases hm0 : m = 0
          · -- Trivial case `dy = 0, dv = 0` → `yj z = r2c wj.1, vj z = r2c wj.2` → exact center!
            have hdy0 : dy = 0 := norm_le_zero_iff.mp ((le_max_left _ _).trans hm0.le)
            have hdv0 : dv = 0 := norm_le_zero_iff.mp ((le_max_right _ _).trans hm0.le)
            have hreal0 := hreal_u z hz wj hwj (sub_eq_zero.mp hdy0) (sub_eq_zero.mp hdv0)
            rw [hreal0.1, hreal0.2, sub_self, sub_self]
            have hz_norm : adaptNorm Ω wj1 0 0 = 0 := by
              unfold adaptNorm projPerpC cNorm2
              have hcdot0 : cdot (r2c wj1.2) (0 : CV d) = 0 := by unfold cdot; simp
              rw [hcdot0, zero_smul, sub_zero]
              simp
            rw [hz_norm]; positivity
          have hm_pos : 0 < m := lt_of_le_of_ne hm_nn (Ne.symm hm0)
          -- Apply `one_step_complex_general_explicit` to the 1D ray on `ball (0 : ℂ) R_ζ`
          let R_ζ : ℝ := 2 * r_step / m
          have hR_ζ_ge2 : 2 < R_ζ := by
            dsimp only [R_ζ]
            rw [lt_div_iff₀ hm_pos]
            have hm_le_r : m ≤ K_euc * tj := hm_le_euc.trans (mul_le_mul_of_nonneg_left had_z (Real.exp_pos _).le)
            have hKtj_lt : K_euc * tj < r_step := by
              calc K_euc * tj ≤ Real.exp (A_euc * (L : ℝ)) * Real.exp (-A_t * (L : ℝ)) :=
                    mul_le_mul_of_nonneg_left ht_le_exp (Real.exp_pos _).le
                _ = Real.exp ((A_euc - A_t) * (L : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
                _ < r_step := by
                    apply Real.exp_lt_exp.mpr
                    have hA_quad0 : 0 ≤ A_quad := by
                      have hA_euc0 : 0 ≤ A_euc := by dsimp only [A_euc]; linarith [hK₁, le_max_left (0 : ℝ) (Real.log E_fac)]
                      have hA_rad0 : 0 ≤ A_rad := by dsimp only [A_rad]; linarith [hK₁, le_max_left (0 : ℝ) (Real.log r_small_c⁻¹)]
                      dsimp only [A_quad]; linarith [hK₁, hA_rad0, hA_euc0, le_max_left (0 : ℝ) (Real.log Q_const)]
                    dsimp only [A_t]; nlinarith [hL_ge1]
            linarith
          let y_ray : ℂ → CV d := fun ζ => r2c wj.1 + ζ • dy
          let v_ray : ℂ → CV d := fun ζ => r2c wj.2 + ζ • dv
          have hy_ray_hol : DifferentiableOn ℂ y_ray (ball (0 : ℂ) R_ζ) := by
            rw [differentiableOn_cv_iff]
            intro i; exact (differentiableOn_const _).add (differentiableOn_id.mul_const _)
          have hv_ray_hol : DifferentiableOn ℂ v_ray (ball (0 : ℂ) R_ζ) := by
            rw [differentiableOn_cv_iff]
            intro i; exact (differentiableOn_const _).add (differentiableOn_id.mul_const _)
          have hray_in : ∀ ζ ∈ ball (0 : ℂ) R_ζ,
              ‖y_ray ζ - r2c wj.1‖ < c_in * (inc Ω wj1) ^ 2 ∧
              ‖v_ray ζ - r2c wj.2‖ < c_in * (inc Ω wj1) ^ 2 := fun ζ hζ => by
            have hζn : ‖ζ‖ < R_ζ := by simpa [mem_ball, dist_eq_norm] using hζ
            have h2r : 2 * r_step < c_in * (inc Ω wj1) ^ 2 := by
              have h1 : 2 * r_step ≤ (c_in / 2) * (inc Ω wj1) ^ 2 := by linarith only [hr_le_cin]
              have h2 : (c_in / 2) * (inc Ω wj1) ^ 2 < c_in * (inc Ω wj1) ^ 2 := by
                have := inc_pos_of_inward hwj1; nlinarith [hc_in, sq_pos_of_pos this]
              exact h1.trans_lt h2
            constructor
            · calc ‖y_ray ζ - r2c wj.1‖ = ‖ζ • dy‖ := by simp [y_ray]
                _ = ‖ζ‖ * ‖dy‖ := norm_smul _ _
                _ ≤ ‖ζ‖ * m := mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)
                _ < R_ζ * m := mul_lt_mul_of_pos_right hζn hm_pos
                _ = 2 * r_step := div_mul_cancel₀ _ hm_pos.ne'
                _ < c_in * (inc Ω wj1) ^ 2 := h2r
            · calc ‖v_ray ζ - r2c wj.2‖ = ‖ζ • dv‖ := by simp [v_ray]
                _ = ‖ζ‖ * ‖dv‖ := norm_smul _ _
                _ ≤ ‖ζ‖ * m := mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)
                _ < R_ζ * m := mul_lt_mul_of_pos_right hζn hm_pos
                _ = 2 * r_step := div_mul_cancel₀ _ hm_pos.ne'
                _ < c_in * (inc Ω wj1) ^ 2 := h2r
          obtain ⟨T_r, y'_r, v'_r, hTr_hol, hy'r_hol, hv'r_hol, hprops_r, _, hT0_r, hdev_r, _⟩ :=
            hstep_gen hwj isOpen_ball hy_ray_hol hv_ray_hol
              (fun ζ hζ => (hray_in ζ hζ).1) (fun ζ hζ => (hray_in ζ hζ).2)
          -- Match `(y'_r 1, v'_r 1) = (yj1 z, vj1 z)` via `huniq_u`!
          have h1_mem : (1 : ℂ) ∈ ball (0 : ℂ) R_ζ := by
            rw [mem_ball, dist_eq_norm, sub_zero, norm_one]; linarith
          have hy_ray1 : y_ray 1 = yj z := by simp [y_ray, dy]
          have hv_ray1 : v_ray 1 = vj z := by simp [v_ray, dv]
          have hT_match : T_r 1 = T_u z := by
            have hr0 := (hprops_r 1 h1_mem).2.2.2.1
            rw [(hprops_r 1 h1_mem).1, hy_ray1, hv_ray1] at hr0
            exact huniq_u z hz (T_r 1) (hprops_r 1 h1_mem).2.2.2.2 hr0
          have hy'_match : y'_r 1 = yj1 z := by
            rw [(hprops_r 1 h1_mem).1, hy_ray1, hv_ray1, hT_match, (hprops_u z hz).1]
          have hv'_match : v'_r 1 = vj1 z := by
            rw [(hprops_r 1 h1_mem).2.1, hy'_match, hv_ray1, (hprops_u z hz).2.1]
          -- Apply `deriv_one_step_ray_eq_dBC` and `cauchy_quad_remainder`!
          have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) R_ζ := mem_ball_self (by linarith)
          obtain ⟨hdy'_d, hdv'_d⟩ := deriv_one_step_ray_eq_dBC hΩ hconv cd hwj (by linarith)
            hTr_hol hy'r_hol (hT0_r 0 h0_mem (by simp [y_ray]) (by simp [v_ray]))
            (fun ζ hζ => (hprops_r ζ hζ).1) (fun ζ hζ => (hprops_r ζ hζ).2.1)
            (fun ζ hζ => (hprops_r ζ hζ).2.2.1) (fun ζ hζ => (hprops_r ζ hζ).2.2.2.1)
          have hray_bd_M : ∀ ζ ∈ ball (0 : ℂ) R_ζ,
              ‖y'_r ζ - r2c wj1.1‖ ≤ (C_step / inc Ω wj1) * (2 * r_step) ∧
              ‖v'_r ζ - r2c wj1.2‖ ≤ (C_step / inc Ω wj1) * (2 * r_step) := fun ζ hζ => by
            have hζn : ‖ζ‖ < R_ζ := by simpa [mem_ball, dist_eq_norm] using hζ
            have hm_ζ : max ‖y_ray ζ - r2c wj.1‖ ‖v_ray ζ - r2c wj.2‖ ≤ 2 * r_step := by
              apply max_le
              · calc ‖y_ray ζ - r2c wj.1‖ = ‖ζ‖ * ‖dy‖ := by simp [y_ray, norm_smul]
                  _ ≤ R_ζ * m := mul_le_mul hζn.le (le_max_left _ _) (norm_nonneg _) (by positivity)
                  _ = 2 * r_step := div_mul_cancel₀ _ hm_pos.ne'
              · calc ‖v_ray ζ - r2c wj.2‖ = ‖ζ‖ * ‖dv‖ := by simp [v_ray, norm_smul]
                  _ ≤ R_ζ * m := mul_le_mul hζn.le (le_max_right _ _) (norm_nonneg _) (by positivity)
                  _ = 2 * r_step := div_mul_cancel₀ _ hm_pos.ne'
            have hdv := hdev_r ζ hζ
            exact ⟨hdv.1.trans (mul_le_mul_of_nonneg_left hm_ζ (div_nonneg (by linarith) (inc_pos_of_inward hwj1).le)),
              hdv.2.trans (mul_le_mul_of_nonneg_left hm_ζ (div_nonneg (by linarith) (inc_pos_of_inward hwj1).le))⟩
          have hy'0 : y'_r 0 - r2c wj1.1 = 0 := by
            have h1 := (hdev_r 0 h0_mem).1
            simp only [y_ray, v_ray, zero_smul, add_zero, sub_self, norm_zero, max_self, mul_zero] at h1
            exact norm_le_zero_iff.mp h1
          have hv'0 : v'_r 0 - r2c wj1.2 = 0 := by
            have h1 := (hdev_r 0 h0_mem).2
            simp only [y_ray, v_ray, zero_smul, add_zero, sub_self, norm_zero, max_self, mul_zero] at h1
            exact norm_le_zero_iff.mp h1
          have hrem_y := cauchy_quad_remainder hR_ζ_ge2
            (mul_nonneg (div_nonneg (by linarith) (inc_pos_of_inward hwj1).le) (by positivity))
            (hy'r_hol.sub (differentiableOn_const _)) hy'0 hdy'_d (fun ζ hζ => (hray_bd_M ζ hζ).1)
          have hrem_v := cauchy_quad_remainder hR_ζ_ge2
            (mul_nonneg (div_nonneg (by linarith) (inc_pos_of_inward hwj1).le) (by positivity))
            (hv'r_hol.sub (differentiableOn_const _)) hv'0 hdv'_d (fun ζ hζ => (hray_bd_M ζ hζ).2)
          change ‖y'_r 1 - r2c wj1.1 - (dBC Ω wj dy dv).1‖ ≤ _ at hrem_y
          change ‖v'_r 1 - r2c wj1.2 - (dBC Ω wj dy dv).2‖ ≤ _ at hrem_v
          rw [hy'_match] at hrem_y
          rw [hv'_match] at hrem_v
          -- Simplify `8 * ((C_step / α') * (2 * r_step)) / (2 * r_step / m)^2 = (4 * C_step / (α' * r_step)) * m^2`!
          have hrem_simp : 8 * ((C_step / inc Ω wj1) * (2 * r_step)) / R_ζ ^ 2 =
              (4 * C_step / (inc Ω wj1 * r_step)) * m ^ 2 := by
            dsimp only [R_ζ]
            field_simp [(inc_pos_of_inward hwj1).ne', hr_step_pos.ne', hm_pos.ne']
            ring
          rw [hrem_simp] at hrem_y hrem_v
          -- Bound `adaptNorm Ω wj1 (rem_y, rem_v) ≤ C_ad * tj`!
          let ry : CV d := (yj1 z - r2c wj1.1) - (dBC Ω wj dy dv).1
          let rv : CV d := (vj1 z - r2c wj1.2) - (dBC Ω wj dy dv).2
          have hℓ1_leD : chordLen Ω wj1.1 wj1.2 ≤ D := by
            have hsp1 := chordLen_spec hΩ hconv hwj1.1 hwj1.2.1 hwj1.2.2
            have : ‖(wj1.1 + chordLen Ω wj1.1 wj1.2 • wj1.2) - wj1.1‖ = chordLen Ω wj1.1 wj1.2 := by
              rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hsp1.1, hwj1.2.1, mul_one]
            rw [← this]; exact hD_diam _ hsp1.2.1.1 wj1.1 hwj1.1.1
          have hrem_ad : adaptNorm Ω wj1 ry rv ≤ Real.exp (A_quad * (L : ℝ)) * tj ^ 2 := by
            have h1 : adaptNorm Ω wj1 ry rv ≤ (1 + D) * Real.sqrt d * ((4 * C_step / (inc Ω wj1 * r_step)) * m ^ 2) := by
              unfold adaptNorm
              have hy1 : cNorm2 (projPerpC wj1.2 ry) ≤ Real.sqrt d * ‖ry‖ :=
                (cNorm2_projPerpC_le hwj1.2.1 _).trans (cNorm2_le_sqrt_mul_norm _)
              have hv1 : chordLen Ω wj1.1 wj1.2 * cNorm2 rv ≤ D * (Real.sqrt d * ‖rv‖) :=
                mul_le_mul hℓ1_leD (cNorm2_le_sqrt_mul_norm _) (cNorm2_nonneg _) (by positivity)
              have hcomb : Real.sqrt d * ‖ry‖ + D * (Real.sqrt d * ‖rv‖) ≤
                  (1 + D) * Real.sqrt d * ((4 * C_step / (inc Ω wj1 * r_step)) * m ^ 2) := by
                nlinarith [mul_le_mul_of_nonneg_left hrem_y (Real.sqrt_nonneg d),
                  mul_le_mul_of_nonneg_left hrem_v (mul_nonneg (by positivity : (0 : ℝ) ≤ D) (Real.sqrt_nonneg d))]
              linarith only [hy1, hv1, hcomb]
            have hm_sq : m ^ 2 ≤ K_euc ^ 2 * tj ^ 2 := by
              have h2 := hm_le_euc.trans (mul_le_mul_of_nonneg_left had_z (Real.exp_pos _).le)
              rw [← mul_pow]; exact pow_le_pow_left₀ hm_nn h2 2
            have hcoef : (1 + D) * Real.sqrt d * (4 * C_step / (inc Ω wj1 * r_step)) * K_euc ^ 2 ≤
                Real.exp (A_quad * (L : ℝ)) := by
              have hQ : (1 + D) * Real.sqrt d * (4 * C_step) ≤ Q_const := by
                dsimp only [Q_const]; nlinarith [hD1, hsqd, hC_step]
              have hQ_exp := hQ.trans (hexp_ge hQ_const)
              have hinv_α : (inc Ω wj1)⁻¹ ≤ Real.exp (K₁ * (L : ℝ)) := by
                rw [inv_le_iff_one_le_mul₀ (inc_pos_of_inward hwj1)]
                calc (1 : ℝ) = Real.exp (K₁ * (L : ℝ)) * Real.exp (-K₁ * (L : ℝ)) := by
                      rw [← Real.exp_add]; simp
                  _ ≤ Real.exp (K₁ * (L : ℝ)) * inc Ω wj1 :=
                      mul_le_mul_of_nonneg_left hαj1_exp (Real.exp_pos _).le
              have hinv_r : r_step⁻¹ = Real.exp (A_rad * (L : ℝ)) := by
                dsimp only [r_step]; rw [← Real.exp_neg]; congr 1; ring
              have hK2 : K_euc ^ 2 = Real.exp (2 * A_euc * (L : ℝ)) := by
                dsimp only [K_euc]; rw [sq, ← Real.exp_add]; congr 1; ring
              calc (1 + D) * Real.sqrt d * (4 * C_step / (inc Ω wj1 * r_step)) * K_euc ^ 2
                  = ((1 + D) * Real.sqrt d * (4 * C_step)) * (inc Ω wj1)⁻¹ * r_step⁻¹ * K_euc ^ 2 := by ring
                _ ≤ Real.exp (max 0 (Real.log Q_const) * (L : ℝ)) * Real.exp (K₁ * (L : ℝ)) *
                      Real.exp (A_rad * (L : ℝ)) * Real.exp (2 * A_euc * (L : ℝ)) := by
                    rw [hinv_r, hK2]
                    exact mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right
                        (mul_le_mul hQ_exp hinv_α (inv_nonneg.mpr (inc_pos_of_inward hwj1).le) (Real.exp_pos _).le)
                        (Real.exp_pos _).le)
                      (Real.exp_pos _).le
                _ = Real.exp ((max 0 (Real.log Q_const) + K₁ + A_rad + 2 * A_euc) * (L : ℝ)) := by
                    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
                _ ≤ Real.exp (A_quad * (L : ℝ)) := by
                    apply Real.exp_le_exp.mpr; dsimp only [A_quad]; nlinarith [hL_ge1]
            calc adaptNorm Ω wj1 ry rv
                ≤ (1 + D) * Real.sqrt d * (4 * C_step / (inc Ω wj1 * r_step)) * m ^ 2 := by
                  linarith only [h1]
              _ ≤ (1 + D) * Real.sqrt d * (4 * C_step / (inc Ω wj1 * r_step)) * (K_euc ^ 2 * tj ^ 2) :=
                  mul_le_mul_of_nonneg_left hm_sq (by have := inc_pos_of_inward hwj1; positivity)
              _ = ((1 + D) * Real.sqrt d * (4 * C_step / (inc Ω wj1 * r_step)) * K_euc ^ 2) * tj ^ 2 := by ring
              _ ≤ Real.exp (A_quad * (L : ℝ)) * tj ^ 2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
          have hrem_le_Cad : Real.exp (A_quad * (L : ℝ)) * tj ^ 2 ≤ C_ad * tj := by
            have h1 : Real.exp (A_quad * (L : ℝ)) * tj ≤ 1 := by
              calc Real.exp (A_quad * (L : ℝ)) * tj
                  ≤ Real.exp (A_quad * (L : ℝ)) * Real.exp (-A_t * (L : ℝ)) :=
                    mul_le_mul_of_nonneg_left ht_le_exp (Real.exp_pos _).le
                _ = Real.exp ((A_quad - A_t) * (L : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
                _ ≤ Real.exp 0 := by
                    apply Real.exp_le_exp.mpr
                    have hA_rad0 : 0 ≤ A_rad := by dsimp only [A_rad]; linarith [hK₁, le_max_left (0 : ℝ) (Real.log r_small_c⁻¹)]
                    have hA_euc0 : 0 ≤ A_euc := by dsimp only [A_euc]; linarith [hK₁, le_max_left (0 : ℝ) (Real.log E_fac)]
                    dsimp only [A_t]; nlinarith [hL_ge1]
                _ = 1 := Real.exp_zero
            calc Real.exp (A_quad * (L : ℝ)) * tj ^ 2 = (Real.exp (A_quad * (L : ℝ)) * tj) * tj := by ring
              _ ≤ 1 * tj := mul_le_mul_of_nonneg_right h1 (by positivity)
              _ ≤ C_ad * tj := mul_le_mul_of_nonneg_right hC_ad (by positivity)
          have htri := adaptNorm_add_le hΩ hconv hwj1 (dBC Ω wj dy dv).1 (dBC Ω wj dy dv).2 ry rv
          have hsum_y : (dBC Ω wj dy dv).1 + ry = yj1 z - r2c wj1.1 := by dsimp only [ry]; abel
          have hsum_v : (dBC Ω wj dy dv).2 + rv = vj1 z - r2c wj1.2 := by dsimp only [rv]; abel
          rw [hsum_y, hsum_v] at htri
          have hlin := (hdBC_bd hwj dy dv).trans (mul_le_mul_of_nonneg_left had_z (by linarith))
          dsimp only [C_growth]
          linarith only [htri, hlin, hrem_ad, hrem_le_Cad]
        -- Also recover Euclidean `‖yj1 z - r2c wj1.1‖ < r_step` and `‖vj1 z - r2c wj1.2‖ < r_step`!
        -- Wait: `hdev_u` ALREADY gives `≤ (C_step / α') * m ≤ (C_step / α') * K_euc * tj`!
        have heuc_next_lt : (C_step / inc Ω wj1) * m < r_step := by
          have hm_le : m ≤ K_euc * tj := hm_le_euc.trans (mul_le_mul_of_nonneg_left had_z (Real.exp_pos _).le)
          have hCst_le : C_step ≤ Q_const := by
            have h1 : 1 ≤ 16 * (1 + D) * Real.sqrt d := by nlinarith [hD1, hsqd]
            dsimp only [Q_const]; nlinarith [hC_step, h1]
          have hinv_α : (inc Ω wj1)⁻¹ ≤ Real.exp (K₁ * (L : ℝ)) := by
            rw [inv_le_iff_one_le_mul₀ (inc_pos_of_inward hwj1)]
            calc (1 : ℝ) = Real.exp (K₁ * (L : ℝ)) * Real.exp (-K₁ * (L : ℝ)) := by
                  rw [← Real.exp_add]; simp
              _ ≤ Real.exp (K₁ * (L : ℝ)) * inc Ω wj1 :=
                  mul_le_mul_of_nonneg_left hαj1_exp (Real.exp_pos _).le
          calc (C_step / inc Ω wj1) * m
              ≤ C_step * (inc Ω wj1)⁻¹ * (K_euc * tj) := by
                rw [div_eq_mul_inv]
                exact mul_le_mul_of_nonneg_left hm_le (by have := inc_pos_of_inward hwj1; positivity)
            _ ≤ Real.exp (max 0 (Real.log Q_const) * (L : ℝ)) * Real.exp (K₁ * (L : ℝ)) *
                  (Real.exp (A_euc * (L : ℝ)) * Real.exp (-A_t * (L : ℝ))) := by
                exact mul_le_mul (mul_le_mul (hCst_le.trans (hexp_ge hQ_const)) hinv_α
                  (inv_nonneg.mpr (inc_pos_of_inward hwj1).le) (Real.exp_pos _).le)
                  (mul_le_mul_of_nonneg_left ht_le_exp (Real.exp_pos _).le) (by positivity) (by positivity)
            _ = Real.exp ((max 0 (Real.log Q_const) + K₁ + A_euc - A_t) * (L : ℝ)) := by
                rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
            _ < r_step := by
                apply Real.exp_lt_exp.mpr
                have hA_rad0 : 0 ≤ A_rad := by dsimp only [A_rad]; linarith [hK₁, le_max_left (0 : ℝ) (Real.log r_small_c⁻¹)]
                have hA_euc0 : 0 ≤ A_euc := by dsimp only [A_euc]; linarith [hK₁, le_max_left (0 : ℝ) (Real.log E_fac)]
                dsimp only [A_t, A_quad]; nlinarith [hL_ge1]
        have hpow_eq : C_growth * tj = C_growth ^ (j + 1) * t₀ := by dsimp only [tj]; rw [pow_succ']; ring
        refine ⟨hpow_eq ▸ had_next, (hdev_u z hz).1.trans_lt heuc_next_lt,
          (hdev_u z hz).2.trans_lt heuc_next_lt⟩
      · obtain ⟨hy_r, hv_r⟩ := hyj_real z hz w hw hyz hvz
        have hwj_w : Inward Ω (billiardIter Ω j w) := inward_billiardIter hΩ hconv hw j
        have hnext_w : billiardNext Ω (billiardIter Ω j w) = billiardIter Ω (j + 1) w := by
          simp [billiardIter, Function.iterate_succ_apply']
        rw [← hnext_w]
        exact hreal_u z hz (billiardIter Ω j w) hwj_w hy_r hv_r
  obtain ⟨yq, vq, hyq_hol, hvq_hol, _, hyq_bd, hyq_real⟩ := hiter q le_rfl
  refine ⟨yq, vq, hyq_hol, hvq_hol, fun z hz => ?_, hyq_real⟩
  have hwq_inw := inward_billiardIter hΩ hconv hw₀ q
  have hr_le1 : r_step ≤ 1 := Real.exp_le_one_iff.mpr (by
    have hA_rad0 : 0 ≤ A_rad := by dsimp only [A_rad]; linarith [hK₁, le_max_left (0 : ℝ) (Real.log r_small_c⁻¹)]
    nlinarith [hL_ge1])
  have hrad_le1 : Real.exp (-A_init * (L : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [hA_init, hL_ge1])
  have hy_diff : ‖yq z - y z‖ ≤ M_bd := by
    have hsp : yq z - y z = (yq z - r2c (billiardIter Ω q w₀).1) +
        (r2c (billiardIter Ω q w₀).1 - r2c w₀.1) + (r2c w₀.1 - y z) := by abel
    rw [hsp]
    have h1 : ‖yq z - r2c (billiardIter Ω q w₀).1‖ ≤ 1 := (hyq_bd z hz).2.1.le.trans hr_le1
    have h2 : ‖r2c (billiardIter Ω q w₀).1 - r2c w₀.1‖ ≤ D := by
      rw [← r2c_sub]; exact (norm_r2c_le _).trans (hD_diam _ hwq_inw.1.1 _ hw₀.1.1)
    have h3 : ‖r2c w₀.1 - y z‖ ≤ 1 := by
      rw [norm_sub_rev]; exact (hy_bd z hz).le.trans hrad_le1
    have htri : ‖(yq z - r2c (billiardIter Ω q w₀).1) +
          (r2c (billiardIter Ω q w₀).1 - r2c w₀.1) + (r2c w₀.1 - y z)‖ ≤
        ‖yq z - r2c (billiardIter Ω q w₀).1‖ + ‖r2c (billiardIter Ω q w₀).1 - r2c w₀.1‖ +
          ‖r2c w₀.1 - y z‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    dsimp only [M_bd]; linarith only [htri, h1, h2, h3]
  have hv_diff : ‖vq z - v z‖ ≤ M_bd := by
    have hsp : vq z - v z = (vq z - r2c (billiardIter Ω q w₀).2) +
        (r2c (billiardIter Ω q w₀).2 - r2c w₀.2) + (r2c w₀.2 - v z) := by abel
    rw [hsp]
    have h1 : ‖vq z - r2c (billiardIter Ω q w₀).2‖ ≤ 1 := (hyq_bd z hz).2.2.le.trans hr_le1
    have h2 : ‖r2c (billiardIter Ω q w₀).2 - r2c w₀.2‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by linarith [(norm_r2c_le _).trans hwq_inw.2.1.le, (norm_r2c_le _).trans hw₀.2.1.le])
    have h3 : ‖r2c w₀.2 - v z‖ ≤ 1 := by
      rw [norm_sub_rev]; exact (hv_bd z hz).le.trans hrad_le1
    have htri : ‖(vq z - r2c (billiardIter Ω q w₀).2) +
          (r2c (billiardIter Ω q w₀).2 - r2c w₀.2) + (r2c w₀.2 - v z)‖ ≤
        ‖vq z - r2c (billiardIter Ω q w₀).2‖ + ‖r2c (billiardIter Ω q w₀).2 - r2c w₀.2‖ +
          ‖r2c w₀.2 - v z‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    dsimp only [M_bd]; linarith only [htri, h1, h2, h3, hD1]
  exact ⟨hy_diff, hv_diff⟩

/-- Sharp unconditional exponent-1 analytic convex return-tube bounds (`AnalyticTubesSharp Ω`),
valid for ALL convex real-analytic domains (including zero curvature!), ZERO `[PW]`. -/
theorem analytic_tubes_sharp {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    (hconv : Convex ℝ Ω) (hana : ∀ y ∈ frontier Ω, AnalyticAt ℝ (sd Ω) y) :
    AnalyticTubesSharp Ω :=
  analytic_tubes_sharp_of_linear_ext hΩ hconv hana
    (fun cd {_K₀} hK₀ => iterate_complex_extension_linear hΩ hconv hana cd hK₀)

/-- Sharp convex real-analytic Theorem D rate (`|R t| ≤ C * t ^ (d - 1) * tripleLog t ^ (-1)`,
including flat/zero-curvature boundary points!) for EVERY remainder `R : ℝ → ℝ` satisfying
`InfimumBound d R (dynamicCost Ω (1 / 4))` — completely independent of `[PW]`! -/
theorem analyticRate_sharp_of_infimumBound {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    (hconv : Convex ℝ Ω) (hana : ∀ y ∈ frontier Ω, AnalyticAt ℝ (sd Ω) y)
    {R : ℝ → ℝ} (hr : InfimumBound d R (dynamicCost Ω (1 / 4))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop,
      |R t| ≤ C * t ^ (d - 1) * tripleLog t ^ (-1 : ℝ) := by
  obtain ⟨C, hC, hg⟩ := analytic_tubes_sharp hΩ hconv hana
  obtain ⟨K, hK, hh⟩ := dynamic_each hr
  let B := (1 + K) * (1 + C)
  have hB : 0 < B := by unfold B; positivity
  have hopt := analytic_optimization (d := d) (k := 1) (R := R) one_pos hB ?_
  · simpa only [Nat.cast_one, div_one] using hopt
  filter_upwards [hg, hh, Real.tendsto_log_atTop.eventually (eventually_gt_atTop 0)]
    with t hT hR hlog
  intro L hL
  have he := (hT L hL).integral hΩ
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at he
  have hb : K * (1 + C) ≤ B := by unfold B; nlinarith
  have hb' : K * C ≤ B := by unfold B; nlinarith
  have hb'' : C ≤ B := by unfold B; nlinarith
  apply (hR L hL).trans
  unfold dynamicCost
  apply (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) hK.le).trans
  rw [pow_one]
  calc
    _ = K * (1 + C) / (L : ℝ) + (K * C) * (L : ℝ) *
        Real.exp (Real.exp (C * (L : ℝ))) / Real.log t := by ring
    _ ≤ _ := by gcongr

end Analytic
end Weyl
