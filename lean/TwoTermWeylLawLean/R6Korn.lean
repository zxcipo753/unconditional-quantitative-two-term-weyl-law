module
public import TwoTermWeylLawLean.R6Plate
public import TwoTermWeylLawLean.R5Gate

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}


open Windows
variable {u : Fin d → Func d}

theorem mixed_partial (hf : ContDiff ℝ ∞ φ) (i j : Fin d) :
    partialAt i (partialAt j φ) = partialAt j (partialAt i φ) := by
  funext x
  have hd := (hf.fderiv_right (m:=1) (by simp)).differentiable (by simp) x
  have he (a b : Fin d) : partialAt a (partialAt b φ) x =
      fderiv ℝ (fderiv ℝ φ) x (axis a) (axis b) := by
    unfold partialAt
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [he,he]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp) _ _

theorem cross_identity (hΩ : Domain Ω) (hu : ∀ i, clamped Ω 1 (u i)) (i j : Fin d) :
    pair Ω (partialAt j (u i)) (partialAt i (u j)) =
      pair Ω (partialAt i (u i)) (partialAt j (u j)) := by
  have hv := smooth_essential hΩ.2.2.1 hΩ.2.2.2.1 (Impact.wall_null hΩ) (hu j).1
    (Clamped.wall (hu j) le_rfl)
  have he (a b) : pair Ω (partialAt a (u i)) (partialAt b (u j)) =
      -pair Ω (partialAt b (partialAt a (u i))) (u j) :=
    weak_zero_trace hΩ.2.2.1 hΩ.2.2.2.1 hv (smooth_partial (hu i).1 a) b
  rw [he,he i j,mixed_partial (hu i).1]

theorem symm_formula {f g : Func d} (hf : MemLp f 2 (dx Ω)) (hg : MemLp g 2 (dx Ω)) :
    4 * mass Ω (fun x => (f x + g x)/2) = mass Ω f + mass Ω g + 2*(pair Ω f g).re ∧
    2*(pair Ω f g).re ≤ mass Ω f + mass Ω g := by
  have hi : Integrable (fun x => f x * conj (g x)) (dx Ω) := hf.integrable_mul hg.star
  have hj := hf.norm.integrable_sq
  have hk := hg.norm.integrable_sq
  have he (a b : ℂ) : 4 * ‖(a+b)/2‖^2 = ‖a‖^2 + ‖b‖^2 + 2*(a * conj b).re ∧
      2*(a * conj b).re ≤ ‖a‖^2 + ‖b‖^2 := by
    rw [norm_div,Complex.norm_ofNat,div_pow,Complex.sq_norm,Complex.sq_norm,Complex.sq_norm]
    simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,
      Complex.conj_re,Complex.conj_im]
    constructor
    · ring
    nlinarith [sq_nonneg (a.re-b.re),sq_nonneg (a.im-b.im)]
  unfold mass pair
  have hr : (∫ x, f x * conj (g x) ∂dx Ω).re = ∫ x, (f x * conj (g x)).re ∂dx Ω :=
    (integral_re hi).symm
  have hri : Integrable (fun x => (f x * conj (g x)).re) (dx Ω) := hi.re
  rw [hr,← integral_const_mul,← integral_add hj hk,← integral_const_mul]
  have hr' : Integrable (fun x => ‖f x‖^2 + ‖g x‖^2) (dx Ω) := hj.add hk
  constructor
  · rw [← integral_add hr' (hri.const_mul 2)]
    exact integral_congr_ae (Eventually.of_forall fun x => (he _ _).1)
  exact integral_mono (hri.const_mul 2) (hj.add hk) fun x => (he _ _).2

end Weyl.Packets
