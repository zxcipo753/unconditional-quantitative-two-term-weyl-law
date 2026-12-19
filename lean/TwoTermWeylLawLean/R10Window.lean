module
public import TwoTermWeylLawLean.R10Screen

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Fringe
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Packets
variable {d : ℕ} {Ω D : Set (V d)} {S : Spectrum d} {φ : Func d}


open Riesz
variable {k w : V d → ℝ} {L r : ℝ}

theorem multiply_loss (hΩ : Domain Ω) (hk : Continuous k)
    (hn : ∀ x, 0 ≤ w x) (hw : Screen Ω k w r L) {f : Func d} (hf : MemLp f 2 (dx Ω)) :
    mass Ω ((1 - realCut w)*f) ≤ 4 * mass Ω (realCut k * f) := by
  have hd : ∀ᵐ x ∂dx Ω, x ∈ closure Ω :=
    (ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun _ hx => subset_closure hx
  have hi : MemLp (realCut w*f) 2 (dx Ω) := scale_mem hf hw.smooth.continuous hΩ hd
  have hj : MemLp (realCut k*f) 2 (dx Ω) := scale_mem hf hk hΩ hd
  rw [sub_mul,one_mul,mass,mass,← integral_const_mul]
  refine integral_mono (hf.sub hi).norm.integrable_sq (hj.norm.integrable_sq.const_mul _)
    fun x => ?_
  change ‖f x - (w x : ℂ)*f x‖^2 ≤ 4 * ‖(k x : ℂ)*f x‖^2
  rw [← one_sub_mul,← Complex.ofReal_one,← Complex.ofReal_sub]
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  nlinarith [hw.loss x,hn x,(le_abs_self _).trans (hw.bounded x)]

theorem window_cost (hΩ : Domain Ω) (hk : Continuous k)
    (hw : Screen Ω k w r L) :
    (∑ i, mass Ω (partialAt i (realCut w))) ≤ d*(L*r)^2*(∫ x, k x^2 ∂dx Ω) := by
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    (charge_one hΩ hk hw).2.2
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  have he : partialAt i (realCut w) x =
      (Upgrade58.NonlocalRobinTraceNorm.slope w i x:ℂ) := by
    unfold partialAt realCut
    rw [fderiv_comp x Complex.ofRealCLM.differentiableAt (hw.smooth.differentiable (by simp) _),
      Complex.ofRealCLM.fderiv]
    rfl
  dsimp only
  rw [he,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem power_split (hΩ : Domain Ω) (h : BasisFor Ω D 0 S)
    (hp : ContDiff ℝ ∞ φ) (ξ : V d) (I : Finset ℕ) :
    power h 1 ξ I ≤ 2*power h φ ξ I + 2*power h (1-φ) ξ I := by
  have hq : ContDiff ℝ ∞ (1-φ) := contDiff_const.sub hp
  unfold power
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have he : locF (vec h j) 1 ξ =
      locF (vec h j) φ ξ + locF (vec h j) (1-φ) ξ := by
    unfold locF
    exact (congrArg (act (vec h j)) (show (1:Func d)*phase ξ =
      φ*phase ξ+(1-φ)*phase ξ by ring)).trans
      (act_add hΩ.2.2.1 hΩ.2.2.2.1 _ (hp.mul (phase_smooth ξ)) (hq.mul (phase_smooth ξ)))
  rw [he]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  nlinarith [sq_nonneg (‖locF (vec h j) φ ξ‖ - ‖locF (vec h j) (1-φ) ξ‖)]


end Weyl.Fringe
