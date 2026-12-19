module
public import TwoTermWeylLawLean.Upgrade58.FieldCut
public import TwoTermWeylLawLean.ClampedDimensions
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet Real Asymptotics

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}


variable {u : Field d} {k : V d → ℝ}

theorem square_cut (a b : ℝ) (z w : ℂ) :
    ‖(a:ℂ)*z + b*w‖^2 =
      (z*conj (((a*a:ℝ):ℂ)*z + ((2*a*b:ℝ):ℂ)*w)).re + ‖(b:ℂ)*w‖^2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,
    Complex.ofReal_im]
  ring

theorem cut_identity (hΩ : Domain Ω) (hk : ContDiff ℝ ∞ k) (hu : Essential Ω D u)
    (i : Fin d) :
    mass Ω ((scaleField k u).g i) =
      (pair Ω (u.g i) ((scaleField (k*k) u).g i)).re +
      mass Ω (fun x => slope k i x * u.f x) := by
  have hi : Integrable (fun x => u.g i x * conj ((scaleField (k*k) u).g i x)) (dx Ω) :=
    (hu.1.2.2 i).1.integrable_mul ((scaled hΩ (hk.mul hk) hu).1.2.2 i).1.star
  have hj := scale_mem hu.1.1 (slope_cont hk i) hΩ
    ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun _ hx => subset_closure hx)
  have he := integral_re hi
  simp only [RCLike.re_to_complex] at he
  have hr : Integrable (fun x => (u.g i x * conj ((scaleField (k*k) u).g i x)).re) (dx Ω) := hi.re
  rw [pair,← he,mass,mass,← integral_add hr hj.norm.integrable_sq]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only [scaleField,Pi.mul_apply]
  rw [slope_square hk]
  exact square_cut _ _ _ _

theorem localized_energy (hΩ : Domain Ω) (hk : ContDiff ℝ ∞ k)
    {μ : ℝ} (hu : ScalarMode Ω D 0 μ u) :
    ‖liftData (scaled hΩ hk hu.1).1‖^2 =
      (μ+1)*mass Ω (scaleField k u).f +
      ∑ i, mass Ω (fun x => slope k i x * u.f x) := by
  have hm {v : Field d} (hv : H1 Ω v) :
      ‖liftData hv‖^2 = mass Ω v.f + ∑ i, mass Ω (v.g i) := by
    rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_option]
    exact congrArg₂ (· + ·) (Clamped.mass_eq hv.1.coeFn_toLp)
      (Finset.sum_congr rfl fun i _ => Clamped.mass_eq (hv.2.2 i).1.coeFn_toLp)
  have hp : pair Ω u.f (scaleField (k*k) u).f = (mass Ω (scaleField k u).f : ℂ) := by
    rw [pair,mass,← integral_complex_ofReal]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    dsimp only [scaleField,Pi.mul_apply]
    rw [Complex.sq_norm,← Complex.mul_conj]
    simp only [map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
    ring
  have he := hu.2.2 (scaleField (k*k) u) (scaled hΩ (hk.mul hk) hu.1)
  rw [hp] at he
  simp only [Pi.zero_apply,Complex.ofReal_zero,zero_mul,integral_zero,add_zero] at he
  have he' := congrArg Complex.re he
  rw [Complex.re_sum,← Complex.ofReal_mul,Complex.ofReal_re] at he'
  rw [hm]
  simp_rw [cut_identity hΩ hk hu.1]
  rw [Finset.sum_add_distrib,he']
  ring

end Weyl.Upgrade58.NonlocalRobinTraceNorm

