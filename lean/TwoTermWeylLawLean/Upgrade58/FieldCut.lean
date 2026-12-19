module
public import TwoTermWeylLawLean.Upgrade58.DiagonalMass
public import TwoTermWeylLawLean.UniformTube
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet Real Asymptotics

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

open Metric

def slope (k : V d → ℝ) (i : Fin d) (x : V d) := fderiv ℝ k x (axis i)

def scaleField (k : V d → ℝ) (u : Field d) : Field d where
  f x := k x * u.f x
  g i x := k x * u.g i x + slope k i x * u.f x
  tr y := k y * u.tr y

variable {u : Field d} {k : V d → ℝ}

theorem slope_cont (hk : ContDiff ℝ ∞ k) (i : Fin d) : Continuous (slope k i) :=
  (hk.continuous_fderiv (by simp)).clm_apply continuous_const

theorem scale_mem {μ : Measure (V d)} {f : Func d} (hf : MemLp f 2 μ)
    (hk : Continuous k) (hΩ : Domain Ω) (hμ : ∀ᵐ x ∂μ, x ∈ closure Ω) :
    MemLp (fun x => (k x : ℂ) * f x) 2 μ := by
  obtain ⟨C,hC⟩ := hΩ.2.2.2.1.isCompact_closure.exists_bound_of_continuousOn hk.continuousOn
  refine MemLp.of_le_mul hf ((Complex.continuous_ofReal.comp hk).aestronglyMeasurable.mul
    hf.aestronglyMeasurable) (c := C) ?_
  filter_upwards [hμ] with x hx
  rw [norm_mul,Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)

theorem scaled (hΩ : Domain Ω) (hk : ContDiff ℝ ∞ k) (hu : Essential Ω D u) :
    Essential Ω D (scaleField k u) := by
  have hd : ∀ᵐ x ∂dx Ω, x ∈ closure Ω :=
    (ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun _ hx => subset_closure hx
  refine ⟨⟨scale_mem hu.1.1 hk.continuous hΩ hd,scale_mem hu.1.2.1 hk.continuous hΩ
    ((wall_ae Ω).mono fun _ hx => hx.1),fun i => ?_⟩,?_⟩
  · refine ⟨(scale_mem (hu.1.2.2 i).1 hk.continuous hΩ hd).add
      (scale_mem hu.1.1 (slope_cont hk i) hΩ hd),fun φ hφ => ?_⟩
    let a := fun x => (k x : ℂ)
    have ha : ContDiff ℝ ∞ a := Complex.ofRealCLM.contDiff.comp hk
    refine Eq.trans ?_ (((hu.1.2.2 i).2 (a*φ) (ha.mul hφ)).trans ?_)
    · apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      dsimp only [scaleField]
      rw [((ha.differentiable (by simp) x).hasFDerivAt.mul
        (hφ.differentiable (by simp) x).hasFDerivAt).fderiv]
      have he : fderiv ℝ a x (axis i) = (slope k i x : ℂ) := by
        change fderiv ℝ (Complex.ofRealCLM ∘ k) x _ = _
        rw [fderiv_comp x Complex.ofRealCLM.differentiableAt (hk.differentiable (by simp) _),
          Complex.ofRealCLM.fderiv]
        rfl
      change _ = u.g i x * (a x * φ x) + u.f x *
        (a x * fderiv ℝ φ x (axis i) + φ x * fderiv ℝ a x (axis i))
      rw [he]
      unfold a
      ring
    · exact integral_congr_ae (Eventually.of_forall fun y => by
        dsimp only [scaleField,Pi.mul_apply,a]; ring)
  · filter_upwards [hu.2] with y hy
    simp [scaleField,hy]

theorem slope_square (hk : ContDiff ℝ ∞ k) (i : Fin d) (x : V d) :
    slope (k*k) i x = 2*k x*slope k i x := by
  unfold slope
  rw [((hk.differentiable (by simp) x).hasFDerivAt.mul
    (hk.differentiable (by simp) x).hasFDerivAt).fderiv]
  change k x * fderiv ℝ k x (axis i) + k x * fderiv ℝ k x (axis i) = _
  ring

end Weyl.Upgrade58.NonlocalRobinTraceNorm

