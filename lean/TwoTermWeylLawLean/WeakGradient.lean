module

public import TwoTermWeylLawLean.BulkCompact
public import TwoTermWeylLawLean.ClampedDimensions

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Plate
open Dirichlet Boundary

variable {d : ℕ} {Ω U : Set (V d)} {f : Func d}

/-- The maximal gradient graph tested only against smooth functions
vanishing on the boundary. No wall measure or trace data are needed. -/
def weak (Ω : Set (V d)) : Submodule ℂ (Data Ω) where
  carrier := {u | ∀ i : Fin d, ∀ φ : Func d, ContDiff ℝ ∞ φ →
    (∀ x ∈ frontier Ω, φ x = 0) →
    ⟪test Ω φ,u (some i)⟫ + ⟪test Ω (partialAt i φ),u none⟫ = 0}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv i φ hφ hz
    simp only [PiLp.add_apply,inner_add_right,add_add_add_comm _ _ ⟪test Ω (partialAt i φ),u none⟫,
      hu i φ hφ hz,hv i φ hφ hz,add_zero]
  smul_mem' := by
    intro c u hu i φ hφ hz
    simp only [PiLp.smul_apply,inner_smul_right,← mul_add,hu i φ hφ hz,mul_zero]

theorem weak_closed (Ω : Set (V d)) : IsClosed (weak Ω : Set (Data Ω)) := by
  change IsClosed {u : Data Ω | ∀ i : Fin d, ∀ φ : Func d, ContDiff ℝ ∞ φ →
    (∀ x ∈ frontier Ω, φ x = 0) →
    ⟪test Ω φ,u (some i)⟫ + ⟪test Ω (partialAt i φ),u none⟫ = 0}
  simp only [ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const

def value (Ω : Set (V d)) : weak Ω →L[ℂ] Space Ω :=
  (PiLp.proj 2 _ none).comp (weak Ω).subtypeL

theorem smooth_data (hΩ : Domain Ω) (hf : ContDiff ℝ ∞ f) :
    ∃ w : weak Ω, ⇑(value Ω w) =ᵐ[dx Ω] f ∧ ‖w‖^2 = mass Ω f + energy Ω 1 f := by
  have hm {g : Func d} (hg : ContDiff ℝ ∞ g) :=
    bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 hg.continuous
  let u := (hm hf).toLp f
  let v := fun i => (hm (smooth_partial hf i)).toLp _
  let w : Data Ω := WithLp.toLp 2 fun j => j.elim u v
  have hw : w ∈ weak Ω := by
    intro i φ hφ hz
    change ⟪test Ω φ,v i⟫ + ⟪test Ω (partialAt i φ),u⟫ = 0
    have hi : Integrable (fun x => v i x * φ x) (dx Ω) :=
      (Lp.memLp (v i)).integrable_mul (hm hφ)
    have hj : Integrable (fun x => u x * partialAt i φ x) (dx Ω) :=
      (Lp.memLp u).integrable_mul (hm (smooth_partial hφ i))
    rw [test_eq (hm hφ),test_eq (hm (smooth_partial hφ i)),← integral_add hi hj]
    refine Eq.trans ?_ (integral_deriv_zero hΩ.2.2.1 hΩ.2.2.2.1 (Impact.wall_null hΩ)
      (hf.mul hφ) (fun y hy => by simp [hz y hy]) (axis i))
    apply integral_congr_ae
    filter_upwards [(hm hf).coeFn_toLp,(hm (smooth_partial hf i)).coeFn_toLp] with x hx hi
    change v i x * φ x + u x * partialAt i φ x = fderiv ℝ (f * φ) x (axis i)
    rw [show v i x = _ from hi,show u x = _ from hx,
      (((hf.differentiable (by simp) x).hasFDerivAt).mul
        ((hφ.differentiable (by simp) x).hasFDerivAt)).fderiv]
    change partialAt i f x * φ x + f x * partialAt i φ x =
      f x * partialAt i φ x + φ x * partialAt i f x
    ring
  refine ⟨⟨w,hw⟩,(hm hf).coeFn_toLp,?_⟩
  change ‖w‖^2 = _
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_option,Clamped.energy_one hΩ hf]
  exact congrArg₂ (· + ·) (Clamped.mass_eq (hm hf).coeFn_toLp)
    (Finset.sum_congr rfl fun i _ => Clamped.mass_eq (hm (smooth_partial hf i)).coeFn_toLp)

end Weyl.Plate
