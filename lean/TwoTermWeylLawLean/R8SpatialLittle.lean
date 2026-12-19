module
public import TwoTermWeylLawLean.R8SpatialMean
public import TwoTermWeylLawLean.R8Stability

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Riesz
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

theorem spatial_little (hΩ : Domain Ω) (hD : MeasurableSet D)
    (ht : T.IsSymmetric) (hu : U.IsSymmetric)
    (hS : Realization Ω D T S) (hR : Realization Ω D U R) :
    (fun t => ∫ x, |density hR t x - density hS t x| ∂dx Ω) =o[atTop]
      (fun t => t^(d+1)) := by
  obtain ⟨C,_,h⟩ := spatial_stability hΩ hD ht hu hS hR
  refine isLittleO_iff.mpr fun ε he => ?_
  filter_upwards [h,eventually_gt_atTop 0,eventually_ge_atTop ((C*‖T-U‖/ε)^2)]
    with t hh hp hq
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _),
    Real.norm_eq_abs,abs_of_pos (by positivity : 0 < t^(d+1))]
  have hk := (div_le_iff₀ he).mp (Real.le_sqrt_of_sq_le hq)
  refine hh.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hk (Real.sqrt_nonneg _)) (pow_nonneg hp.le d)).trans_eq ?_)
  rw [mul_comm (√t) ε,mul_assoc ε,Real.mul_self_sqrt hp.le,pow_succ]
  ring

def tested (hS : Realization Ω D T S) (ψ : ℝ → Func d) (t : ℝ) :=
  ∫ x, ψ t x * (density hS t x : ℂ) ∂dx Ω

theorem test_int (hS : Realization Ω D T S) {f : Func d} {M : ℝ}
    (hf : AEStronglyMeasurable f (dx Ω)) (hb : ∀ᵐ x ∂dx Ω, ‖f x‖ ≤ M) (t : ℝ) :
    Integrable (fun x => f x * (density hS t x : ℂ)) (dx Ω) := by
  have hi := density_int hS t
  refine (hi.abs.const_mul M).mono' (hf.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable
    hi.aestronglyMeasurable)) ?_
  filter_upwards [hb] with x h
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

end Weyl.Riesz
