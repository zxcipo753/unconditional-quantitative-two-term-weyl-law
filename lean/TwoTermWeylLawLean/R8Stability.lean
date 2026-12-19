module
public import TwoTermWeylLawLean.R8SumMajorant
public import TwoTermWeylLawLean.R7Secants

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Riesz
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

/-- The global first Riesz sum is stable a full power below the
surface term, for arbitrary weak realizations on one partition. -/
theorem total_stability (hΩ : Domain Ω) (hD : MeasurableSet D)
    (ht : T.IsSymmetric) (hu : U.IsSymmetric)
    (hS : Realization Ω D T S) (hR : Realization Ω D U R) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      |total hR t - total hS t| ≤ C*‖T-U‖*t^d := by
  obtain ⟨A,hA,ha⟩ := cumulative_all hΩ hD hS .closed
  obtain ⟨B,hB,hb⟩ := cumulative_all hΩ hD hR .closed
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [ha,hb,eventually_gt_atTop 0] with t hat hbt hp
  rw [abs_sub_le_iff]
  have hh := total_bound hΩ hu hR hS t
  rw [norm_sub_rev U T] at hh
  constructor
  · refine (total_bound hΩ ht hS hR t).trans ?_
    rw [mul_comm (A+B),mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbt.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hA.le) (by positivity))) (norm_nonneg _)
  rw [mul_comm (A+B),mul_assoc]
  exact hh.trans (mul_le_mul_of_nonneg_left (hat.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right hB.le) (by positivity))) (norm_nonneg _))

theorem total_little (hΩ : Domain Ω) (hD : MeasurableSet D)
    (ht : T.IsSymmetric) (hu : U.IsSymmetric)
    (hS : Realization Ω D T S) (hR : Realization Ω D U R) :
    (fun t => total hR t - total hS t) =o[atTop] (fun t => t^(d+1)) := by
  obtain ⟨C,_,h⟩ := total_stability hΩ hD ht hu hS hR
  refine isLittleO_iff.mpr fun ε he => ?_
  filter_upwards [h,eventually_gt_atTop 0,eventually_ge_atTop (C*‖T-U‖/ε)] with t hh hp ht'
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < t^(d+1)),pow_succ]
  refine hh.trans ?_
  rw [mul_comm (t^d),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith [(div_le_iff₀ he).mp ht']) (by positivity)

end Weyl.Riesz
