module

public import TwoTermWeylLawLean.FormBasis
public import TwoTermWeylLawLean.BulkCompact
public import TwoTermWeylLawLean.NeumannMode

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace

namespace Weyl.Boundary
open Dirichlet

variable {d : ℕ} {Ω : Set (V d)}

theorem neumann_basis (hΩ : Domain Ω) : ∃ S, BasisFor Ω ∅ 0 S := by
  have := (bulk_closed hΩ).completeSpace_coe
  refine form_basis hΩ (inc Ω) (compact_inc hΩ) (fun _ h => bulk_total hΩ h)
    (ContinuousLinearMap.id ℂ (bulk Ω)) (fun _ _ => rfl) ?_ 1 ?_
  · intro x
    change ‖x‖^2 ≤ 2 * ⟪x,x⟫.re
    rw [inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow]
    change ‖x‖^2 ≤ 2 * ((‖x‖^2 : ℝ) : ℂ).re
    rw [Complex.ofReal_re]
    nlinarith
  · intro μ u hu
    apply smooth_neumann hΩ (μ := μ) (u := u)
    intro v
    simpa only [Complex.ofReal_add,Complex.ofReal_one,ContinuousLinearMap.id_apply] using hu v

theorem wall_basis (hΩ : Domain Ω) (w : Wall) : ∃ S, BasisFor Ω (w.D Ω) 0 S := by
  cases w
  · exact Dirichlet.basis hΩ
  · exact neumann_basis hΩ

end Weyl.Boundary
