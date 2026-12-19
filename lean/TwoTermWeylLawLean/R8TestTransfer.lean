module
public import TwoTermWeylLawLean.R8SpatialLittle

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Riesz
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

theorem tested_little (hΩ : Domain Ω) (hD : MeasurableSet D)
    (ht : T.IsSymmetric) (hu : U.IsSymmetric)
    (hS : Realization Ω D T S) (hR : Realization Ω D U R)
    {ψ : ℝ → Func d} {M : ℝ} (hψ : ∀ᶠ t in atTop,
      AEStronglyMeasurable (ψ t) (dx Ω) ∧ ∀ᵐ x ∂dx Ω, ‖ψ t x‖ ≤ M) :
    (fun t => tested hR ψ t - tested hS ψ t) =o[atTop] (fun t => t^(d+1)) := by
  have h := (spatial_little hΩ hD ht hu hS hR).const_mul_left M
  refine isLittleO_iff.mpr fun ε he => ?_
  filter_upwards [hψ,isLittleO_iff.mp h he] with t h₀ hh
  have hi := ((density_int hR t).sub (density_int hS t)).abs.const_mul M
  refine le_trans ?_ ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans hh))
  rw [tested,tested,← integral_sub (test_int hR h₀.1 h₀.2 _) (test_int hS h₀.1 h₀.2 _),
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le hi ?_
  filter_upwards [h₀.2] with x hx
  simp only [← mul_sub,← Complex.ofReal_sub,norm_mul,
    Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

/-- Transfer an arbitrary two-term model, including moving bulk weights. -/
theorem tested_transfer (hΩ : Domain Ω) (hD : MeasurableSet D)
    (ht : T.IsSymmetric) (hu : U.IsSymmetric)
    (hS : Realization Ω D T S) (hR : Realization Ω D U R)
    {ψ : ℝ → Func d} {M : ℝ} (hψ : ∀ᶠ t in atTop,
      AEStronglyMeasurable (ψ t) (dx Ω) ∧ ∀ᵐ x ∂dx Ω, ‖ψ t x‖ ≤ M)
    {model : ℝ → ℂ}
    (h : (fun t => tested hS ψ t - model t) =o[atTop] (fun t => t^(d+1))) :
    (fun t => tested hR ψ t - model t) =o[atTop] (fun t => t^(d+1)) := by
  simpa only [sub_add_sub_cancel] using ((tested_little hΩ hD ht hu hS hR hψ).add h)

end Weyl.Riesz
