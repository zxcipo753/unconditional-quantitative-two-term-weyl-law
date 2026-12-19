module
public import TwoTermWeylLawLean.R8Excess

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Riesz
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

theorem density_int (hS : Realization Ω D T S) (t : ℝ) :
    Integrable (density hS t) (dx Ω) :=
  integrable_finsetSum _ fun i _ => (hS.1 i).1.choose.1.1.norm.integrable_sq.const_mul _

theorem spatial_gap (hS : Realization Ω D T S) (hR : Realization Ω D U R) (t : ℝ) :
    (∫ x, |density hR t x - density hS t x| ∂dx Ω) ≤ gapSize hS hR t + gapSize hR hS t := by
  obtain ⟨hi,he⟩ := excess_bound hS hR t
  obtain ⟨hj,hf⟩ := excess_bound hR hS t
  simp_rw [gap_balance hS hR]
  refine (integral_mono (hi.sub hj).abs (hi.abs.add hj.abs) fun _ => abs_sub _ _).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hi.abs hj.abs]
  exact add_le_add he hf

/-- Spatial L¹ perturbation at the first Riesz level, with half
a power of saving relative to the surface order. -/
theorem spatial_stability (hΩ : Domain Ω) (hD : MeasurableSet D)
    (ht : T.IsSymmetric) (hu : U.IsSymmetric)
    (hS : Realization Ω D T S) (hR : Realization Ω D U R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in atTop,
      (∫ x, |density hR t x - density hS t x| ∂dx Ω) ≤ C*‖T-U‖ * √t*t^d := by
  obtain ⟨A,hA,ha⟩ := gap_size hΩ hD ht hu hS hR
  obtain ⟨B,hB,hb⟩ := gap_size hΩ hD hu ht hR hS
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [ha,hb] with t h₁ h₂
  rw [norm_sub_rev U T] at h₂
  exact (spatial_gap hS hR t).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end Weyl.Riesz
