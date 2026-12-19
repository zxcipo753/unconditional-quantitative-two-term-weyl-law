module
public import TwoTermWeylLawLean.R6Operator

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}


theorem robin_count (hΩ : Domain Ω) (hD : MeasurableSet D) (hσ : MemLp σ ⊤ (area Ω))
    (h : BasisFor Ω D σ S) (c : Cut) :
    Tendsto (fun t => count S.μ c 1 t / t^d) atTop (𝓝 (a d * vol Ω)) := by
  obtain ⟨U,ht,_,he⟩ := multiplier hσ
  exact operator_count hΩ hD ht ((multiplier_iff hD he).mpr h) c

/-- Convergence in total variation of the rescaled diagonal densities.
The local statement supplies almost-everywhere convergence and the
operator estimate accounts for all mass, including the boundary layer. -/
theorem global_L1 (hΩ : Domain Ω) (hD : MeasurableSet D) (hσ : MemLp σ ⊤ (area Ω))
    (h : BasisFor Ω D σ S) (c : Cut) :
    Tendsto (fun t : ℝ => ∫ x, |diagonal S c t x / t^d - a d| ∂dx Ω) atTop (𝓝 0) := by
  have := finite_dx hΩ.2.2.2.1
  refine l1_of_mass (f:=fun t x => diagonal S c t x / t^d) ?_ ?_
    ((pointwise hΩ h).mono fun _ hx => hx c) ?_
  · intro t
    simp only [diagonal_finite c t _ (finite_below h c t)]
    exact (integrable_finsetSum _ fun i _ => (h.1 i).1.1.1.norm.integrable_sq).div_const _
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht x
    rw [diagonal_finite c t x (finite_below h c t)]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  simp only [integral_div,trace_count h,integral_const,smul_eq_mul]
  rw [mul_comm]
  simpa only [measureReal_def,dx,Measure.restrict_apply_univ,vol] using robin_count hΩ hD hσ h c

end Weyl.Packets
