module
public import TwoTermWeylLawLean.R7MeanResidual

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ ψ : Func d}

def meanValue (h : BasisFor Ω D σ S) (c : Cut) (x : V d) (t : ℝ) :=
  ∑ j ∈ (finite_below h c t).toFinset, (t^2-S.μ j)*‖(S.φ j).f x‖^2

theorem mean_order (h : BasisFor Ω D σ S) (c : Cut) (x : V d) :
    MonotoneOn (meanValue h c x) (Ioi 0) := by
  intro s hs t _ hst
  have hp := pow_le_pow_left₀ (le_of_lt hs) hst 2
  let L := fun u => (finite_below h c u).toFinset
  have hi (j u) : j ∈ L u ↔ c.test (S.μ j) (u^2) := (finite_below h c u).mem_toFinset
  have hsub : L s ⊆ L t := by
    intro j hj
    rw [hi] at hj ⊢
    cases c <;> simp only [Cut.test] at hj ⊢ <;> linarith
  refine le_trans (b:=∑ j ∈ L s, (t^2-S.μ j)*‖(S.φ j).f x‖^2) ?_ ?_
  · exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
      (sub_le_sub hp le_rfl) (sq_nonneg _)
  refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ => mul_nonneg ?_ (sq_nonneg _)
  rw [hi] at hj
  cases c <;> simp only [Cut.test] at hj <;> linarith

theorem error_eq (h : BasisFor Ω D σ S) (c : Cut) (x : V d) (t : ℝ) :
    meanError h c t x = meanValue h c x t - mainMean d t := rfl

end Weyl.Packets
