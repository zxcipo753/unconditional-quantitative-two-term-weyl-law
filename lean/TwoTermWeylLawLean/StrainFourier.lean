module
public import TwoTermWeylLawLean.Upgrade58.InnerCut

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Strain
open Dirichlet Boundary Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω U : Set (V d)} {u : VectorField d}

theorem matrix_bound (a b x y : ℂ) (h : a*b = x*y) :
    ‖a‖^2 ≤ ‖a+b‖^2 + ‖x‖^2 + ‖y‖^2 := by
  have he := congrArg norm h
  rw [norm_mul,norm_mul] at he
  have hn := norm_sub_norm_le a (-b)
  rw [norm_neg,sub_neg_eq_add] at hn
  have hm := norm_sub_norm_le (-b) a
  rw [norm_neg,norm_sub_rev,sub_neg_eq_add] at hm
  have hh := pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
    (show -‖a+b‖ ≤ ‖a‖-‖b‖ ∧ ‖a‖-‖b‖ ≤ ‖a+b‖ by constructor <;> linarith)) 2
  rw [sq_abs] at hh
  nlinarith [sq_nonneg (‖x‖-‖y‖),sq_nonneg ‖b‖]

theorem pair_bound (hΩ : Domain Ω) (w : Fin d → graph Ω) (i j : Fin d) :
    ‖(w i).val (some j)‖^2 ≤
      ‖(w i).val (some j) + (w j).val (some i)‖^2 +
      ‖(w i).val (some i)‖^2 + ‖(w j).val (some j)‖^2 := by
  have ho := hΩ.2.2.1
  have hb := hΩ.2.2.2.1
  have hh (a b : Space Ω) (ξ : V d) :
      transform Ω (a+b : Space Ω) ξ = transform Ω a ξ + transform Ω b ξ := by
    have hp := bounded_memLp ho hb (phase_smooth ξ).continuous
    rw [transform_eq ho,transform_eq ho,transform_eq ho,
      ← test_eq hp,← test_eq hp,← test_eq hp,inner_add_right]
  have hi (a : Space Ω) := (transform_sq ho hb a).1
  simp only [← (transform_sq ho hb _).2]
  rw [← integral_add (hi _) (hi _),← integral_add _ (hi _)]
  swap
  · exact (hi _).add (hi _)
  refine integral_mono (hi _) (((hi _).add (hi _)).add (hi _)) fun ξ => ?_
  simp only [hh]
  apply matrix_bound
  simp only [transform_graph ho hb]
  ring

end Weyl.Strain
