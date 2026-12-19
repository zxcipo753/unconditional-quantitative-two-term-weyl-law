module

public import TwoTermWeylLawLean.JetCalculus

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Jet

open Variation

variable {d k j : ℕ}

variable {P J : V k → V d}

/-- Differentiate each coordinate equation, then extend linearly in
the direction tested against the derivative of the position. -/
theorem differentiated_normal (hP : ContDiff ℝ ∞ P) (hJ : ContDiff ℝ ∞ J)
    (hj : 2 ≤ j)
    (he : ∀ i, same (j-1) (fun s => ⟪J s,fderiv ℝ P s (axis i)⟫) (fun _ => 0))
    (x y : V k) :
    ⟪J 0,fderiv ℝ (fderiv ℝ P) 0 x y⟫ + ⟪fderiv ℝ J 0 x,fderiv ℝ P 0 y⟫ = 0 := by
  have hQ : ContDiff ℝ ∞ (fderiv ℝ P) := hP.fderiv_right (by simp)
  have haxis (i : Fin k) :
      ⟪J 0,fderiv ℝ (fderiv ℝ P) 0 x (axis i)⟫ +
        ⟪fderiv ℝ J 0 x,fderiv ℝ P 0 (axis i)⟫ = 0 := by
    have ht := (first_test hQ x).apply_map (TestD.const 0 x (axis i))
    rw [map_zero,zero_add] at ht
    exact (he i).test (by omega) ((first_test hJ x).dot ht) (TestD.const 0 x 0)
  rw [← axis_expansion y,map_sum,map_sum,inner_sum,inner_sum,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul,map_smul,real_inner_smul_right,real_inner_smul_right,
    ← mul_add,haxis,mul_zero]

/-- The exterior derivative of the normal one-form vanishes. -/
theorem normal_symmetry (hP : ContDiff ℝ ∞ P) (hJ : ContDiff ℝ ∞ J)
    (hj : 2 ≤ j)
    (he : ∀ i, same (j-1) (fun s => ⟪J s,fderiv ℝ P s (axis i)⟫) (fun _ => 0))
    (x y : V k) :
    ⟪fderiv ℝ J 0 x,fderiv ℝ P 0 y⟫ = ⟪fderiv ℝ J 0 y,fderiv ℝ P 0 x⟫ := by
  have h₁ := differentiated_normal hP hJ hj he x y
  have h₂ := differentiated_normal hP hJ hj he y x
  rw [(hP.contDiffAt.isSymmSndFDerivAt (by simp)).eq x y] at h₁
  linarith

end Jet
end Weyl
