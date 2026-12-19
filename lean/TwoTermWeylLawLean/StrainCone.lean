module
public import TwoTermWeylLawLean.Upgrade58.InteriorBound

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Strain
open Dirichlet Boundary

variable {d : ℕ} {Ω U : Set (V d)} {u : VectorField d}

open scoped NNReal

theorem cone {x : V d} {r b s : ℝ} (hb : |b| ≤ r/4)
    (hs : 0 < s) (i j : Fin d) (c : ℝ) (h : r*s ≤ sd Ω (x + s • c • axis i)) :
    r/2*s ≤ sd Ω (x + s • (c • axis i + b • axis j)) := by
  let y := x + s • c • axis i
  let z := x + s • (c • axis i + b • axis j)
  have he : dist y z ≤ s*(r/4) := by
    simp only [z,smul_add,← add_assoc,show x + s • c • axis i = y from rfl]
    rw [dist_self_add_right,norm_smul,norm_smul,Real.norm_of_nonneg hs.le,Real.norm_eq_abs]
    simpa [axis] using mul_le_mul_of_nonneg_left hb hs.le
  have h₁ (S : Set (V d)) : |infDist y S - infDist z S| ≤ s*(r/4) := by
    simpa [Real.dist_eq] using ((lipschitz_infDist_pt S).dist_le_mul y z).trans
      (show ((1:NNReal):ℝ) * dist y z ≤ s*(r/4) by simpa using he)
  change r*s ≤ infDist y Ωᶜ - infDist y Ω at h
  change r/2*s ≤ infDist z Ωᶜ - infDist z Ω
  linarith [(abs_le.mp (h₁ Ωᶜ)).2,(abs_le.mp (h₁ Ω)).1]

end Weyl.Strain
