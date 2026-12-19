module
public import TwoTermWeylLawLean.R7Face

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal ComplexConjugate

namespace Weyl.HalfSpace

variable {d p : ℕ}

theorem mass_rate {N r : ℝ} (hN : 0 < N) (hr : 0 < r) :
    |normalMass N r - 1/4| ≤ 1/N * r⁻¹ := by
  have ht : 0 < 2*N*r := by positivity
  have hp := Real.pi_gt_three
  have hu : 0 < (2*N*r)⁻¹ := by positivity
  rw [mass_eq hN,abs_sub_comm,
    show 1/4 - Real.arctan (2*N*r)/(2*Real.pi) =
      Real.arctan (2*N*r)⁻¹/(2*Real.pi) by
        rw [Real.arctan_inv_of_pos ht]; field_simp; ring,
    abs_of_nonneg (div_nonneg (Real.arctan_nonneg.mpr hu.le) (by positivity))]
  refine (div_le_div_of_nonneg_right (Real.arctan_le_self hu.le)
    (by positivity : 0 ≤ 2*Real.pi)).trans ?_
  field_simp
  linarith

end Weyl.HalfSpace
