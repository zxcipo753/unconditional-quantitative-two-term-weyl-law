module
public import TwoTermWeylLawLean.R7PlateFace
public import TwoTermWeylLawLean.R7FaceRate

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology

namespace Weyl.HalfSpace

variable {d m : ℕ} {α N : ℝ}

/-- The Abel error cancels exactly between the free plate and any
clamped model at the same time, including the threshold parameter. -/
theorem face_difference (hd : 2 ≤ d) (hm : 2 ≤ m)
    (hl : -1 / ((d:ℝ)-1) < α) (hu : α < 1) (N : ℝ) :
    freeFace d α N - (-face d N - penalty m d) = freeCoeff d α - clampCoeff m d := by
  have hh := (free_limit hd hl hu).sub (clamped_limit hd hm)
  apply tendsto_nhds_unique _ hh
  apply tendsto_const_nhds.congr'
  filter_upwards with t
  unfold freeFace
  ring

/-- One common bound independent of both the clamping order and the
admissible Poisson ratio. -/
theorem common_rate (hd : 2 ≤ d) (hm : 2 ≤ m)
    (hl : -1 / ((d:ℝ)-1) < α) (hu : α < 1) (hN : 0 < N) :
    |freeFace d α N - freeCoeff d α| ≤ rimConstant d * (1/N) ∧
    |-face d N - penalty m d - clampCoeff m d| ≤ rimConstant d * (1/N) := by
  have he := face_difference hd hm hl hu N
  rw [coefficient_eq hd hm] at he ⊢
  rw [show freeFace d α N - freeCoeff d α = -(face d N - b d) by linarith,
    show -face d N - penalty m d - (-b d - penalty m d) = -(face d N - b d) by ring,
    abs_neg]
  exact ⟨face_rate hd hN,face_rate hd hN⟩

end Weyl.HalfSpace
