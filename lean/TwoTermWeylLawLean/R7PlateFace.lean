module
public import TwoTermWeylLawLean.R7PlateDelay

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal ComplexConjugate

namespace Weyl.HalfSpace

variable {d p : ℕ}

def surfaceRadius (α : ℝ) := surface α ^ (-1/4:ℝ)

theorem radius_volume (hd : 2 ≤ d) {α : ℝ} (hl : -1 < α) (hu : α < 1) :
    volume.real (ball (0:V (d-1)) (surfaceRadius α)) =
      omega (d-1) * surface α ^ ((1-(d:ℝ))/4) := by
  have hp := (surface_pos hl hu).1
  have hr : 0 < surfaceRadius α := Real.rpow_pos_of_pos hp _
  rw [measureReal_def,Measure.addHaar_ball_of_pos volume _ hr,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),finrank_euclideanSpace_fin,← measureReal_def,
    Windows.ball_unit (show 0 < d-1 by omega),surfaceRadius,← Real.rpow_mul_natCast hp.le,
    Nat.cast_sub (by omega),Nat.cast_one,mul_comm]
  congr 2
  ring

/-- The first term includes the threshold disk at α = 0. The determinant
has a strictly decaying pair only away from that threshold. -/
def freeFace (d : ℕ) (α N : ℝ) :=
  (volume.real (ball (0:V (d-1)) (surfaceRadius α)) -
    (∫ η in ball (0:V (d-1)) 1, freeAngle α ‖η‖) / Real.pi) /
      (2*Real.pi)^(d-1) - face d N

theorem free_limit (hd : 2 ≤ d) {α : ℝ} (hl : -1 / ((d:ℝ)-1) < α) (hu : α < 1) :
    Tendsto (freeFace d α) atTop (𝓝 (freeCoeff d α)) := by
  have he := radius_volume hd (admissible hd hl) hu
  unfold freeFace
  simp only [he,phase_ball hd]
  have hh := (face_limit hd).const_sub ((omega (d-1) * surface α ^ ((1-(d:ℝ))/4) -
    ((d:ℝ)-1) * omega (d-1) * (∫ t in (0:ℝ)..1, t^(d-2)*freeAngle α t) / Real.pi) /
      (2*Real.pi)^(d-1))
  convert hh using 2
  unfold freeCoeff surface centre spread b a
  ring

end Weyl.HalfSpace
