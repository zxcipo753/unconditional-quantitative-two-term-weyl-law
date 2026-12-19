module
public import TwoTermWeylLawLean.R7PlateBoundary

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal ComplexConjugate

namespace Weyl.HalfSpace

variable {d p : ℕ}

theorem free_measurable (α : ℝ) : Measurable (freeAngle α) := by
  unfold freeAngle
  refine Measurable.ite (measurableSet_eq_fun (by fun_prop) (by fun_prop))
    measurable_const ?_
  fun_prop

theorem free_bounds (α r : ℝ) : 0 ≤ freeAngle α r ∧ freeAngle α r ≤ Real.pi/2 := by
  unfold freeAngle
  split
  · exact ⟨by positivity,le_rfl⟩
  exact ⟨Real.arctan_nonneg.mpr (by positivity),(Real.arctan_lt_pi_div_two _).le⟩

theorem free_integrable (α : ℝ) :
    IntegrableOn (fun η : V d => freeAngle α ‖η‖) (ball 0 1) := by
  refine (integrableOn_const (C:=Real.pi/2) measure_ball_lt_top.ne).mono'
    (((free_measurable α).comp continuous_norm.measurable).aestronglyMeasurable) ?_
  filter_upwards with η
  rw [Real.norm_of_nonneg (free_bounds _ _).1]
  exact (free_bounds _ _).2

theorem phase_ball (hd : 2 ≤ d) (α : ℝ) :
    (∫ η in ball (0:V (d-1)) 1, freeAngle α ‖η‖) =
      ((d:ℝ)-1) * omega (d-1) * ∫ t in (0:ℝ)..1, t^(d-2) * freeAngle α t := by
  have hd' : 0 < d-1 := by omega
  have : Nonempty (Fin (d-1)) := Fin.pos_iff_nonempty.mp hd'
  let f := (Iio (1:ℝ)).indicator (freeAngle α)
  have he : (ball (0 : V (d-1)) 1).indicator (fun x => freeAngle α ‖x‖) =
      fun x => f ‖x‖ := by
    ext x; simp [f,indicator,mem_ball]
  rw [← integral_indicator measurableSet_ball,he,integral_fun_norm_addHaar volume f,
    finrank_euclideanSpace_fin,Windows.ball_unit hd',nsmul_eq_mul,smul_eq_mul]
  have hx : (fun y => y^(d-1-1)*f y) = (Iio (1:ℝ)).indicator (fun y => y^(d-2)*freeAngle α y) := by
    funext y
    simp [f,indicator,show d-1-1=d-2 by omega]
  simp only [smul_eq_mul]
  rw [hx,setIntegral_indicator measurableSet_Iio,show Ioi (0:ℝ) ∩ Iio 1 = Ioo 0 1 by rfl,
    setIntegral_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    Nat.cast_sub (by omega),Nat.cast_one]
  ring

end Weyl.HalfSpace
