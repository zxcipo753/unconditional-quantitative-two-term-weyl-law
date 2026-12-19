module
public import TwoTermWeylLawLean.R7AngleBounds

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal ComplexConjugate

namespace Weyl.HalfSpace

variable {d p : ℕ}

def delay (m : ℕ) (η : V d) := (angle m η (height η)).re / Real.pi

theorem delay_bounds {m : ℕ} (hm : 2 ≤ m) {η : V d} (hη : η ∈ ball (0:V d) 1) :
    0 < delay m η ∧ delay m η < ((m:ℝ)-1)/2 := by
  have hn : (Finset.Ico 1 m).Nonempty := ⟨1,Finset.mem_Ico.mpr ⟨le_rfl,hm⟩⟩
  rw [delay,angle,Complex.re_sum]
  refine ⟨div_pos (Finset.sum_pos (fun j hj => (mode_bounds hη hj).1) hn) Real.pi_pos,?_⟩
  rw [div_lt_iff₀ Real.pi_pos]
  refine lt_of_lt_of_eq (Finset.sum_lt_sum_of_nonempty hn fun j hj => (mode_bounds hη hj).2) ?_
  rw [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub (by omega),Nat.cast_one]
  ring

theorem delay_int {m : ℕ} (hm : 2 ≤ m) :
    IntegrableOn (delay m) (ball (0:V d) 1) := by
  have hi : IntegrableOn (fun _ : V d => ((m:ℝ)-1)/2) (ball 0 1) :=
    integrableOn_const measure_ball_lt_top.ne
  refine hi.mono' ((angle_measurable m).div_const _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with η hη
  obtain ⟨ha,hb⟩ := delay_bounds hm hη
  rw [Real.norm_of_nonneg ha.le]
  exact hb.le

def penalty (m d : ℕ) :=
  (∫ η in ball (0:V (d-1)) 1, delay m η) / (2*Real.pi)^(d-1)

theorem penalty_pos {m : ℕ} (hm : 2 ≤ m) : 0 < penalty m d := by
  apply div_pos _ (by positivity)
  have hh : (0 : V (d-1) → ℝ) ≤ᵐ[volume.restrict (ball 0 1)] delay m := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with η hη
    exact (delay_bounds hm hη).1.le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hh (delay_int hm)]
  exact lt_of_lt_of_le (measure_ball_pos volume 0 zero_lt_one) (measure_mono
    fun _ hη => ⟨(delay_bounds hm hη).1.ne',hη⟩)

theorem coefficient_eq (hd : 2 ≤ d) {m : ℕ} (hm : 2 ≤ m) :
    clampCoeff m d = -b d - penalty m d := by
  have he : clampCoeff m d =
      (∫ η in ball (0:V (d-1)) 1, (-1/4:ℝ) - delay m η) / (2*Real.pi)^(d-1) := by
    simp only [clampCoeff,delay,angle,Complex.re_sum,decay,root,height]
  rw [he,integral_sub (integrableOn_const measure_ball_lt_top.ne) (delay_int hm),
    setIntegral_const,smul_eq_mul,Windows.ball_unit (show 0 < d-1 by omega),penalty,b,a]
  ring

theorem clamp_strict (hd : 2 ≤ d) {m : ℕ} (hm : 2 ≤ m) :
    clampCoeff m d < -b d := by
  rw [coefficient_eq hd hm]
  exact sub_lt_self _ (penalty_pos hm)

theorem clamped_limit (hd : 2 ≤ d) {m : ℕ} (hm : 2 ≤ m) :
    Tendsto (fun N => -face d N - penalty m d) atTop (𝓝 (clampCoeff m d)) := by
  rw [coefficient_eq hd hm]
  exact (face_limit hd).neg.sub_const _

end Weyl.HalfSpace
