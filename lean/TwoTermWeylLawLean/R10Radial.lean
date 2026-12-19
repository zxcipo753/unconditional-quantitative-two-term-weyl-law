module
public import TwoTermWeylLawLean.R9Column

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Fringe
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Packets
variable {d : ℕ} {Ω D : Set (V d)} {S : Spectrum d} {φ : Func d}


def weight (R y : ℝ) := 1 / (1+|y-R|)

theorem weight_cont (R : ℝ) : Continuous (weight R) := by
  unfold weight
  exact continuous_const.div (by fun_prop) (fun x => by positivity)

theorem log_interval {R : ℝ} (hR : 0 ≤ R) :
    (∫ y in (0:ℝ)..2*R, weight R y) = 2*Real.log (1+R) := by
  have h (a b : ℝ) : IntervalIntegrable (weight R) volume a b :=
    (weight_cont R).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (h 0 R) (h R (2*R))]
  have hl : (∫ y in (0:ℝ)..R, weight R y) = ∫ y in (0:ℝ)..R, 1 / ((1+R)-y) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hR]
    intro y hy
    simp only [weight,abs_of_nonpos (sub_nonpos.mpr hy.2)]
    ring
  have hr : (∫ y in R..2*R, weight R y) = ∫ y in R..2*R, 1 / (y+(1-R)) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith : R ≤ 2*R)]
    intro y hy
    simp only [weight,abs_of_nonneg (sub_nonneg.mpr hy.1)]
    ring
  rw [hl,hr,intervalIntegral.integral_comp_sub_left (fun x : ℝ => 1/x) (1+R),
    intervalIntegral.integral_comp_add_right (fun x : ℝ => 1/x) (1-R),
    show 1+R-R=1 by ring,sub_zero,show R+(1-R)=1 by ring,show 2*R+(1-R)=1+R by ring,
    integral_one_div_of_pos zero_lt_one (by positivity),div_one,two_mul]

theorem log_ball (hd : 0 < d) {R : ℝ} (hR : 0 ≤ R) :
    (∫ ξ in ball (0 : V d) (2*R), weight R ‖ξ‖) ≤
      d*omega d*((2*R)^(d-1)*(2*Real.log (1+R))) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let f := (Iio (2*R)).indicator (weight R)
  have he : (ball (0 : V d) (2*R)).indicator (fun ξ => weight R ‖ξ‖) = fun ξ => f ‖ξ‖ := by
    ext ξ; simp [f,indicator,mem_ball]
  rw [← integral_indicator measurableSet_ball,he,integral_fun_norm_addHaar volume f,
    finrank_euclideanSpace_fin,Windows.ball_unit hd,nsmul_eq_mul,smul_eq_mul]
  have hx : (fun y => y^(d-1)*f y) =
      (Iio (2*R)).indicator (fun y => y^(d-1)*weight R y) := by
    ext y
    by_cases hy : y ∈ Iio (2*R) <;> simp [f,hy]
  simp only [smul_eq_mul]
  rw [hx,setIntegral_indicator measurableSet_Iio,
    show Ioi (0:ℝ) ∩ Iio (2*R) = Ioo 0 (2*R) by rfl,
    setIntegral_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le (by positivity : 0 ≤ 2*R),
    ← log_interval hR,← mul_assoc]
  have ho : 0 ≤ omega d := by rw [← Windows.ball_unit hd]; exact measureReal_nonneg
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← intervalIntegral.integral_const_mul]
  have hw := weight_cont R
  exact intervalIntegral.integral_mono_on (by positivity)
    ((continuous_id.pow _ |>.mul hw).intervalIntegrable _ _)
    ((continuous_const.mul hw).intervalIntegrable _ _)
    (fun y hy => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy.1 hy.2 _)
      (by unfold weight; positivity))


end Weyl.Fringe
