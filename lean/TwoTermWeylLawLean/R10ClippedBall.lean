module
public import TwoTermWeylLawLean.R10Kernel

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Fringe
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Packets
variable {d : ℕ} {Ω D : Set (V d)} {S : Spectrum d} {φ : Func d}


def multiplier (d : ℕ) := d*omega d*2^(d-1)

theorem clipped_ball {A u : ℝ} (hA : 0 ≤ A) (hu : 0 ≤ u) (hd : 0 < d) {R : ℝ} (hR : 0 ≤ R) :
    (∫ ξ in ball (0 : V d) (2*R), clipped A u (‖ξ‖-R)) ≤
      multiplier d * (∫ y, clipped A u y) * R^(d-1) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let f := (Iio (2*R)).indicator (fun y => clipped A u (y-R))
  have he : (ball (0 : V d) (2*R)).indicator (fun ξ => clipped A u (‖ξ‖-R)) = fun ξ => f ‖ξ‖ := by
    ext ξ; simp [f,indicator,mem_ball]
  rw [← integral_indicator measurableSet_ball,he,integral_fun_norm_addHaar volume f,
    finrank_euclideanSpace_fin,Windows.ball_unit hd,nsmul_eq_mul,smul_eq_mul]
  have hx : (fun y => y^(d-1)*f y) =
      (Iio (2*R)).indicator (fun y => y^(d-1)*clipped A u (y-R)) := by
    ext y
    by_cases hy : y ∈ Iio (2*R) <;> simp [f,hy]
  simp only [smul_eq_mul]
  rw [hx,setIntegral_indicator measurableSet_Iio,
    show Ioi (0:ℝ) ∩ Iio (2*R) = Ioo 0 (2*R) by rfl,
    setIntegral_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le (by positivity : 0 ≤ 2*R),
    ← mul_assoc]
  have ho : 0 ≤ omega d := by rw [← Windows.ball_unit hd]; exact measureReal_nonneg
  unfold multiplier
  rw [show (d:ℝ)*omega d*2^(d-1)*(∫ y, clipped A u y)*R^(d-1) =
    d*omega d*((2*R)^(d-1)*(∫ y, clipped A u y)) by rw [mul_pow]; ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hi := ((clipped_int hA hu).comp_sub_right R).const_mul ((2*R)^(d-1))
  have hw := (clipped_cont A u).comp (continuous_id.sub (continuous_const (y:=R)))
  rw [intervalIntegral.integral_of_le (by positivity : 0 ≤ 2*R)]
  refine (integral_mono_ae (((continuous_id.pow (d-1)).mul hw).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self) hi.restrict ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy.1.le hy.2 _) (nonneg hA hu _)
  refine (setIntegral_le_integral hi (Eventually.of_forall fun x =>
    mul_nonneg (by positivity) (nonneg hA hu _))).trans_eq ?_
  rw [integral_const_mul,integral_sub_right_eq_self,mul_pow]

end Weyl.Fringe
