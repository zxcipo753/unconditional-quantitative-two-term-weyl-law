module
public import TwoTermWeylLawLean.R6Interior

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ ψ : Func d}

theorem ball_second (hd : 0 < d) {R : ℝ} (hR : 0 ≤ R) :
    (∫ x in ball (0 : V d) R, ‖x‖^2) = (d:ℝ) * omega d * (R^(d+2) / ((d:ℝ)+2)) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let f := (Iio R).indicator (fun y : ℝ => y^2)
  have he : (ball (0 : V d) R).indicator (fun x => ‖x‖^2) = fun x => f ‖x‖ := by
    ext x; simp [f,indicator,mem_ball]
  rw [← integral_indicator measurableSet_ball,he,integral_fun_norm_addHaar volume f,
    finrank_euclideanSpace_fin,Windows.ball_unit hd,nsmul_eq_mul,smul_eq_mul]
  have hx : (fun y => y^(d-1)*f y) = (Iio R).indicator (fun y => y^(d+1)) := by
    funext y
    by_cases hy : y ∈ Iio R
    · rw [show f y = y^2 from indicator_of_mem hy _,indicator_of_mem hy,← pow_add,
        show d-1+2=d+1 by omega]
    simp [f,hy]
  simp only [smul_eq_mul]
  rw [hx,setIntegral_indicator measurableSet_Iio,show Ioi (0:ℝ) ∩ Iio R = Ioo 0 R by rfl,
    setIntegral_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le hR,integral_pow]
  simp only [zero_pow (by omega : d+1+1 ≠ 0),sub_zero,Nat.cast_add,Nat.cast_one]
  ring

theorem kinetic_flat (hd : 0 < d) (m : ℝ) {t : ℝ} (ht : 1 ≤ t) :
    Integrable (fun ξ : V d => rho ξ^2 * flat d m t ξ) ∧
    (∫ ξ : V d, rho ξ^2 * flat d m t ξ) =
      (d:ℝ) / (d+2) * a d * m * t^(d+2) := by
  have he : (fun ξ : V d => rho ξ^2 * flat d m t ξ) =
      (ball (0 : V d) (radius t)).indicator (fun ξ => (2*Real.pi)^2 * ‖ξ‖^2 * m) := by
    funext ξ
    simp [flat,rho,indicator,mul_pow]
  rw [he]
  constructor
  · rw [integrable_indicator_iff measurableSet_ball]
    exact ((show Continuous (fun ξ : V d => (2*Real.pi)^2 * ‖ξ‖^2 * m) by
      fun_prop).continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  rw [integral_indicator measurableSet_ball,integral_mul_const,integral_const_mul,
    ball_second hd (show 0 ≤ radius t from div_nonneg (by linarith) (by positivity))]
  unfold radius a
  rw [div_pow,pow_add (2*Real.pi)]
  field_simp

theorem riesz_flat (hd : 0 < d) (m : ℝ) {t : ℝ} (ht : 1 ≤ t) :
    Integrable (fun ξ : V d => (t^2-rho ξ^2)*flat d m t ξ) ∧
    (∫ ξ : V d, (t^2-rho ξ^2)*flat d m t ξ) =
      2 / ((d:ℝ)+2) * a d * m * t^(d+2) := by
  obtain ⟨hi,he⟩ := flat_integral (d:=d) hd m ht
  obtain ⟨hj,hf⟩ := kinetic_flat hd m ht
  simp only [sub_mul]
  refine ⟨(hi.const_mul _).sub hj,?_⟩
  rw [integral_sub (hi.const_mul _) hj,integral_const_mul,he,hf,pow_add]
  field_simp
  ring

end Weyl.Packets
