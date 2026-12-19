module
public import TwoTermWeylLawLean.R5ClampCoeff

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}

def kernel (d : ℕ) (r y : ℝ) := 1 / (1 + |y-r|)^(d-1+2)

def envelope (x : ℝ) := 1 / (1 + |x|)^2

theorem envelope_int : Integrable envelope := by
  have h : Integrable (fun x : ℝ => (1 + ‖x‖)^(-((2:ℕ):ℝ))) :=
    integrable_one_add_norm (by norm_num)
  refine h.congr (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Real.rpow_neg (by positivity),Real.rpow_natCast,Real.norm_eq_abs,envelope,one_div]

theorem dominate {r y t : ℝ} (hr : r ≤ t) (hy : 0 ≤ y) (ht : 1 ≤ t) :
    y^(d-1) * kernel d r y ≤ t^(d-1) * envelope (y-r) := by
  have he : y ≤ t * (1+|y-r|) := by
    nlinarith [le_abs_self (y-r),abs_nonneg (y-r)]
  unfold kernel envelope
  rw [pow_add,mul_one_div,mul_one_div,div_mul_eq_div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by positivity),← mul_pow]
  exact pow_le_pow_left₀ hy he _

def shellConstant (d : ℕ) := (d:ℝ) * volume.real (ball (0 : V d) 1) * ∫ x, envelope x

theorem radial (hd : 0 < d) {r t : ℝ} (hr : r ≤ t) (ht : 1 ≤ t) :
    Integrable (fun ξ : V d => kernel d r ‖ξ‖) ∧
    (∫ ξ : V d, kernel d r ‖ξ‖) ≤ shellConstant d * t^(d-1) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hi := (envelope_int.comp_sub_right r).const_mul (t^(d-1))
  let f := fun y : ℝ => y^(d-1) * kernel d r y
  have hm : ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)), ‖f y‖ ≤ t^(d-1) * envelope (y-r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy' : 0 ≤ y := le_of_lt hy
    rw [Real.norm_of_nonneg (by unfold f kernel; positivity : 0 ≤ f y)]
    exact dominate hr hy' ht
  have hf : IntegrableOn f (Ioi 0) :=
    hi.integrableOn.mono' (by unfold f kernel; fun_prop) hm
  constructor
  · rw [integrable_fun_norm_addHaar volume (f:=kernel d r),finrank_euclideanSpace_fin]
    exact hf
  rw [integral_fun_norm_addHaar volume (kernel d r),finrank_euclideanSpace_fin,
    nsmul_eq_mul,smul_eq_mul]
  have hb : (∫ y in Ioi (0:ℝ), f y) ≤ t^(d-1) * ∫ x, envelope x := by
    refine (integral_mono_ae hf hi.integrableOn (hm.mono fun _ h =>
      (le_abs_self _).trans h)).trans ?_
    refine (setIntegral_le_integral hi (Eventually.of_forall fun x => ?_)).trans_eq ?_
    · unfold envelope; positivity
    rw [integral_const_mul,integral_sub_right_eq_self]
  simp only [smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb measureReal_nonneg)
    (Nat.cast_nonneg _)).trans_eq ?_
  unfold shellConstant
  ring

end Weyl.Packets
