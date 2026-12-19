module
public import TwoTermWeylLawLean.R9Ivrii.SeriesSwitch
public import TwoTermWeylLawLean.R9Ivrii.GenericFold
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! ## The line joining the two nearby points

Division by the difference of heights gives a regular slope, even under
interchange. Its value at the diagonal is the tangent slope. -/

@[expose] public section
noncomputable section
open PowerSeries
namespace Ivrii.Formal.Transport

variable {K L : Type} [Field K] [CharZero K] [Field L]

theorem twice_X : (2 : PowerSeries K) * X ≠ 0 :=
  mul_ne_zero (fun h => two_ne_zero (show (2 : K) = 0 by
    simpa only [map_ofNat,map_zero] using congrArg constantCoeff h)) X_ne_zero

theorem secant_slope (x : PowerSeries K) :
    ∃ a : PowerSeries K, 2 * X * a = x - rev x ∧ rev a = a ∧
      constantCoeff a = constantCoeff (d⁄dX x) := by
  obtain ⟨z,hz⟩ := X_dvd_iff.mpr (show constantCoeff (x - rev x) = 0 by
    rw [map_sub,rev_zero,sub_self])
  let a := C ((2 : K)⁻¹) * z
  have h : 2 * X * a = x - rev x := by
    unfold a
    rw [hz,mul_mul_mul_comm]
    rw [show (2 : PowerSeries K) = C (2 : K) by rw [map_ofNat],← map_mul,
      mul_inv_cancel₀ two_ne_zero,map_one,one_mul]
  refine ⟨a,h,?_,?_⟩
  · have he := congrArg rev h
    rw [map_mul,map_mul,map_ofNat,rev_X,map_sub,rev_invol,mul_neg,neg_mul,← neg_sub] at he
    exact mul_left_cancel₀ twice_X ((neg_injective he).trans h.symm)
  · have he := congrArg (fun v => constantCoeff (d⁄dX v)) h
    rw [mul_assoc,Derivation.leibniz,smul_eq_mul,smul_eq_mul,show d⁄dX (2 : PowerSeries K) = 0 by rw [← one_add_one_eq_two,map_add,derivative_one,add_zero],
      mul_zero,add_zero,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      derivative_X,mul_one,map_mul,map_add,map_mul,constantCoeff_X,zero_mul,zero_add,
      map_ofNat,map_sub,rev_derivative,map_sub,map_neg,rev_zero,sub_neg_eq_add,
      ← two_mul] at he
    exact mul_left_cancel₀ two_ne_zero he

structure Secant (f : L →+* K) (R : RayPlane L) (y : L) (a b : PowerSeries K) : Prop where
  evenA : rev a = a
  evenB : rev b = b
  left : rev (flow f (R.G y) (R.x y)) = b + rev (flow f (R.G y) y) * a
  right : flow f (R.G y) (R.x y) = b + flow f (R.G y) y * a
  slope : constantCoeff a = f (R.slope y)
  offset : constantCoeff b = f (R.offset y)

theorem secant_exists (f : L →+* K) {R : RayPlane L} {y : L} (hb : R.B y ≠ 0) :
    ∃ a b : PowerSeries K, Secant f R y a b := by
  let F := flow f (R.G y)
  obtain ⟨a,ha,he,h0⟩ := secant_slope (F (R.x y))
  let b := F (R.x y) - F y * a
  have hv : F y - rev (F y) = 2 * X := by
    rw [flow_linear f _ (RayPlane.G_height hb),map_add,rev_C,rev_X]
    ring
  have hn : rev b = b := by
    rw [← hv,sub_mul] at ha
    unfold b
    rw [map_sub,map_mul,he]
    linear_combination ha
  have hR : F (R.x y) = b + F y * a := (sub_add_cancel _ _).symm
  have hs : constantCoeff a = f (R.slope y) :=
    h0.trans (by rw [flow_vertical,flow_initial]; rfl)
  refine ⟨a,b,he,hn,?_,hR,hs,?_⟩
  · rw [hR,map_add,map_mul,hn,he]
  · unfold b
    rw [map_sub,map_mul,hs,flow_initial,flow_initial,
      RayPlane.offset,map_sub,map_mul]

end Ivrii.Formal.Transport
