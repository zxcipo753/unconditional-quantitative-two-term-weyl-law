module
public import TwoTermWeylLawLean.R9Ivrii.SeriesChart
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! ## Line derivatives from the two variations fixing opposite endpoints -/

@[expose] public section
noncomputable section
namespace Ivrii.Formal
variable {M : Type} [Field M] {U V A B : Derivation ℤ M M} {a b l r : M}

theorem composed_deriv (h : ∀ z, U z = U a * A z + U b * B z)
    (h' : ∀ z, V z = V a * A z + V b * B z) (z : M) :
    U (V z) = U (V a) * A z + U (V b) * B z +
      V a * (U a * A (A z) + U b * B (A z)) +
      V b * (U a * A (B z) + U b * B (B z)) := by
  rw [h' z,map_add,Derivation.leibniz,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
    smul_eq_mul,smul_eq_mul,h (A z),h (B z)]
  ring

theorem coordinate_commutation (hc : ∀ z, U (V z) = V (U z))
    (hm : U a * V b - U b * V a ≠ 0)
    (h : ∀ z, U z = U a * A z + U b * B z)
    (h' : ∀ z, V z = V a * A z + V b * B z) (z : M) :
    A (B z) = B (A z) := by
  have h0 := hc z
  rw [composed_deriv h h',composed_deriv h' h,hc a,hc b] at h0
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show (U a * V b - U b * V a) *
    (A (B z) - B (A z)) = 0 by linear_combination h0)).resolve_left hm)

structure EndpointFrame (U V : Derivation ℤ M M) (a b l r : M) : Prop where
  commute : ∀ z, U (V z) = V (U z)
  neq : r - l ≠ 0
  left_ne : U a ≠ 0
  right_ne : V a ≠ 0
  left : U b = -l * U a
  right : V b = -r * V a

namespace EndpointFrame

def intercept (U V : Derivation ℤ M M) (a l r : M) : Derivation ℤ M M :=
  (r-l)⁻¹ • ((U a)⁻¹ • U - (V a)⁻¹ • V)

def slope (U V : Derivation ℤ M M) (a l r : M) : Derivation ℤ M M :=
  (U a)⁻¹ • U + l • intercept U V a l r

theorem intercept_apply (z : M) :
    intercept U V a l r z = (r-l)⁻¹ * ((U a)⁻¹ * U z - (V a)⁻¹ * V z) := rfl

theorem slope_apply (z : M) :
    slope U V a l r z = (U a)⁻¹ * U z + l * intercept U V a l r z := rfl

variable (h : EndpointFrame U V a b l r)

include h

theorem det_ne : U a * V b - U b * V a ≠ 0 := by
  rw [h.left,h.right,show U a * (-r * V a) - -l * U a * V a =
    -(r-l) * U a * V a by ring]
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h.neq) h.left_ne) h.right_ne

theorem formulas (z : M) :
    U z = U a * slope U V a l r z + U b * intercept U V a l r z ∧
    V z = V a * slope U V a l r z + V b * intercept U V a l r z := by
  have hl : slope U V a l r z - l * intercept U V a l r z = (U a)⁻¹ * U z :=
    add_sub_cancel_right _ _
  have hr : slope U V a l r z - r * intercept U V a l r z = (V a)⁻¹ * V z := by
    rw [slope_apply,show ∀ x y : M, x+l*y-r*y=x-(r-l)*y by intros; ring,
      intercept_apply,mul_inv_cancel_left₀ h.neq,sub_sub_cancel]
  constructor
  · rw [h.left,neg_mul,neg_mul,← sub_eq_add_neg,mul_comm l (U a),
      mul_assoc,← mul_sub,hl,mul_inv_cancel_left₀ h.left_ne]
  · rw [h.right,neg_mul,neg_mul,← sub_eq_add_neg,mul_comm r (V a),
      mul_assoc,← mul_sub,hr,mul_inv_cancel_left₀ h.right_ne]

def plane (h : EndpointFrame U V a b l r) : RayPlane M where
  A := slope U V a l r
  B := intercept U V a l r
  a := a
  b := b
  commute := coordinate_commutation h.commute h.det_ne (fun z => (h.formulas z).1)
    (fun z => (h.formulas z).2)
  Aa := by
    rw [slope_apply,intercept_apply,inv_mul_cancel₀ h.left_ne,inv_mul_cancel₀ h.right_ne,
      sub_self,mul_zero,mul_zero,add_zero]
  Bb := by
    rw [intercept_apply,h.left,h.right,mul_left_comm,mul_left_comm (V a)⁻¹,
      inv_mul_cancel₀ h.left_ne,inv_mul_cancel₀ h.right_ne,mul_one,mul_one,
      neg_sub_neg,inv_mul_cancel₀ h.neq]
  Ab := by
    rw [slope_apply,intercept_apply,h.left,h.right,mul_left_comm,mul_left_comm (V a)⁻¹,
      inv_mul_cancel₀ h.left_ne,inv_mul_cancel₀ h.right_ne,mul_one,mul_one,
      neg_sub_neg,inv_mul_cancel₀ h.neq,mul_one,neg_add_cancel]
  Ba := by
    rw [intercept_apply,inv_mul_cancel₀ h.left_ne,inv_mul_cancel₀ h.right_ne,sub_self,mul_zero]

end EndpointFrame
end Ivrii.Formal
