module
public import TwoTermWeylLawLean.R9Ivrii.TwoDirections
import Mathlib.Tactic.Ring

/-! ## Recovering the two incident pencils in the secant chart -/

public section
noncomputable section
namespace Ivrii.Formal.EndpointFrame

variable {M : Type} [Field M] {U V : Derivation ℤ M M} {a b l r : M}
    (h : EndpointFrame U V a b l r)

theorem left_pencil (z : M) : h.plane.D l z = (U a)⁻¹ * U z := by
  rw [RayPlane.D_apply]
  exact add_sub_cancel_right _ _

theorem right_pencil (z : M) : h.plane.D r z = (V a)⁻¹ * V z := by
  change slope U V a l r z - r * intercept U V a l r z = _
  rw [slope_apply,show ∀ x y : M, x+l*y-r*y=x-(r-l)*y by intros; ring,
    intercept_apply,mul_inv_cancel_left₀ h.neq,sub_sub_cancel]

theorem chain {z x y : M} (hu : U z = U a * x + U b * y)
    (hv : V z = V a * x + V b * y) :
    h.plane.A z = x ∧ h.plane.B z = y := by
  have hb : intercept U V a l r z = y := by
    rw [intercept_apply,hu,hv,h.left,h.right,neg_mul,neg_mul,neg_mul,neg_mul,
      mul_comm l (U a),mul_comm r (V a),mul_assoc,mul_assoc,
      ← sub_eq_add_neg,← sub_eq_add_neg,← mul_sub,← mul_sub,inv_mul_cancel_left₀ h.left_ne,
      inv_mul_cancel_left₀ h.right_ne,show x-l*y-(x-r*y)=(r-l)*y by ring,
      inv_mul_cancel_left₀ h.neq]
  refine ⟨?_,hb⟩
  change slope U V a l r z = _
  rw [slope_apply,hb,hu,h.left,neg_mul,neg_mul,mul_comm l (U a),mul_assoc,
    ← sub_eq_add_neg,← mul_sub,inv_mul_cancel_left₀ h.left_ne,sub_add_cancel]

theorem transport {z p q : M} (hu : U z = p * U l) (hv : V z = p * V l)
    (hl : U l = 0)
    (hp : q = (h.plane.B l) * p) :
    h.plane.A z = l * q ∧ h.plane.B z = q := by
  rw [hp]
  simp only [plane,slope_apply,intercept_apply,hu,hv,hl,mul_zero,zero_add]
  constructor <;> ring

end Ivrii.Formal.EndpointFrame
