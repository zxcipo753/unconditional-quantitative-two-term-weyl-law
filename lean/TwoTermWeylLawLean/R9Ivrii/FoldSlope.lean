module
public import TwoTermWeylLawLean.R9Ivrii.SliceConstants
import Mathlib.Tactic.Ring

/-! ## Tangent slope of a free height

Both the derivative along the graph and the pencil through the contact
are constructed in the incident field. The former preserves the constants
of the latter. -/

@[expose] public section
noncomputable section
namespace Ivrii.Formal.RayPlane
variable {L : Type} [Field L] (R : RayPlane L)

def G (y : L) : Derivation ℤ L L := (R.B y)⁻¹ • R.B

def slope (y : L) := R.G y (R.x y)

def offset (y : L) := R.x y - y * R.slope y

theorem G_apply (y z : L) : R.G y z = (R.B y)⁻¹ * R.B z := rfl

variable {R} {y : L}

theorem G_height (hb : R.B y ≠ 0) : R.G y y = 1 := inv_mul_cancel₀ hb

theorem G_commute (hy : R.D y y = 0) (hb : R.B y ≠ 0) (v : L) :
    R.D y (R.G y v) = R.G y (R.D y v) := by
  have hh : R.A y = y * R.B y := sub_eq_zero.mp hy
  have hm : R.D y (R.B y) = (R.B y)^2 := by
    rw [D_apply,R.commute,hh,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    ring
  rw [G_apply,G_apply,Derivation.leibniz,Derivation.leibniz_inv,hm,smul_eq_mul,
    smul_eq_mul,smul_eq_mul,neg_mul,← mul_pow,inv_mul_cancel₀ hb,one_pow,
    D_apply,D_apply,R.commute,map_sub,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  have h : (R.B y)⁻¹ * (R.B y * R.B v) = R.B v := inv_mul_cancel_left₀ hb _
  rw [mul_sub,mul_sub,mul_add,mul_comm (R.B v) (R.B y),h]
  ring

theorem G_closed (hy : R.D y y = 0) (hb : R.B y ≠ 0) :
    ∀ v ∈ R.fixedField y, R.G y v ∈ R.fixedField y := by
  intro v hv _
  rw [G_commute hy hb,hv (),map_zero]

theorem common_G (hb : R.B y ≠ 0)
    {v : L} (hv : v ∈ R.fixedField y) :
    R.G y v = 0 ↔ v ∈ R.consts := by
  rw [G_apply,consts_iff]
  constructor
  · intro h
    have hz := (mul_eq_zero.mp h).resolve_left (inv_ne_zero hb)
    exact ⟨(sub_eq_zero.mp (hv () : R.A v - y * R.B v = 0)).trans
      (by change y * R.B v = 0; rw [hz,mul_zero]),hz⟩
  · intro h
    rw [h.2,mul_zero]

theorem slope_formula (hb : R.B y ≠ 0) :
    R.slope y = R.a + (R.B y)⁻¹ := by
  rw [slope,x,map_add,Derivation.leibniz,G_height hb,G_apply,G_apply,
    R.Ba,R.Bb,mul_zero,mul_one,smul_zero,zero_add,smul_eq_mul,mul_one,add_comm]

theorem offset_derivative (hb : R.B y ≠ 0) :
    R.G y (R.offset y) = -y * R.G y (R.slope y) := by
  rw [offset,map_sub,Derivation.leibniz,G_height hb,smul_eq_mul,smul_eq_mul,
    show R.G y (R.x y) = R.slope y from rfl]
  ring

theorem slope_fixed (hy : R.D y y = 0) (hb : R.B y ≠ 0) :
    R.slope y ∈ R.fixedField y := G_closed hy hb _ (R.x_fixed hy)

theorem offset_fixed (hy : R.D y y = 0) (hb : R.B y ≠ 0) :
    R.offset y ∈ R.fixedField y := (R.fixedField y).sub_mem (R.x_fixed hy)
      ((R.fixedField y).mul_mem (fun _ => hy) (slope_fixed hy hb))

end Ivrii.Formal.RayPlane
