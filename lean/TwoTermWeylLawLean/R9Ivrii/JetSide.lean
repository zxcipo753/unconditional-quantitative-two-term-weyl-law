module
public import TwoTermWeylLawLean.R9Ivrii.TriangleUnits
import Mathlib.Tactic.LinearCombination

/-! ## Choosing representatives without losing an order of contact -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n k : ℕ} {x z L t a b : R n}

theorem side_unit (hx : constantCoeff x ≠ 0) (hl : constantCoeff (L-2*x) ≠ 0) :
    ∃ a, x * (a+2) = L ∧ constantCoeff a ≠ 0 := by
  let a := x⁻¹*L-2
  have ha : x * (a+2) = L := by
    rw [show a = _-_ from rfl,sub_add_cancel,← mul_assoc,MvPowerSeries.mul_inv_cancel _ hx,one_mul]
  have he : x*a = L-2*x := by linear_combination ha
  have hh := congrArg constantCoeff he
  rw [map_mul] at hh
  exact ⟨a,ha,right_ne_zero_of_mul (hh.trans_ne hl)⟩

theorem jet_side_product (hx : constantCoeff x ≠ 0) (hz : constantCoeff z ≠ 0)
    (ha : x * (a+2) = L) (hb : z * (b+2) = L)
    (hm : jet k (2*x*z*(1-t)) = jet k (L*(2*x+2*z-L))) :
    jet k (a*b) = jet k (2*(1+t)) := by
  have ha' : x*a = L-2*x := by linear_combination ha
  have hb' : z*b = L-2*z := by linear_combination hb
  apply jet_cancel (s := x*z) (by rw [map_mul]; exact mul_ne_zero hx hz)
  rw [← map_mul,mul_mul_mul_comm,ha',hb']
  simp only [map_mul,map_sub,map_ofNat,map_add,map_one] at hm ⊢
  linear_combination hm

/-- Fix the first parameter by the actual side, and the second by the
exact angle relation. The latter must agree with the reciprocal third
side only to the given order. No derivative of this approximation is used. -/
theorem jet_sides (hx : constantCoeff x ≠ 0) (hz : constantCoeff z ≠ 0)
    (h₁ : constantCoeff (L-2*x) ≠ 0) (h₂ : constantCoeff (L-2*z) ≠ 0)
    (hm : jet k (2*x*z*(1-t)) = jet k (L*(2*x+2*z-L))) :
    ∃ a b : R n, x*(a+2) = L ∧ jet k (z*(b+2)) = jet k L ∧ a*b = 2*(1+t) ∧
      constantCoeff a ≠ 0 ∧ constantCoeff b ≠ 0 := by
  obtain ⟨a,ha,ha'⟩ := side_unit hx h₁
  obtain ⟨b₀,hb₀,hb₀'⟩ := side_unit hz h₂
  let b := a⁻¹ * (2*(1+t))
  have hb : a*b = 2*(1+t) := by
    rw [show b = _*_ from rfl,← mul_assoc,MvPowerSeries.mul_inv_cancel _ ha',one_mul]
  have he := jet_side_product hx hz ha hb₀ hm
  rw [← hb,map_mul,map_mul] at he
  have hd := jet_cancel ha' he
  refine ⟨a,b,ha,?_,hb,ha',(jet_center hd).symm.trans_ne hb₀'⟩
  rw [map_mul,map_add,← hd,← map_add,← map_mul,hb₀]

end Ivrii.Formal
