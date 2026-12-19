module
public import TwoTermWeylLawLean.R9Ivrii.TriangleLaw
import Mathlib.Tactic.LinearCombination

/-! ## Reciprocal side parameters

Let L be the perimeter and set a = L/x − 2 and b = L/z − 2.
Only the two lengths x and z must be units. No angle factor is
inverted at the central point. -/

@[expose] public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n : ℕ} {a b x z L : R n} {u v A : V n}

def sideFactor (a b : R n) := (a+2)*(b+2)

def skewDiff (a b : R n) (w : Weights n) := b * vary w a - a * vary w b

def pairingDiff (H D : V n) (w : Weights n) := H ⬝ᵥ variation w D

structure TriangleData (u v A : V n) (L a b : R n) : Prop where
  left : u ⬝ᵥ u = 1
  right : v ⬝ᵥ v = 1
  perimeter_ne : L ≠ 0
  stationary : ∀ w, vary w L = 0
  product : a*b = 2*(1 + u ⬝ᵥ v)
  derivative : ∀ w, L * (b * vary w a) = 2*L*(u ⬝ᵥ variation w v) +
    sideFactor a b * pairingDiff (u+v) A w

theorem triangle_product {t : R n} (hx : x ≠ 0) (hz : z ≠ 0) (ha : x * (a+2) = L)
    (hb : z * (b+2) = L) (hm : 2*x*z*(1-t) = L*(2*x+2*z-L)) : a*b = 2*(1+t) := by
  apply mul_left_cancel₀ (mul_ne_zero hx hz)
  have ha' : x*a = L-2*x := by linear_combination ha
  have hb' : z*b = L-2*z := by linear_combination hb
  rw [mul_mul_mul_comm,ha',hb']
  linear_combination hm

theorem triangle_parameter_diff (hx : x ≠ 0) (hz : z ≠ 0)
    (ha : x * (a+2) = L) (hb : z * (b+2) = L)
    (hm : 2*x*z*(1-u ⬝ᵥ v) = L*(2*x+2*z-L)) (w : Weights n)
    (hl : vary w L = 0) (ht : u ⬝ᵥ variation w A = v ⬝ᵥ variation w A)
    (hd : (L - z*(1-u ⬝ᵥ v)) * vary w x + x*z*(u ⬝ᵥ variation w v) +
      L*(v ⬝ᵥ variation w A) = 0) :
    L * (b * vary w a) = 2*L*(u ⬝ᵥ variation w v) +
      sideFactor a b * pairingDiff (u+v) A w := by
  have hda := congrArg (vary w) ha
  rw [Derivation.leibniz,map_add,vary_two,add_zero,smul_eq_mul,smul_eq_mul,hl] at hda
  have hfac : x*z * sideFactor a b = L*L := by
    rw [sideFactor,mul_mul_mul_comm,ha,hb]
  have he : (z*b)*(a+2) = 2*(L-z*(1-u ⬝ᵥ v)) := by
    apply mul_left_cancel₀ hx
    rw [← mul_assoc,mul_comm x (z*b),mul_assoc,ha]
    linear_combination L * hb + hm
  have he' : x*z*(b * vary w a) = -(2*(L-z*(1-u ⬝ᵥ v))) * vary w x := by
    rw [show x*z*(b * vary w a) = z*b * (x * vary w a) by ring,
      eq_neg_of_add_eq_zero_left hda,← he]
    ring
  apply mul_left_cancel₀ (mul_ne_zero hx hz)
  rw [pairingDiff,add_dotProduct,ht,mul_add,← mul_assoc (x*z) (sideFactor a b),hfac,
    mul_left_comm (x*z) L,he']
  linear_combination -2 * L * hd

theorem triangle_data {P : Path n} (h : Valid 3 P) (hu : P.u 3 = P.u 0)
    (hp : P.p 3 = P.p 0) (hl : perimeter P ≠ 0)
    (hx : constantCoeff (P.travel 1) ≠ 0) (hz : constantCoeff (P.travel 0) ≠ 0) :
    ∃ a b, TriangleData (P.u 0) (P.u 1) (P.p 1) (perimeter P) a b := by
  let x := P.travel 1
  let z := P.travel 0
  let L := perimeter P
  let a := x⁻¹ * L - 2
  let b := z⁻¹ * L - 2
  have ha : x * (a+2) = L := by
    rw [show a = _ - _ from rfl,sub_add_cancel,← mul_assoc,MvPowerSeries.mul_inv_cancel _ hx,one_mul]
  have hb : z * (b+2) = L := by
    rw [show b = _ - _ from rfl,sub_add_cancel,← mul_assoc,MvPowerSeries.mul_inv_cancel _ hz,one_mul]
  have hx' : x ≠ 0 := fun he => hx ((congrArg constantCoeff he).trans (map_zero _))
  have hz' : z ≠ 0 := fun he => hz ((congrArg constantCoeff he).trans (map_zero _))
  have hc := triangle_closure h hp
  have h0 := h.unit 0 (by decide)
  have h1 := h.unit 1 (by decide)
  have hm := triangle_metric h0 h1 (h.unit 2 (by decide)) hc
  have hs := triangle_perimeter h hu hp
  refine ⟨a,b,h0,h1,hl,hs,triangle_product hx' hz' ha hb hm,fun w => ?_⟩
  have ht := tangential_components h (i := 0) (by decide) w
  exact triangle_parameter_diff hx' hz' ha hb hm w (hs w) ht
    (triangle_variation h1 hc (h.line 1 (by decide)) w ht
      (tangential_components h (i := 1) (by decide) w))

end Ivrii.Formal
