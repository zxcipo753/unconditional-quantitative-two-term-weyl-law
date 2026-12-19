module
public import TwoTermWeylLawLean.R9Ivrii.TriangleParameters
import Mathlib.Tactic.LinearCombination

/-! ## First-order identities along an angular pencil

The difference D of the directions is normal to the first contact.
Its sum H is tangent. The skew differential of the side parameters
records the derivative of D paired with H. -/

@[expose] public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n : ℕ} {u v A : V n} {L a b : R n} {r : Weights n}

theorem TriangleData.skew (h : TriangleData u v A L a b) (w : Weights n) :
    L * (skewDiff a b w + 2 * pairingDiff (u+v) (u-v) w) =
      2 * sideFactor a b * pairingDiff (u+v) A w := by
  have he := congrArg (vary w) h.product
  simp only [Derivation.leibniz,map_add,Derivation.map_one_eq_zero,vary_two,
    smul_eq_mul,mul_zero,add_zero,zero_add,vary_dot] at he
  have hy : pairingDiff (u+v) (u-v) w = v ⬝ᵥ variation w u - u ⬝ᵥ variation w v := by
    rw [pairingDiff,variation_sub,add_dotProduct,dotProduct_sub,dotProduct_sub,
      variation_unit h.left,variation_unit h.right]
    ring
  rw [skewDiff,hy]
  linear_combination 2 * h.derivative w - L * he

structure AngleFlow (u v A : V n) (a b : R n) (r : Weights n) : Prop where
  fixed : variation r A = 0
  angle : vary r (u ⬝ᵥ v) = 2 * (1 - u ⬝ᵥ v) * (1 + u ⬝ᵥ v)
  sum : variation r (u+v) = (1 - u ⬝ᵥ v) • (u+v)
  diff : variation r (u-v) = -(1 + u ⬝ᵥ v) • (u-v)
  param_a : vary r a = (1 - u ⬝ᵥ v) * a
  param_b : vary r b = (1 - u ⬝ᵥ v) * b
  factor : vary r (sideFactor a b) =
    (1 - u ⬝ᵥ v) * (sideFactor a b - 2 * (1 - u ⬝ᵥ v))

theorem TriangleData.angular (h : TriangleData u v A L a b)
    (hs : 1 + u ⬝ᵥ v ≠ 0) (ha : variation r A = 0)
    (hu : variation r u = v - (u ⬝ᵥ v) • u)
    (hv : variation r v = u - (u ⬝ᵥ v) • v) : AngleFlow u v A a b r := by
  let t := u ⬝ᵥ v
  have he : a*b ≠ 0 := h.product.trans_ne (mul_ne_zero series_two_ne hs)
  have ht : vary r (u ⬝ᵥ v) = 2 * (1 - t) * (1 + t) := by
    rw [vary_dot,hu,hv,dotProduct_sub,dotProduct_sub,dotProduct_smul,dotProduct_smul,
      smul_eq_mul,smul_eq_mul,h.left,h.right,dotProduct_comm v u]
    unfold t
    ring
  have h1 : vary r a = (1 - t) * a := by
    have hd := h.derivative r
    rw [pairingDiff,ha,dotProduct_zero,mul_zero,add_zero,hv,dotProduct_sub,
      dotProduct_smul,smul_eq_mul,h.left] at hd
    apply mul_left_cancel₀ (mul_ne_zero h.perimeter_ne (right_ne_zero_of_mul he))
    unfold t
    linear_combination hd - L * (1 - u ⬝ᵥ v) * h.product
  have h2 : vary r b = (1 - t) * b := by
    have hd := congrArg (vary r) h.product
    simp only [Derivation.leibniz,smul_eq_mul,vary_two,map_add,Derivation.map_one_eq_zero,
      mul_zero,add_zero,zero_add,ht,h1] at hd
    apply mul_left_cancel₀ (left_ne_zero_of_mul he)
    have hp : a*b = 2*(1+t) := h.product
    linear_combination hd - 2 * (1-t) * hp
  refine ⟨ha,ht,?_,?_,h1,h2,?_⟩
  · rw [variation_add,hu,hv]
    funext i
    simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
    ring
  · rw [variation_sub,hu,hv]
    funext i
    simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    ring
  · rw [sideFactor,Derivation.leibniz,map_add,map_add,vary_two,add_zero,add_zero,
      smul_eq_mul,smul_eq_mul,h1,h2]
    unfold t
    linear_combination (1 - u ⬝ᵥ v) * h.product

end Ivrii.Formal
