module
public import TwoTermWeylLawLean.R9Ivrii.JetTriangle
import Mathlib.Tactic.LinearCombination

/-! ## The angular pencil and the skew equation through degree two -/

@[expose] public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n : ℕ} {u v A : V n} {L a b : R n} {r : Weights n}

theorem TriangleJet.skew (h : TriangleJet u v A L a b) (w : Weights n) :
    jet 2 (L * (skewDiff a b w + 2 * pairingDiff (u+v) (u-v) w)) =
      jet 2 (2 * sideFactor a b * pairingDiff (u+v) A w) := by
  have he := congrArg (vary w) h.product
  simp only [Derivation.leibniz,map_add,Derivation.map_one_eq_zero,vary_two,
    smul_eq_mul,mul_zero,add_zero,zero_add,vary_dot] at he
  have hy : pairingDiff (u+v) (u-v) w = v ⬝ᵥ variation w u - u ⬝ᵥ variation w v := by
    rw [pairingDiff,variation_sub,add_dotProduct,dotProduct_sub,dotProduct_sub,
      variation_unit h.left,variation_unit h.right]
    ring
  rw [skewDiff,hy]
  have hp := congrArg (jet 2) he
  have hd := h.derivative w
  simp only [map_add,map_sub,map_mul,map_ofNat] at hp hd ⊢
  linear_combination 2 * hd - jet 2 L * hp

structure JetAngle (u v A : V n) (a b : R n) (r : Weights n) : Prop where
  fixed : variation r A = 0
  angle : vary r (u ⬝ᵥ v) = 2 * (1 - u ⬝ᵥ v) * (1 + u ⬝ᵥ v)
  sum : variation r (u+v) = (1 - u ⬝ᵥ v) • (u+v)
  diff : variation r (u-v) = -(1 + u ⬝ᵥ v) • (u-v)
  param_a : jet 2 (vary r a) = jet 2 ((1 - u ⬝ᵥ v) * a)
  param_b : jet 2 (vary r b) = jet 2 ((1 - u ⬝ᵥ v) * b)

theorem TriangleJet.angular (h : TriangleJet u v A L a b) (ha : variation r A = 0)
    (hu : variation r u = v - (u ⬝ᵥ v) • u)
    (hv : variation r v = u - (u ⬝ᵥ v) • v) : JetAngle u v A a b r := by
  let t := u ⬝ᵥ v
  have ht : vary r (u ⬝ᵥ v) = 2 * (1 - t) * (1 + t) := by
    rw [vary_dot,hu,hv,dotProduct_sub,dotProduct_sub,dotProduct_smul,dotProduct_smul,
      smul_eq_mul,smul_eq_mul,h.left,h.right,dotProduct_comm v u]
    unfold t
    ring
  have hp : a*b = 2*(1+t) := h.product
  have h1 : jet 2 (vary r a) = jet 2 ((1 - t) * a) := by
    have hd := h.derivative r
    rw [pairingDiff,ha,dotProduct_zero,mul_zero,add_zero,hv,dotProduct_sub,
      dotProduct_smul,smul_eq_mul,h.left] at hd
    apply jet_cancel (s := L*b) (by rw [map_mul]; exact mul_ne_zero h.perimeter_ne h.unit_b)
    rw [← map_mul,← map_mul, mul_assoc L b,hd]
    apply congrArg (jet 2)
    change 2*L*(1-t*t) = _
    linear_combination - L * (1 - t) * hp
  have h2 : jet 2 (vary r b) = jet 2 ((1 - t) * b) := by
    have hd := congrArg (vary r) h.product
    simp only [Derivation.leibniz,smul_eq_mul,vary_two,map_add,Derivation.map_one_eq_zero,
      mul_zero,add_zero,zero_add,ht] at hd
    apply jet_cancel h.unit_a
    have he := congrArg (jet 2) hd
    have hp' := congrArg (jet 2) hp
    simp only [map_add,map_sub,map_mul,map_ofNat,map_one,h1] at he hp' ⊢
    linear_combination he - 2 * (1 - jet 2 t) * hp'
  refine ⟨ha,ht,?_,?_,h1,h2⟩
  · rw [variation_add,hu,hv]
    funext i
    simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
    ring
  · rw [variation_sub,hu,hv]
    funext i
    simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    ring

end Ivrii.Formal
