module
public import TwoTermWeylLawLean.R9Ivrii.JetSkew
import Mathlib.Tactic.LinearCombination

/-! ## Two differentiations in the angular pencil -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n : ℕ} {u v A : V n} {L a b : R n} {r : Weights n}

theorem TriangleJet.normal_equation (h : TriangleJet u v A L a b)
    (hr : JetAngle u v A a b r) (w : Weights n) :
    jet 1 (L * pairingDiff (u+v) (u-v) w) =
      jet 1 ((1-u ⬝ᵥ v)^2 * pairingDiff (u+v) A w) := by
  have hd := jet_vary (h.skew w) r
  have hw := jet_down (h.skew w)
  have hc := jet_down (h.skew (commWeights r w))
  simp only [Derivation.leibniz,smul_eq_mul,h.stationary,map_add,vary_two,
    hr.point,hr.normal h.left h.right,mul_zero,add_zero] at hd
  apply jet_cancel (s := (2 : R n)*2) (by rw [map_mul,map_ofNat]; norm_num)
  simp only [map_mul,map_add,map_sub,map_ofNat,map_one,map_pow,hr.factor h,hr.skew] at hd hw hc ⊢
  linear_combination 2*(1-jet 1 (u ⬝ᵥ v)) * hw + hc - hd

theorem TriangleJet.pairing_zero (h : TriangleJet u v A L a b)
    (hr : JetAngle u v A a b r) (hm : constantCoeff (1-u ⬝ᵥ v) ≠ 0)
    (w : Weights n) : constantCoeff (pairingDiff (u+v) A w) = 0 := by
  have hs : constantCoeff (1+u ⬝ᵥ v) ≠ 0 := by
    have hp := congrArg constantCoeff h.product
    rw [map_mul,map_mul] at hp
    exact right_ne_zero_of_mul (hp.symm.trans_ne (mul_ne_zero h.unit_a h.unit_b))
  have he := h.normal_equation hr
  have hd := jet_center (jet_vary (he w) r)
  have hw := jet_center (he w)
  have hc := jet_center (he (commWeights r w))
  simp only [pow_two,Derivation.leibniz,smul_eq_mul,h.stationary,hr.point,
    hr.normal h.left h.right,map_sub,Derivation.map_one_eq_zero,hr.angle,mul_zero,
    add_zero,zero_sub] at hd
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (3 : ℝ) ≠ 0) hs)
    (pow_ne_zero 2 hm))
  simp only [map_mul,map_add,map_one,map_ofNat,map_sub,map_pow,map_neg] at hd hw hc ⊢
  linear_combination hd - hc -
    ((1-constantCoeff (u ⬝ᵥ v))-(1+constantCoeff (u ⬝ᵥ v))) * hw

end Ivrii.Formal
