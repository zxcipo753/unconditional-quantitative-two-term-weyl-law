module
public import TwoTermWeylLawLean.R9Ivrii.JetSide
import Mathlib.Tactic.LinearCombination

/-! ## First variation of a side parameter at the original truncation order -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n k : ℕ} {x z L a b : R n} {u v A : V n}

theorem jet_parameter_diff (hx : constantCoeff x ≠ 0) (hz : constantCoeff z ≠ 0)
    (ha : x * (a+2) = L) (hb : jet k (z * (b+2)) = jet k L)
    (hm : jet k (2*x*z*(1-u ⬝ᵥ v)) = jet k (L*(2*x+2*z-L))) (w : Weights n)
    (hl : vary w L = 0) (ht : u ⬝ᵥ variation w A = v ⬝ᵥ variation w A)
    (hd : jet k ((L - z*(1-u ⬝ᵥ v)) * vary w x + x*z*(u ⬝ᵥ variation w v) +
      L*(v ⬝ᵥ variation w A)) = 0) :
    jet k (L * (b * vary w a)) = jet k (2*L*(u ⬝ᵥ variation w v) +
      sideFactor a b * pairingDiff (u+v) A w) := by
  have hda := congrArg (vary w) ha
  rw [Derivation.leibniz,map_add,vary_two,add_zero,smul_eq_mul,smul_eq_mul,hl] at hda
  have hfac : jet k (x*z * sideFactor a b) = jet k (L*L) := by
    rw [sideFactor,mul_mul_mul_comm,ha,map_mul,hb,map_mul]
  have he : jet k (z*b*(a+2)) = jet k (2*(L-z*(1-u ⬝ᵥ v))) := by
    apply jet_cancel hx
    rw [← map_mul,← mul_assoc,mul_comm x (z*b),mul_assoc,ha]
    simp only [map_mul,map_add,map_sub,map_one,map_ofNat] at hb hm ⊢
    linear_combination jet k L * hb + hm
  have he' : jet k (x*z*(b * vary w a)) = jet k (-(2*(L-z*(1-u ⬝ᵥ v))) * vary w x) := by
    rw [show x*z*(b * vary w a) = z*b * (x * vary w a) by ring,
      eq_neg_of_add_eq_zero_left hda,
      show z*b * -((a+2)*vary w x) = -(z*b*(a+2)) * vary w x by ring,
      map_mul,map_neg,he,← map_neg,← map_mul]
  apply jet_cancel (s := x*z) (by rw [map_mul]; exact mul_ne_zero hx hz)
  rw [← map_mul,← map_mul,pairingDiff,add_dotProduct,ht,mul_add,
    ← mul_assoc (x*z) (sideFactor a b),mul_left_comm (x*z) L,
    map_mul,he',map_add,map_mul (jet k) (x*z*_),hfac]
  simp only [map_add,map_sub,map_mul,map_neg,map_one,map_ofNat] at hd ⊢
  linear_combination -2 * jet k L * hd

end Ivrii.Formal
