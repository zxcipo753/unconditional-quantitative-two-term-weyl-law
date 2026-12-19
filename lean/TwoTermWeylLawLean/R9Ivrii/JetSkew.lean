module
public import TwoTermWeylLawLean.R9Ivrii.JetAngle
import Mathlib.Tactic.LinearCombination

/-! ## Pencil derivatives of the side factor and the skew differential -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n : ℕ} {u v A : V n} {L a b : R n} {r : Weights n}

theorem JetAngle.factor (hr : JetAngle u v A a b r) (h : TriangleJet u v A L a b) :
    jet 1 (vary r (sideFactor a b)) =
    jet 1 ((1 - u ⬝ᵥ v) * (sideFactor a b - 2 * (1 - u ⬝ᵥ v))) := by
  rw [sideFactor,Derivation.leibniz,map_add (vary r),map_add (vary r),vary_two,add_zero,add_zero,
    smul_eq_mul,smul_eq_mul]
  have hp := congrArg (jet 1) h.product
  simp only [map_add,map_sub,map_mul,map_ofNat,map_one,jet_down hr.param_a,
    jet_down hr.param_b] at hp ⊢
  linear_combination (1 - jet 1 (u ⬝ᵥ v)) * hp

theorem JetAngle.skew (hr : JetAngle u v A a b r) (w : Weights n) :
    jet 1 (vary r (skewDiff a b w)) = jet 1 (2 * (1-u ⬝ᵥ v) * skewDiff a b w +
      skewDiff a b (commWeights r w)) := by
  rw [skewDiff,map_sub,Derivation.leibniz,Derivation.leibniz (vary r) a,
    vary_comm r w a,vary_comm r w b]
  simp only [smul_eq_mul,skewDiff,map_sub,map_mul,map_add,jet_vary hr.param_a w,
    jet_vary hr.param_b w,jet_down hr.param_a,jet_down hr.param_b]
  simp only [Derivation.leibniz,smul_eq_mul,map_mul,map_add,map_sub,map_ofNat,map_one]
  ring

theorem JetAngle.point (hr : JetAngle u v A a b r) (w : Weights n) :
    vary r (pairingDiff (u+v) A w) =
      (1-u ⬝ᵥ v) * pairingDiff (u+v) A w + pairingDiff (u+v) A (commWeights r w) := by
  rw [pairingDiff,vary_dot,variation_comm,hr.fixed,variation_zero,zero_add,
    hr.sum,dotProduct_smul,smul_eq_mul,dotProduct_comm (variation w A)]
  exact add_comm _ _

theorem JetAngle.normal (hr : JetAngle u v A a b r)
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (w : Weights n) :
    vary r (pairingDiff (u+v) (u-v) w) =
      ((1-u ⬝ᵥ v) - (1+u ⬝ᵥ v)) * pairingDiff (u+v) (u-v) w +
        pairingDiff (u+v) (u-v) (commWeights r w) := by
  have hz : (u+v) ⬝ᵥ (u-v) = 0 := by
    rw [add_dotProduct,dotProduct_sub,dotProduct_sub,hu,hv,dotProduct_comm v u]
    ring
  rw [pairingDiff,vary_dot,variation_comm,hr.diff,variation_smul,hr.sum,
    dotProduct_add,dotProduct_add,dotProduct_smul,dotProduct_smul,dotProduct_smul,
    hz,smul_zero,dotProduct_comm (variation w (u-v))]
  simp only [smul_eq_mul,pairingDiff]
  ring

end Ivrii.Formal
