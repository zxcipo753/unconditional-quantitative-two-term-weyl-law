module
public import TwoTermWeylLawLean.R9Ivrii.AngleFlow
import Mathlib.Tactic.Ring

/-! ## Differentiating the triangle identity along the pencil

These rules include a commutator term for an arbitrary second variation
w. No extension of a variation to a commuting vector field is assumed. -/

public section
noncomputable section
namespace Ivrii.Formal

variable {n : ℕ} {u v A : V n} {a b : R n} {r : Weights n}

theorem AngleFlow.skew (hr : AngleFlow u v A a b r) (w : Weights n) :
    vary r (skewDiff a b w) = 2 * (1-u ⬝ᵥ v) * skewDiff a b w +
      skewDiff a b (commWeights r w) := by
  rw [skewDiff,map_sub,Derivation.leibniz,Derivation.leibniz (vary r) a,
    vary_comm r w a,vary_comm r w b,hr.param_a,hr.param_b,
    Derivation.leibniz (vary w),Derivation.leibniz (vary w)]
  simp only [smul_eq_mul,skewDiff]
  ring

theorem AngleFlow.point (hr : AngleFlow u v A a b r) (w : Weights n) :
    vary r (pairingDiff (u+v) A w) =
      (1-u ⬝ᵥ v) * pairingDiff (u+v) A w + pairingDiff (u+v) A (commWeights r w) := by
  rw [pairingDiff,vary_dot,variation_comm,hr.fixed,variation_zero,zero_add,
    hr.sum,dotProduct_smul,smul_eq_mul,dotProduct_comm (variation w A)]
  exact add_comm _ _

theorem AngleFlow.normal (hr : AngleFlow u v A a b r)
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
