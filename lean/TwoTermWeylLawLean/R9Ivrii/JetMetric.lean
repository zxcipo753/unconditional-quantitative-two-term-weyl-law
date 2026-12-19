module
public import TwoTermWeylLawLean.R9Ivrii.JetPath
import Mathlib.Tactic.LinearCombination

/-! ## Triangle metric and side variation from a closing jet -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n k : ℕ} {u v r A B : V n} {x y z : R n}

theorem jet_triangle_metric (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (hr : r ⬝ᵥ r = 1)
    (he : ∀ i, jet k ((y • r) i) = jet k ((-(x • v + z • u)) i)) :
    jet k (2*x*z*(1 - u ⬝ᵥ v)) = jet k ((x+y+z)*(2*x+2*z-(x+y+z))) := by
  have hd := jet_dot he (y • r)
  rw [dotProduct_comm (-(x • v + z • u)),jet_dot he (-(x • v + z • u))] at hd
  simp only [neg_dotProduct,dotProduct_neg,add_dotProduct,dotProduct_add,
    smul_dotProduct,dotProduct_smul,smul_eq_mul,hu,hv,hr,dotProduct_comm v u,
    map_mul,map_add,map_neg,map_sub,map_one,map_ofNat] at hd ⊢
  linear_combination hd

theorem jet_triangle_variation (hv : v ⬝ᵥ v = 1)
    (he : ∀ i, jet k ((y • r) i) = jet k ((-(x • v + z • u)) i))
    (hB : B = A + x • v) (w : Weights n)
    (ha : u ⬝ᵥ variation w A = v ⬝ᵥ variation w A)
    (hb : v ⬝ᵥ variation w B = r ⬝ᵥ variation w B) :
    jet k ((x+y+z - z*(1-u ⬝ᵥ v)) * vary w x + x*z*(u ⬝ᵥ variation w v) +
      (x+y+z)*(v ⬝ᵥ variation w A)) = 0 := by
  have hd := jet_dot he (variation w B)
  simp only [neg_dotProduct,add_dotProduct,smul_dotProduct,smul_eq_mul,← hb] at hd
  rw [hB,variation_add,variation_smul] at hd
  simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,hv,variation_unit hv,ha,
    map_mul,map_one,map_sub,map_add,map_zero,map_neg] at hd ⊢
  linear_combination hd

theorem central_transverse_angle {q i : ℕ} {P : Path n} (h : Valid q P) (hi : i < q) :
    constantCoeff (1 - P.u i ⬝ᵥ P.u (i+1)) ≠ 0 := by
  intro hz
  have hh := congrArg (fun a => P.u i ⬝ᵥ a) (h.reflection i hi)
  simp only [dotProduct_smul,dotProduct_sub,smul_eq_mul,h.unit i hi.le] at hh
  have hd := congrArg constantCoeff hh
  rw [map_mul,hz,mul_zero,map_mul,map_mul,map_ofNat] at hd
  exact mul_ne_zero (mul_ne_zero two_ne_zero (h.transverse i hi)) (h.transverse i hi) hd.symm

end Ivrii.Formal
