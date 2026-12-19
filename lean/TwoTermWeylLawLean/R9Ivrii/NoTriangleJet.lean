module
public import TwoTermWeylLawLean.R9Ivrii.JetNormal
import Mathlib.Tactic.LinearCombination

/-! ## Exclusion of a closing two-jet for a positive triangle -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n : ℕ} {P : Path n}

theorem no_positive_triangle_jet (h : Valid 3 P) (hc : JetCloses P 3 2)
    (ht : ∀ i < 3, 0 < constantCoeff (P.travel i)) : False := by
  obtain ⟨L,a,b,hj⟩ := triangle_jet h hc ht
  obtain ⟨r,hA,hr,hr'⟩ := angular_lift h (by decide)
  have hf := hj.angular hA hr hr'
  have hn : (P.graph 0).normal (P.p 1) ⬝ᵥ (P.u 0 + P.u 1) = 0 := by
    rw [dotProduct_comm,add_dotProduct]
    exact reflection_pair (normal_sq_ne h (i := 0) (by decide)) (h.reflection 0 (by decide))
  obtain ⟨w,hw,_⟩ := first_lift h (by decide) hn (Y := 0) (dotProduct_zero _)
  have he := hj.pairing_zero hf (central_transverse_angle h (i := 0) (by decide)) w
  have hh : (P.u 0 + P.u 1) ⬝ᵥ (P.u 0 + P.u 1) = a*b := by
    rw [hj.product,add_dotProduct,dotProduct_add,dotProduct_add,hj.left,hj.right,
      dotProduct_comm (P.u 1) (P.u 0)]
    ring
  rw [pairingDiff,hw,hh,map_mul] at he
  exact mul_ne_zero hj.unit_a hj.unit_b he

end Ivrii.Formal
