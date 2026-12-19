module
public import TwoTermWeylLawLean.R9Ivrii.ContactPencil
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-! ## The closure and first variation of a formal triangle

At the first vertex A, write u for the incoming and v for the outgoing
direction. The sides are x along v, y opposite A, and z along u.
The differentiated equation uses only tangency at A and at the end
of the edge of length x. -/

@[expose] public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n : ℕ} {P : Path n} {u v r A B : V n} {x y z : R n}

def perimeter (P : Path n) := P.travel 1 + P.travel 2 + P.travel 0

theorem triangle_perimeter (h : Valid 3 P) (hu : P.u 3 = P.u 0) (hp : P.p 3 = P.p 0)
    (w : Weights n) : vary w (perimeter P) = 0 := by
  have hi : IdentityOnLines 3 P (identityMotion n) :=
    ⟨by simpa only [identity_rotate] using hu,0,by simp [hp]⟩
  have he := vary_action h hi w
  rw [cyclic_action h hu hp,show (∑ i ∈ Finset.range 3, P.travel i) = perimeter P by
    rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_one,perimeter]; ring] at he
  exact he

theorem triangle_closure (h : Valid 3 P) (hp : P.p 3 = P.p 0) :
    P.travel 2 • P.u 2 = -(P.travel 1 • P.u 1 + P.travel 0 • P.u 0) := by
  have h0 : P.p 1 = P.p 0 + P.travel 0 • P.u 0 := h.line 0 (by decide)
  have h1 : P.p 2 = P.p 1 + P.travel 1 • P.u 1 := h.line 1 (by decide)
  have h2 : P.p 3 = P.p 2 + P.travel 2 • P.u 2 := h.line 2 (by decide)
  rw [h1,h0,hp] at h2
  apply eq_neg_of_add_eq_zero_left
  apply add_left_cancel (a := P.p 0)
  rw [add_zero]
  calc
    _ = P.p 0 + P.travel 0 • P.u 0 + P.travel 1 • P.u 1 + P.travel 2 • P.u 2 := by ac_rfl
    _ = _ := h2.symm

theorem triangle_metric (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (hr : r ⬝ᵥ r = 1)
    (he : y • r = -(x • v + z • u)) :
    2*x*z*(1 - u ⬝ᵥ v) = (x+y+z)*(2*x+2*z-(x+y+z)) := by
  have hd := congrArg (fun t => t ⬝ᵥ t) he
  simp only [neg_dotProduct,dotProduct_neg,add_dotProduct,dotProduct_add,
    smul_dotProduct,dotProduct_smul,smul_eq_mul,hu,hv,hr,dotProduct_comm v u] at hd
  linear_combination hd

theorem triangle_variation (hv : v ⬝ᵥ v = 1)
    (he : y • r = -(x • v + z • u)) (hB : B = A + x • v) (w : Weights n)
    (ha : u ⬝ᵥ variation w A = v ⬝ᵥ variation w A)
    (hb : v ⬝ᵥ variation w B = r ⬝ᵥ variation w B) :
    (x+y+z - z*(1-u ⬝ᵥ v)) * vary w x + x*z*(u ⬝ᵥ variation w v) +
      (x+y+z)*(v ⬝ᵥ variation w A) = 0 := by
  have hd := congrArg (fun t => t ⬝ᵥ variation w B) he
  simp only [neg_dotProduct,add_dotProduct,smul_dotProduct,smul_eq_mul,← hb] at hd
  rw [hB,variation_add,variation_smul] at hd
  simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,hv,variation_unit hv,ha] at hd
  linear_combination hd

end Ivrii.Formal
