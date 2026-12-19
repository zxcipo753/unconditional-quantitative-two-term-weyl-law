module
public import TwoTermWeylLawLean.R9Ivrii.ImaginaryDescent
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! ## Rational recovery of the other intersection on a planar secant

In null coordinates the conic equation is bilinear. A degenerate linear
equation would force the slope into the constant field. -/

public section
noncomputable section
namespace Ivrii.Formal

variable {M : Type} [Field M] [CharZero M] {F H : Subfield M}
    {m z A B C D s u v : M}

theorem nonconstant_secant (hz : z ∈ F) (hz0 : z ≠ 0) (hm : m ∉ F)
    (ha : A ∈ F) (hd : D ∈ F) (hn : D ≠ 0) :
    D * (m+z) ≠ A * (m-z) := by
  intro he
  by_cases h : D = A
  · rw [← h] at he
    have h1 := mul_left_cancel₀ hn he
    have h2 : (2 : M)*z = 0 := by linear_combination h1
    exact mul_ne_zero (two_ne_zero' M) hz0 h2
  have h1 : m = (-(D + A) * z) / (D-A) := by
    rw [eq_div_iff (sub_ne_zero.mpr h)]
    linear_combination he
  apply hm
  rw [h1]
  exact F.div_mem (F.mul_mem (F.neg_mem (F.add_mem hd ha)) hz) (F.sub_mem hd ha)

theorem bilinear_secant (hf : F ≤ H) (hz : z ∈ F) (hz0 : z ≠ 0) (hm : m ∉ F)
    (hl : m ∈ H) (hu : u ∈ H) (hv : v ∈ H) (hs : s ≠ 0)
    (ha : A ∈ F) (hc : C ∈ F) (hd : D ∈ F)
    (hn : C*(u+(m-z)*s)+D ≠ 0)
    (he : (v+(m+z)*s)*(C*(u+(m-z)*s)+D) = A*(u+(m-z)*s)+B)
    (hp : v*(C*u+D) = A*u+B) : s ∈ H := by
  have ht : (m+z)*(C*u+D) + v*C*(m-z) + (m+z)*C*(m-z)*s = A*(m-z) := by
    apply mul_left_cancel₀ hs
    linear_combination he - hp
  have hc0 : C ≠ 0 := by
    intro e
    rw [e,zero_mul,zero_add] at hn
    simp only [e,zero_mul,zero_add,mul_zero,add_zero] at ht
    exact nonconstant_secant hz hz0 hm ha hd hn (by rwa [mul_comm D])
  have hp0 : m+z ≠ 0 := fun h => hm ((eq_neg_of_add_eq_zero_left h).symm ▸ F.neg_mem hz)
  have hn0 : m-z ≠ 0 := fun h => hm ((sub_eq_zero.mp h).symm ▸ hz)
  have h1 : s = (A*(m-z) - ((m+z)*(C*u+D) + v*C*(m-z))) / ((m+z)*C*(m-z)) := by
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero hp0 hc0) hn0)]
    linear_combination ht
  rw [h1]
  have hp' := H.add_mem hl (hf hz)
  have hn' := H.sub_mem hl (hf hz)
  exact H.div_mem (H.sub_mem (H.mul_mem (hf ha) hn')
    (H.add_mem (H.mul_mem hp' (H.add_mem (H.mul_mem (hf hc) hu) (hf hd)))
      (H.mul_mem (H.mul_mem hv (hf hc)) hn')))
    (H.mul_mem (H.mul_mem hp' (hf hc)) hn')

end Ivrii.Formal
