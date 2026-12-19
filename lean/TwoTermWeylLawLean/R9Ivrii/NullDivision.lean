module
public import TwoTermWeylLawLean.R9Ivrii.TopCoefficient
import Mathlib.Algebra.MvPolynomial.Funext

/-! ## Polynomial division on the Euclidean null cone

Division by the squared norm gives a linear remainder in the missing
coordinate. Over the reals its norm can vanish identically only if both
coefficients vanish. -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace Ivrii.Formal.NullArc

variable {n : ℕ}

def radial (d : ℕ) : MvPolynomial (Fin d) ℝ := ∑ i, X i ^ 2

def extendSide (e : Axes n) := rename (R := ℝ) fun i => e (some i)

theorem radial_split (e : Axes n) :
    radial (n+1) = X (e none) ^ 2 + extendSide e (radial n) := by
  unfold radial extendSide
  rw [← Equiv.sum_comp e,Fintype.sum_option]
  simp

theorem radial_division (e : Axes n) (P : MvPolynomial (Axis n) ℝ) :
    ∃ (W : MvPolynomial (Axis n) ℝ) (U V : MvPolynomial (Fin n) ℝ),
    P = radial (n+1) * W + extendSide e U + extendSide e V * X (e none) := by
  induction P using MvPolynomial.induction_on with
  | C r => exact ⟨0,C r,0,by simp [extendSide]⟩
  | add p q hp hq =>
    obtain ⟨w,u,v,hw⟩ := hp
    obtain ⟨t,a,b,ht⟩ := hq
    exact ⟨w+t,u+a,v+b,by rw [hw,ht,map_add,map_add]; ring⟩
  | mul_X p i hp =>
    obtain ⟨w,u,v,hw⟩ := hp
    obtain ⟨_|j,rfl⟩ := e.surjective i
    · refine ⟨w * X (e none) + extendSide e v,-v * radial n,u,?_⟩
      rw [hw,map_mul,map_neg,radial_split e]
      ring
    · refine ⟨w * X (e (some j)),u * X j,v * X j,?_⟩
      rw [hw,map_mul,map_mul,show extendSide e (X j) = X (e (some j)) from rename_X _ _]
      ring

theorem radial_ne (hn : 1 ≤ n) : radial n ≠ 0 := by
  intro he
  have hh := congrArg (eval (fun _ => (1 : ℝ))) he
  simp [radial] at hh
  omega

theorem radial_real (hn : 1 ≤ n) (U V : MvPolynomial (Fin n) ℝ)
    (h : U ^ 2 + V ^ 2 * radial n = 0) : U = 0 ∧ V = 0 := by
  have hu : U = 0 := by
    apply MvPolynomial.funext
    intro x
    have hh := congrArg (eval x) h
    simp only [map_add,map_mul,map_pow,radial,map_sum,eval_X,map_zero] at hh
    rw [map_zero]
    have hp := mul_nonneg (sq_nonneg (eval x V))
      (Finset.sum_nonneg (s := Finset.univ) (fun i _ => sq_nonneg (x i)))
    nlinarith [sq_nonneg (eval x U)]
  rw [hu,zero_pow (by decide),zero_add] at h
  exact ⟨hu,sq_eq_zero_iff.mp (mul_eq_zero.mp h |>.resolve_right (radial_ne hn))⟩

end Ivrii.Formal.NullArc
