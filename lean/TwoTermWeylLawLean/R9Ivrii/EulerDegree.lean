module
public import TwoTermWeylLawLean.R9Ivrii.FreeMark
import Mathlib.Tactic.Ring

/-! ## Recognizing polynomial dependence by iterated differentiation

Subtract the Euler operator from multiplication by the top degree.
The result has strictly lower differential degree. -/

@[expose] public section
noncomputable section
namespace Ivrii.Formal

variable {I L : Type} [Field L]

def JointDegree (D : I → Derivation ℤ L L) : ℕ → L → Prop
  | 0, z => ∀ i, D i z = 0
  | n+1, z => ∀ i, JointDegree D n (D i z)

def CommuteFamily (A B : I → Derivation ℤ L L) : Prop :=
  ∀ i j z, A i (B j z) = B j (A i z)

variable {A B : I → Derivation ℤ L L} {a : I → L} {n : ℕ} {z : L}

theorem JointDegree.commuting (h : JointDegree A n z) (hc : CommuteFamily A B) (j : I) :
    JointDegree A n (B j z) := by
  induction n generalizing z with
  | zero =>
    intro i
    rw [hc,h i,map_zero]
  | succ n ih =>
    intro i
    rw [hc]
    exact ih (h i)

theorem JointDegree.zero (A : I → Derivation ℤ L L) (n : ℕ) :
    JointDegree A n 0 := by
  induction n with
  | zero => exact fun _ => map_zero _
  | succ n ih => intro i; rw [map_zero]; exact ih

variable [Fintype I] [DecidableEq I]

def eulerOp (A : I → Derivation ℤ L L) (a : I → L) (z : L) : L :=
  ∑ i, a i * A i z

theorem euler_derivative (hc : CommuteFamily A A)
    (ha : ∀ i j, A i (a j) = (Pi.single i 1 : I → L) j) (i : I) (z : L) :
    A i (eulerOp A a z) = eulerOp A a (A i z) + A i z := by
  simp only [eulerOp,map_sum,Derivation.leibniz,ha,smul_eq_mul,Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_) ?_
  · rw [hc i j]
  · simp [Pi.single_apply]

theorem JointDegree.lower (h : JointDegree A (n+1) z) (hc : CommuteFamily A A)
    (ha : ∀ i j, A i (a j) = (Pi.single i 1 : I → L) j) :
    JointDegree A n (eulerOp A a z - (n+1) • z) := by
  induction n generalizing z with
  | zero =>
    intro i
    rw [map_sub,euler_derivative hc ha,zero_add,one_smul]
    have hd : ∀ j, A j (A i z) = 0 := h i
    simp [eulerOp,hd]
  | succ n ih =>
    intro i
    rw [map_sub,euler_derivative hc ha,map_nsmul,add_smul,one_smul,add_sub_add_right_eq_sub]
    exact ih (h i)

theorem JointDegree.mem [CharZero L] {K : Subfield L} (h : JointDegree A n z)
    (hc : CommuteFamily A A)
    (ha : ∀ i j, A i (a j) = (Pi.single i 1 : I → L) j)
    (hk : ∀ i, a i ∈ K) (h0 : stationary A ≤ K) : z ∈ K := by
  induction n generalizing z with
  | zero => exact h0 h
  | succ n ih =>
    have he : eulerOp A a z ∈ K := K.sum_mem fun i _ => K.mul_mem (hk i) (ih (h i))
    have hz := K.sub_mem he (ih (h.lower hc ha))
    rw [sub_sub_cancel,nsmul_eq_mul] at hz
    have ht : ((n+1 : ℕ) : L) ∈ K := by
      simpa using (show (↑((n+1 : ℕ) : K) : L) ∈ K from Subtype.property _)
    have hh := K.div_mem hz ht
    have hn : ((n+1 : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    rwa [mul_div_cancel_left₀ _ hn] at hh

end Ivrii.Formal
