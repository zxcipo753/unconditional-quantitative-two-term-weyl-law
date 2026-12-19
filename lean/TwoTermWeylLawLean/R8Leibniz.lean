module
public import TwoTermWeylLawLean.R7JetGate

@[expose] public section
noncomputable section
namespace Weyl.Jet.Infinite
open Finset

variable {A : Type} [CommRing A] [Algebra ℚ A] (δ : Derivation ℚ A A)

def iterD : ℕ → A →ₗ[ℚ] A
  | 0 => LinearMap.id
  | n+1 => (iterD n).comp δ.toLinearMap

theorem iter_step (n : ℕ) (x : A) : iterD δ (n+1) x = iterD δ n (δ x) := rfl

theorem iter_product (n : ℕ) (x y : A) :
    iterD δ n (x*y) =
      ∑ i ∈ range (n+1), n.choose i • (iterD δ i x * iterD δ (n-i) y) := by
  induction n generalizing x y with
  | zero => simp [iterD]
  | succ n ih =>
    rw [iter_step,Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm y,
      map_add,ih,ih,add_comm]
    rw [sum_range_succ' (fun i => (n+1).choose i •
      (iterD δ i x * iterD δ (n+1-i) y)),sum_range_succ' (fun i => n.choose i •
      (iterD δ i x * iterD δ (n-i) (δ y))),sum_range_succ (fun i => n.choose i •
      (iterD δ i (δ x) * iterD δ (n-i) y))]
    simp only [Nat.choose_zero_right,one_smul,Nat.sub_zero,iter_step,Nat.choose_succ_succ,
      add_smul,Nat.succ_sub_succ,sum_add_distrib]
    rw [sum_range_succ (fun i => n.choose i • (iterD δ i (δ x) * iterD δ (n-i) y)),
      sum_range_succ (fun i => n.choose (i+1) • (iterD δ i (δ x) * iterD δ (n-i) y))]
    have h : (∑ i ∈ range n, n.choose (i+1) •
        (iterD δ i (δ x) * iterD δ (n-(i+1)) (δ y))) =
        ∑ i ∈ range n, n.choose (i+1) • (iterD δ i (δ x) * iterD δ (n-i) y) := by
      refine sum_congr rfl fun i hi => ?_
      have ht := mem_range.mp hi
      conv_rhs => rw [show n-i = n-(i+1)+1 by omega,iter_step]
    rw [h,Nat.choose_eq_zero_of_lt (Nat.lt_succ_self _),zero_smul]
    abel

end Weyl.Jet.Infinite
