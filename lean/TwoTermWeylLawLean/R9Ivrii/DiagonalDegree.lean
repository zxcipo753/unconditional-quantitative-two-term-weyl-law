module
public import TwoTermWeylLawLean.R9Ivrii.NullBound
import Mathlib.LinearAlgebra.Lagrange

/-! ## Degree on the diagonal of a plane by interpolation on parallel lines -/

public section
noncomputable section
open Polynomial
namespace Ivrii.Formal.NullArc

variable {I K : Type} [Field K] [Algebra ℝ K] {u v : I → K} {k l : ℕ}
    {P : MvPolynomial I ℝ}

theorem diagonal_degree (hu : ∀ x, (restrict x u P).natDegree ≤ k)
    (hv : ∀ x, (restrict x v P).natDegree ≤ l) :
    (restrict 0 (u+v) P).natDegree ≤ l + k := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℝ K).injective
  let s := Finset.range (k+1)
  let w : ℕ → K := Nat.cast
  have hw : Set.InjOn w s := Nat.cast_injective.injOn
  have hs : s.card = k+1 := Finset.card_range _
  have he : restrict 0 (u+v) P =
      ∑ i ∈ s, restrict (w i • u) v P * Lagrange.basis s w i := by
    apply Polynomial.funext
    intro t
    have ht : (restrict (t • v) u P).degree < s.card := by
      apply degree_le_natDegree.trans_lt
      rw [hs]
      exact_mod_cast Nat.lt_succ_of_le (hu _)
    have h := Lagrange.eq_interpolate hw ht
    rw [Lagrange.interpolate_apply] at h
    rw [line_value,zero_add,smul_add,add_comm,← line_value,h,eval_finsetSum,eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_mul,eval_C,eval_mul,line_value,line_value,add_comm]
  rw [he]
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => natDegree_mul_le.trans
    (Nat.add_le_add (hv _) ?_)
  rw [Lagrange.natDegree_basis hw hi,hs,Nat.add_sub_cancel]

end Ivrii.Formal.NullArc
