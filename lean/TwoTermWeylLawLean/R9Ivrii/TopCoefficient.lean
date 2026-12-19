module
public import TwoTermWeylLawLean.R9Ivrii.AlgebraicHit
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! ## The highest coefficient of a line restriction

The component in the total degree depends only on the direction, over
arbitrary real algebras including the power series ring. -/

@[expose] public section
noncomputable section
open Polynomial
namespace Ivrii.Formal.NullArc

variable {I S : Type} [CommRing S] [Algebra ℝ S]

omit [Algebra ℝ S] in
theorem prod_top (s : Finset I) (f : I → S[X]) (d : I → ℕ)
    (hf : ∀ i, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, d i ∧
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (f i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,Finset.prod_insert hi]
    exact ⟨natDegree_mul_le.trans (Nat.add_le_add (hf i) ih.1),
      (coeff_mul_add_eq_of_natDegree_le (hf i) ih.1).trans (by rw [ih.2])⟩

theorem monomial_top [Nontrivial S] (x v : I → S) (d : I →₀ ℕ) (r : ℝ) :
    (restrict x v (MvPolynomial.monomial d r)).natDegree ≤ d.degree ∧
    (restrict x v (MvPolynomial.monomial d r)).coeff d.degree =
      MvPolynomial.aeval v (MvPolynomial.monomial d r) := by
  let g := fun i => C (x i) + X * C (v i)
  have hg (i) : (g i).natDegree ≤ 1 := by
    refine natDegree_add_le_of_degree_le (by simp) (natDegree_mul_le.trans ?_)
    simp
  have hp (i) : (g i ^ d i).natDegree ≤ d i := by
    simpa using natDegree_pow_le_of_le (d i) (hg i)
  obtain ⟨hb,he⟩ := prod_top d.support (fun i => g i ^ d i) d hp
  have h1 (i) : (g i ^ d i).coeff (d i) = v i ^ d i := by
    simpa [g,coeff_X_mul] using coeff_pow_of_natDegree_le (m := d i) (hg i)
  rw [restrict,MvPolynomial.aeval_monomial,MvPolynomial.aeval_monomial]
  change (C (algebraMap ℝ S r) * ∏ i ∈ d.support, g i ^ d i).natDegree ≤ _ ∧
    (C (algebraMap ℝ S r) * ∏ i ∈ d.support, g i ^ d i).coeff _ = _
  rw [Finsupp.degree_apply,coeff_C_mul,he]
  simp_rw [h1]
  exact ⟨(natDegree_C_mul_le _ _).trans hb,rfl⟩

def topForm (P : MvPolynomial I ℝ) := MvPolynomial.homogeneousComponent P.totalDegree P

theorem restrict_top [Nontrivial S] (x v : I → S) (P : MvPolynomial I ℝ) :
    (restrict x v P).natDegree ≤ P.totalDegree ∧
    (restrict x v P).coeff P.totalDegree = MvPolynomial.aeval v (topForm P) := by
  have h : restrict x v P = ∑ d ∈ P.support, restrict x v (MvPolynomial.monomial d (P.coeff d)) :=
    (congrArg (restrict x v) P.as_sum).trans (map_sum _ _ _)
  have hd (d) (hm : d ∈ P.support) : d.degree ≤ P.totalDegree := MvPolynomial.le_totalDegree hm
  rw [h]
  refine ⟨natDegree_sum_le_of_forall_le _ _ (fun d hm =>
    (monomial_top x v d _).1.trans (hd d hm)),?_⟩
  rw [finsetSum_coeff,topForm,MvPolynomial.homogeneousComponent_apply,map_sum,Finset.sum_filter]
  refine Finset.sum_congr rfl fun d hm => ?_
  split
  next he => rw [← he]; exact (monomial_top x v d _).2
  next he =>
    exact coeff_eq_zero_of_natDegree_lt
      ((monomial_top x v d _).1.trans_lt (lt_of_le_of_ne (hd d hm) he))

end Ivrii.Formal.NullArc
