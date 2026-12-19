module
public import TwoTermWeylLawLean.R9Ivrii.AppendixA.JetRanking

/-! # Differentiating an algebraic entry over a field which need not be differential -/
@[expose] public section
noncomputable section
open Set Finsupp
namespace Ivrii.AppendixA.Diff
variable {σ ι F : Type} [LinearOrder σ] [LinearOrder ι] [Field F]

open Polynomial
variable {K L : Subfield F} {D : Derivation ℤ F F} {x : F}

theorem remainder (h : K ≤ L) (hd : ∀ y ∈ K, D y ∈ L) (hx : x ∈ L)
    (p : Polynomial K) :
    aeval x p ∈ L ∧ D (aeval x p) - aeval x (derivative p) * D x ∈ L := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C,derivative_C,map_zero,zero_mul,sub_zero]
    exact ⟨h a.2,hd _ a.2⟩
  | add p q hp hq =>
    rw [map_add,map_add,map_add,map_add,add_mul,add_sub_add_comm]
    exact ⟨L.add_mem hp.1 hq.1,L.add_mem hp.2 hq.2⟩
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,derivative_mul,derivative_X,mul_one,
      map_add,map_mul (aeval x) _ X,map_mul (aeval x) _ X,aeval_X,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    refine ⟨L.mul_mem ih.1 hx,?_⟩
    convert L.mul_mem ih.2 hx using 1
    ring

theorem derivative_in [CharZero F] (h : K ≤ L) (hd : ∀ y ∈ K, D y ∈ L) (hx : x ∈ L)
    (ha : IsAlgebraic K x) : D x ∈ L := by
  let _ : CharZero K := ⟨fun _ _ he => by exact_mod_cast congrArg Subtype.val he⟩
  let p := minpoly K x
  have h0 : aeval x p = 0 := minpoly.aeval _ _
  have hs := (minpoly.irreducible ha.isIntegral).separable.aeval_derivative_ne_zero h0
  have hm := (remainder h hd hx p).2
  rw [h0,map_zero,zero_sub] at hm
  have hv := L.div_mem (L.neg_mem hm) (remainder h hd hx (derivative p)).1
  rw [neg_neg,mul_div_cancel_left₀ _ hs] at hv
  exact hv

theorem field_derivative {s : Set F} (h : Subfield.closure s ≤ L)
    (hd : ∀ y ∈ s, D y ∈ L) (hx : x ∈ Subfield.closure s) : D x ∈ L := by
  induction hx using Subfield.closure_induction with
  | mem x hx => exact hd x hx
  | one => rw [Derivation.map_one_eq_zero]; exact L.zero_mem
  | neg x _ ih => rw [map_neg]; exact L.neg_mem ih
  | add x y _ _ ih ij => rw [map_add]; exact L.add_mem ih ij
  | inv x hx ih =>
    rw [Derivation.leibniz_inv,smul_eq_mul]
    exact L.mul_mem (L.neg_mem (L.pow_mem (L.inv_mem (h hx)) 2)) ih
  | mul x y hx hy ih ij =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact L.add_mem (L.mul_mem (h hx) ij) (L.mul_mem (h hy) ih)

end Ivrii.AppendixA.Diff
