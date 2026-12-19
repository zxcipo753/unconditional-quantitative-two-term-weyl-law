module
public import TwoTermWeylLawLean.R9Ivrii.DiagonalResidue
public import Mathlib.LinearAlgebra.Lagrange

/-! ## Interpolation at integer arguments preserves transverse divisibility -/

public section
noncomputable section
open Polynomial Finset
namespace Ivrii.Formal.SeriesChart

variable {K M : Type} [Field K] [Field M] {D : Derivation ℤ K K}
    {J : SeriesChart D M}

theorem Reg.sum {I : Type} {s : Finset I} {v : I → M}
    (hv : ∀ i ∈ s, J.Reg (v i)) : J.Reg (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact J.res_zero.reg
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (hv i (mem_insert_self _ _)).add (ih (fun k hk => hv k (mem_insert_of_mem hk)))

theorem Reg.prod {I : Type} {s : Finset I} {v : I → M}
    (hv : ∀ i ∈ s, J.Reg (v i)) : J.Reg (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact J.res_one.reg
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact (hv i (mem_insert_self _ _)).mul (ih (fun k hk => hv k (mem_insert_of_mem hk)))

theorem basis_reg [CharZero K] {x : M} (hx : J.Reg x) (s : Finset ℕ) (i : ℕ) :
    J.Reg ((Lagrange.basis s (fun n : ℕ => (n : M)) i).eval x) := by
  rw [Lagrange.basis,eval_prod]
  apply Reg.prod
  intro j hj
  rw [Lagrange.basisDivisor,eval_mul,eval_C,eval_sub,eval_X,eval_C]
  have hn : (i : K) ≠ (j : K) :=
    fun h => (mem_erase.mp hj).1 (Nat.cast_injective (R := K) h.symm)
  exact (((J.res_nat i).sub (J.res_nat j)).inv (sub_ne_zero.mpr hn)).reg.mul
    (hx.sub (J.res_nat _).reg)

theorem interpolate_naturals [CharZero M] (p : M[X]) :
    p = Lagrange.interpolate (range (p.natDegree+1)) (fun n : ℕ => (n : M))
      (fun i => p.eval (i : M)) := by
  apply Lagrange.eq_interpolate (Nat.cast_injective (R := M)).injOn
  rw [card_range]
  exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_self p.natDegree)

theorem nat_ext [CharZero M] {p q : M[X]} (h : ∀ n : ℕ, p.eval (n : M) = q.eval (n : M)) : p = q := by
  apply sub_eq_zero.mp
  have hz : (fun i : ℕ => (p-q).eval (i : M)) = 0 := by
    funext i
    rw [eval_sub,h,sub_self]
    rfl
  exact (interpolate_naturals _).trans (by rw [hz,map_zero])

theorem interpolate_reg [CharZero M] [CharZero K] {x z : M} (hx : J.Reg x)
    {p : M[X]} (hp : ∀ n : ℕ, J.Reg (p.eval (n : M) / z)) : J.Reg (p.eval x / z) := by
  rw [interpolate_naturals p,Lagrange.interpolate_apply,eval_finsetSum,Finset.sum_div]
  apply Reg.sum
  intro i _
  rw [eval_mul,eval_C,mul_div_right_comm]
  exact (hp i).mul (basis_reg hx _ _)

theorem eval_reg [CharZero M] [CharZero K] {x : M} (hx : J.Reg x)
    {p : M[X]} (hp : ∀ n : ℕ, J.Reg (p.eval (n : M))) : J.Reg (p.eval x) := by
  simpa only [div_one] using interpolate_reg (p := p) (z := 1) hx
    (fun n => by rw [div_one]; exact hp n)

end Ivrii.Formal.SeriesChart
