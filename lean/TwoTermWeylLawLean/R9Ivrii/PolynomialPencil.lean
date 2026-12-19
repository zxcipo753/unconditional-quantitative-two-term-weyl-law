module
public import TwoTermWeylLawLean.R9Ivrii.CoefficientMap
import Mathlib.Tactic.Ring

/-! ## Differentiating a rational function for a pencil that fixes the variable -/

@[expose] public section
noncomputable section
open Polynomial
namespace Ivrii.Formal

variable {L I : Type} [Field L] {M : Subfield L} {y z r : L} {p q : L[X]}
    {A B : I → Derivation ℤ L L}

def lineOp (A B : I → Derivation ℤ L L) (y : L) (i : I) : Derivation ℤ L L :=
  A i - y • B i

theorem lineOp_apply (i : I) :
    lineOp A B y i z = A i z - y * B i z := rfl

def polyOp (A B : I → Derivation ℤ L L) (i : I) (p : L[X]) : L[X] :=
  coeffMap (A i).toLinearMap.toAddMonoidHom p - X * coeffMap (B i).toLinearMap.toAddMonoidHom p

theorem Over.polyOp_mem (hp : Over M p) (ha : DiffClosed A M) (hb : DiffClosed B M) (i : I) :
    Over M (polyOp A B i p) :=
  (coeffMap_closed _ (ha i) hp).sub ((over_X M).mul (coeffMap_closed _ (hb i) hp))

theorem polyOp_zero (i : I) (p : L[X]) : (polyOp A B i p).coeff 0 = A i (p.coeff 0) := by
  rw [polyOp,coeff_sub,coeff_X_mul_zero,sub_zero,coeffMap_coeff]
  rfl

theorem polyOp_eval {i : I} (hy : lineOp A B y i y = 0) (p : L[X]) :
    lineOp A B y i (p.eval y) = (polyOp A B i p).eval y := by
  unfold polyOp
  induction p using Polynomial.induction_on with
  | C c =>
    rw [eval_C,coeffMap_C,coeffMap_C,eval_sub,eval_mul,eval_X,eval_C,eval_C]
    rfl
  | add p q hp hq =>
    rw [eval_add,map_add,hp,hq,coeffMap_add,coeffMap_add]
    simp only [eval_sub,eval_add,eval_mul]
    ring
  | monomial n c ih =>
    rw [pow_succ,← mul_assoc,mul_comm _ X,eval_mul,eval_X,Derivation.leibniz,hy,ih,
      coeffMap_X,coeffMap_X]
    simp only [smul_eq_mul,eval_sub,eval_mul,eval_X]
    ring

theorem rational_constant (ht : Transcendental M y)
    (ha : DiffClosed A M) (hb : DiffClosed B M)
    (hp : Over M p) (hq : Over M q) (hq0 : q.coeff 0 = 1)
    (hz : z * q.eval y = p.eval y) {i : I} (hy : lineOp A B y i y = 0)
    (hr : lineOp A B y i z = r) (hm : r ∈ M) :
    A i (p.coeff 0) = r := by
  have hd := congrArg (lineOp A B y i) hz
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,hr,polyOp_eval hy,polyOp_eval hy] at hd
  have he := ((Over.const hm |>.mul hq |>.mul hq).add
    (hp.mul (hq.polyOp_mem ha hb i))).sub ((hp.polyOp_mem ha hb i).mul hq)
  have hzero := he.eval_trans ht (by
    simp only [eval_sub,eval_add,eval_mul,eval_C,← hd,← hz]
    ring)
  have hj := congrArg (fun f : L[X] => f.coeff 0) hzero
  simp only [coeff_sub,coeff_add,mul_coeff_zero,coeff_C_zero,polyOp_zero,hq0,
    Derivation.map_one_eq_zero,mul_one,mul_zero,add_zero,coeff_zero,sub_eq_zero] at hj
  exact hj.symm

end Ivrii.Formal
