module
public import TwoTermWeylLawLean.R9Ivrii.PolynomialPencil
import Mathlib.Tactic.Ring

/-! ## Removing a constant term and propagating the differential bound -/

public section
noncomputable section
open Polynomial
namespace Ivrii.Formal

variable {L I : Type} [Field L] {M K : Subfield L} {y z c : L} {p q : L[X]}
    {A B : I → Derivation ℤ L L} {n : ℕ}

theorem split_poly (p : L[X]) (h : p.coeff 0 = 0) : p = X * p.divX := by
  simpa only [h,map_zero,add_zero,mul_comm X] using (divX_mul_X_add p).symm

theorem rational_tail (h : y ≠ 0) (hp : Over M p) (hq : Over M q)
    (hq0 : q.coeff 0 = 1) (hz : z * q.eval y = p.eval y) :
    ∃ t : L[X], ∃ w : L, Over M t ∧ p = C (p.coeff 0) * q + X * t ∧
      z = p.coeff 0 + y * w ∧ w * q.eval y = t.eval y := by
  let s := p - C (p.coeff 0) * q
  have h0 : s.coeff 0 = 0 := by simp [s,mul_coeff_zero,hq0]
  have he := (sub_eq_iff_eq_add'.mp (split_poly s h0))
  have hw : z = p.coeff 0 + y * ((z-p.coeff 0)/y) := by rw [mul_div_cancel₀ _ h,add_sub_cancel]
  refine ⟨s.divX,_,(hp.sub ((Over.const (hp 0)).mul hq)).divX,he,hw,?_⟩
  have hg := congrArg (eval y) he
  simp only [eval_add,eval_mul,eval_C,eval_X,← hz] at hg
  rw [hw,add_mul,add_right_inj, mul_assoc] at hg
  exact mul_left_cancel₀ h hg

theorem line_tail (ht : Transcendental M y)
    (ha : DiffClosed A M) (hb : DiffClosed B M) (hc : CommuteFamily A B)
    (hp : Over M p) (hq : Over M q) (hq0 : q.coeff 0 = 1)
    (hz : z * q.eval y = p.eval y) (hy : ∀ i, lineOp A B y i y = 0)
    (hr : ∀ i, lineOp A B y i z ∈ M ∧ JointDegree A n (lineOp A B y i z)) :
    JointDegree A (n+1) (p.coeff 0) ∧
    ∃ t : L[X], ∃ w : L, Over M t ∧ p = C (p.coeff 0) * q + X * t ∧
      w * q.eval y = t.eval y ∧ ∀ i, lineOp A B y i w ∈ M ∧
        JointDegree A (n+1) (lineOp A B y i w) := by
  have hd (i : I) := rational_constant ht ha hb hp hq hq0 hz (hy i) rfl (hr i).1
  have hj : JointDegree A (n+1) (p.coeff 0) := by
    intro i
    rw [hd]
    exact (hr i).2
  obtain ⟨t,w,hm,he,hw,hw'⟩ := rational_tail ht.ne_zero hp hq hq0 hz
  refine ⟨hj,t,w,hm,he,hw',fun i => ?_⟩
  have hi := hd i
  rw [hw,map_add,Derivation.leibniz,hy,smul_zero,add_zero,smul_eq_mul,
    lineOp_apply (z := p.coeff 0)] at hi
  have hg : lineOp A B y i w = B i (p.coeff 0) := by
    apply mul_left_cancel₀ ht.ne_zero
    exact (sub_eq_iff_eq_add'.mpr hi).symm.trans (sub_sub_cancel _ _)
  rw [hg]
  exact ⟨hb i _ (hp 0),hj.commuting hc i⟩

theorem residual_step (π : L →ₗ[K] L) (hc : c ∈ K) (q t : L[X])
    (he : p = C c * q + X * t) :
    p * coeffMap π.toAddMonoidHom q - coeffMap π.toAddMonoidHom p * q =
      X * (t * coeffMap π.toAddMonoidHom q - coeffMap π.toAddMonoidHom t * q) := by
  rw [he,coeffMap_add,coeffMap_mul π (Over.const hc),coeffMap_X]
  ring

end Ivrii.Formal
