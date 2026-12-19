module
public import TwoTermWeylLawLean.R9Ivrii.RationalTail

/-! ## Descent without a completion

The cross product with its coefficient projection is divisible by every
power of X. This recovers a rational presentation over the smaller field. -/

public section
noncomputable section
open Polynomial
namespace Ivrii.Formal

variable {L I : Type} [Field L] {M K : Subfield L} {y z : L} {p q : L[X]}
    {A B : I → Derivation ℤ L L} {n : ℕ}

theorem residual_divisible (ht : Transcendental M y) (ha : DiffClosed A M)
    (hb : DiffClosed B M) (hc : CommuteFamily A B)
    (hk : ∀ n, ∀ c ∈ M, JointDegree A n c → c ∈ K) (π : L →ₗ[K] L)
    (hp : Over M p) (hq : Over M q) (hq0 : q.coeff 0 = 1)
    (hz : z * q.eval y = p.eval y) (hy : ∀ i, lineOp A B y i y = 0)
    (hr : ∀ i, lineOp A B y i z ∈ M ∧ JointDegree A n (lineOp A B y i z)) (m : ℕ) :
    X ^ m ∣ p * coeffMap π.toAddMonoidHom q - coeffMap π.toAddMonoidHom p * q := by
  induction m generalizing n p z with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ m ih =>
    obtain ⟨hj,t,w,hm,he,hw,hd⟩ := line_tail ht ha hb hc hp hq hq0 hz hy hr
    rw [residual_step π (hk _ _ (hp 0) hj) q t he,pow_succ']
    exact mul_dvd_mul_left X (ih hm hw hd)

theorem Over.mono {H : Subfield L} (hp : Over K p) (h : K ≤ H) : Over H p :=
  fun i => h (hp i)

theorem Over.eval_ne (ht : Transcendental M y) (hp : Over M p) (hn : p ≠ 0) :
    p.eval y ≠ 0 := fun h => hn (hp.eval_trans ht h)

theorem rational_mem (hp : Over K p) (hq : Over K q) (hne : q.eval y ≠ 0)
    (hz : z * q.eval y = p.eval y) : z ∈ insertRoot K y := by
  rw [(eq_div_iff hne).mpr hz]
  exact (insertRoot K y).div_mem (hp.eval_mem (le_insertRoot K y) (root_mem K y))
    (hq.eval_mem (le_insertRoot K y) (root_mem K y))

theorem regular_descent (ht : Transcendental M y) (ha : DiffClosed A M)
    (hb : DiffClosed B M) (hc : CommuteFamily A B) (hle : K ≤ M)
    (hk : ∀ n, ∀ c ∈ M, JointDegree A n c → c ∈ K)
    (hp : Over M p) (hq : Over M q) (hq0 : q.coeff 0 = 1)
    (hz : z * q.eval y = p.eval y) (hy : ∀ i, lineOp A B y i y = 0)
    (hr : ∀ i, lineOp A B y i z = 0) : z ∈ insertRoot K y := by
  obtain ⟨π,hπ,he⟩ := field_projection K
  have hv := residual_divisible (n := 0) ht ha hb hc hk π hp hq hq0 hz hy
    (by intro i; rw [hr]; exact ⟨M.zero_mem,JointDegree.zero A 0⟩)
  have hd : p * coeffMap π.toAddMonoidHom q - coeffMap π.toAddMonoidHom p * q = 0 := by
    ext i
    rw [X_pow_dvd_iff.mp (hv (i+1)) i (Nat.lt_succ_self i),coeff_zero]
  have hne : q ≠ 0 := fun h => zero_ne_one (α := L) (by simpa only [h,coeff_zero] using hq0)
  have hneq : coeffMap π.toAddMonoidHom q ≠ 0 := by
    intro h
    have heq := congrArg (fun f : L[X] => f.coeff 0) h
    simp only [coeffMap_coeff,hq0,coeff_zero] at heq
    exact one_ne_zero ((he _ K.one_mem).symm.trans heq)
  apply rational_mem (coeffMap_image π hπ p) (coeffMap_image π hπ q)
    (((coeffMap_image π hπ q).mono hle).eval_ne ht hneq)
  have ht' := congrArg (eval y) (sub_eq_zero.mp hd)
  rw [eval_mul,eval_mul,← hz,mul_assoc,mul_comm (q.eval y),← mul_assoc] at ht'
  exact mul_right_cancel₀ (hq.eval_ne ht hne) ht'

end Ivrii.Formal
