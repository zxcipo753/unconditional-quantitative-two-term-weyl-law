module
public import TwoTermWeylLawLean.R9Ivrii.SelectedBranch
import Mathlib.Algebra.MvPolynomial.Funext

/-! ## Polynomial identities at a generic projective null line

A polynomial in slopes and offsets which vanishes at one generic null
line vanishes for every null slope and every offset in the chart. -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace Ivrii.Formal.NullArc

variable {n : ℕ} {K : Type} [Field K] [Algebra ℝ K] {a b : Fin n → K}

def omittedNorm (r : Fin n) : MvPolynomial (Others r ⊕ Fin n) ℝ :=
  1 + ∑ i : Others r, X (.inl i) ^ 2

theorem omitted_eval (r : Fin n) (ha : cone a = 0) (b : Fin n → K) :
    aeval (short r a b) (omittedNorm r) = -(a r ^ 2) := by
  rw [last_sq ha r,neg_neg]
  simp [omittedNorm,short,others]

theorem null_remainder (r : Fin n) (P : MvPolynomial (Vars n) ℝ) :
    ∃ U V : MvPolynomial (Others r ⊕ Fin n) ℝ, ∀ c d : Fin n → K, cone c = 0 →
      aeval (Sum.elim c d) P = aeval (short r c d) U + aeval (short r c d) V * c r := by
  induction P using MvPolynomial.induction_on with
  | C t => exact ⟨C t,0,by intros; simp⟩
  | add p q hp hq =>
    obtain ⟨u,v,hu⟩ := hp
    obtain ⟨s,t,hs⟩ := hq
    refine ⟨u+s,v+t,fun c d hc => ?_⟩
    rw [map_add,hu c d hc,hs c d hc,map_add,map_add]
    ring
  | mul_X p i hp =>
    obtain ⟨u,v,hu⟩ := hp
    rcases i with i|i
    · by_cases hi : i = r
      · subst i
        refine ⟨-v * omittedNorm r,u,fun c d hc => ?_⟩
        rw [map_mul,hu c d hc,aeval_X,Sum.elim_inl,map_mul,map_neg,omitted_eval r hc]
        ring
      · refine ⟨u * X (.inl ⟨i,hi⟩),v * X (.inl ⟨i,hi⟩),fun c d hc => ?_⟩
        simp only [map_mul,hu c d hc,aeval_X,short,others,Sum.elim_inl]
        ring
    · refine ⟨u * X (.inr i),v * X (.inr i),fun c d hc => ?_⟩
      simp only [map_mul,hu c d hc,aeval_X,short,Sum.elim_inr]
      ring

theorem omitted_real (r : Fin n) (U V : MvPolynomial (Others r ⊕ Fin n) ℝ)
    (h : U ^ 2 + V ^ 2 * omittedNorm r = 0) : U = 0 ∧ V = 0 := by
  have hv (x : Others r ⊕ Fin n → ℝ) :
      eval x U = 0 ∧ eval x V = 0 := by
    have hh := congrArg (eval x) h
    simp only [map_add,map_mul,map_pow,omittedNorm,map_one,map_sum,eval_X,map_zero] at hh
    have hs : 0 ≤ ∑ i : Others r, x (.inl i) ^ 2 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have hm := mul_nonneg (sq_nonneg (eval x V)) hs
    constructor <;> nlinarith [sq_nonneg (eval x U),sq_nonneg (eval x V)]
  exact ⟨MvPolynomial.funext fun x => by rw [map_zero,(hv x).1],
    MvPolynomial.funext fun x => by rw [map_zero,(hv x).2]⟩

theorem Generic.identity (h : Generic a b) (hn : 1 ≤ n) {P : MvPolynomial (Vars n) ℝ}
    (hp : aeval (Sum.elim a b) P = 0) {c : Fin n → K} (hc : cone c = 0) (d : Fin n → K) :
    aeval (Sum.elim c d) P = 0 := by
  let r : Fin n := ⟨0,hn⟩
  obtain ⟨U,V,he⟩ := null_remainder (K := K) r P
  rw [he a b h.null] at hp
  have ht : U ^ 2 + V ^ 2 * omittedNorm r = 0 := by
    apply algebraicIndependent_iff.mp (h.free r)
    rw [map_add,map_mul,map_pow,map_pow,omitted_eval r h.null]
    linear_combination (aeval (short r a b) U - aeval (short r a b) V * a r) * hp
  obtain ⟨rfl,rfl⟩ := omitted_real r U V ht
  rw [he c d hc,map_zero,zero_mul,zero_add]

end Ivrii.Formal.NullArc
