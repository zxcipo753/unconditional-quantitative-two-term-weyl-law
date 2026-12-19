module
public import TwoTermWeylLawLean.R9Ivrii.PencilDescent

/-! ## A normalized rational presentation of least denominator degree -/

@[expose] public section
noncomputable section
open Polynomial
namespace Ivrii.Formal

variable {L : Type} [Field L] {M K : Subfield L} {y z : L} {p q : L[X]}

def LeastPair (M : Subfield L) (y z : L) (p q : L[X]) : Prop :=
  Over M p ∧ Over M q ∧ q.Monic ∧ z * q.eval y = p.eval y ∧
    ∀ s t : L[X], Over M s → Over M t → t ≠ 0 → z * t.eval y = s.eval y →
      q.natDegree ≤ t.natDegree

theorem least_pair (h : z ∈ insertRoot M y) : ∃ p q : L[X], LeastPair M y z p q := by
  classical
  let P (n : ℕ) := ∃ p q : L[X], Over M p ∧ Over M q ∧ q ≠ 0 ∧
      z * q.eval y = p.eval y ∧ q.natDegree = n
  have he : ∃ n, P n := by
    obtain ⟨p,q,hp,hq,hn,hz⟩ := rational_pair h
    exact ⟨_,p,q,hp,hq,hn,hz,rfl⟩
  obtain ⟨p,q,hp,hq,hn,hz,hd⟩ := Nat.find_spec he
  have hl : q.leadingCoeff ∈ M := hq _
  have hc := Over.const (M.inv_mem hl)
  refine ⟨_,_,hp.mul hc,hq.mul hc,monic_mul_leadingCoeff_inv hn,?_,?_⟩
  · rw [eval_mul,eval_mul,← mul_assoc,hz]
  · intro s t hs ht ht' he'
    exact (natDegree_mul_C_le _ _).trans (hd ▸ Nat.find_min' he ⟨s,t,hs,ht,ht',he',rfl⟩)

theorem projected_pair (ht : Transcendental M y) (hle : K ≤ M)
    (hp : Over M p) (hq : Over M q) (hz : z * q.eval y = p.eval y)
    (hk : z ∈ insertRoot K y) (π : L →ₗ[K] L) :
    z * (coeffMap π.toAddMonoidHom q).eval y = (coeffMap π.toAddMonoidHom p).eval y := by
  obtain ⟨s,t,hs,hu,hn,he⟩ := rational_pair hk
  have hv := ((hs.mono hle).mul hq).sub ((hu.mono hle).mul hp)
  have hi := sub_eq_zero.mp (hv.eval_trans ht (by
    rw [eval_sub,eval_mul,eval_mul,← hz,← he,mul_assoc,mul_left_comm z,sub_self]))
  have hj := congrArg (coeffMap π.toAddMonoidHom) hi
  rw [coeffMap_mul π hs,coeffMap_mul π hu] at hj
  have hd := congrArg (eval y) hj
  rw [eval_mul,eval_mul,← he,mul_comm z,mul_assoc] at hd
  exact mul_left_cancel₀ ((hu.mono hle).eval_ne ht hn) hd

theorem projection_cancel (π : L →ₗ[K] L) (he : ∀ x ∈ K, π x = x)
    (hm : q.Monic) (h : q - coeffMap π.toAddMonoidHom q ≠ 0) :
    (q - coeffMap π.toAddMonoidHom q).natDegree < q.natDegree := by
  have hl := (natDegree_sub_le q (coeffMap π.toAddMonoidHom q)).trans
    (max_le le_rfl (coeffMap_degree _ _))
  apply lt_of_le_of_ne hl
  intro hh
  apply leadingCoeff_ne_zero.mpr h
  rw [← coeff_natDegree,hh,coeff_sub,coeffMap_coeff,hm.coeff_natDegree]
  exact sub_eq_zero.mpr (he 1 K.one_mem).symm

end Ivrii.Formal
