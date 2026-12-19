module
public import TwoTermWeylLawLean.R9Ivrii.SixLight

/-! # An additive obstruction to recovering a square root

Two fields can jointly contain a square root without either containing it.
For a sum of two elements, two sign changes would translate an algebraic
element through infinitely many roots of its polynomial. -/
public section
noncomputable section
namespace Ivrii.Formal
open Polynomial
variable {L : Type} [Field L] {K A B : Subfield L} {z a b : L}

theorem reflect_root (hle : K ≤ A) (hz : z ^ 2 ∈ A) (hne : z ∉ A)
    (ha : a ∈ A) (hb : b ∈ A) (p : Polynomial K)
    (h : aeval (a + b*z) p = 0) : aeval (a - b*z) p = 0 := by
  have pair (f : Polynomial K) : ∃ u ∈ A, ∃ v ∈ A,
      aeval (a + b*z) f = u + v*z ∧ aeval (a - b*z) f = u - v*z := by
    induction f using Polynomial.induction_on with
    | C c => exact ⟨c.val,hle c.property,0,A.zero_mem,by simp; rfl,by simp; rfl⟩
    | add f g hf hg =>
      obtain ⟨u,hu,v,hv,h₁,h₂⟩ := hf
      obtain ⟨r,hr,s,hs,h₃,h₄⟩ := hg
      exact ⟨_,A.add_mem hu hr,_,A.add_mem hv hs,by rw [map_add,h₁,h₃]; ring,
        by rw [map_add,h₂,h₄]; ring⟩
    | monomial n c ih =>
      obtain ⟨u,hu,v,hv,h₁,h₂⟩ := ih
      rw [pow_succ,← mul_assoc]
      refine ⟨_,A.add_mem (A.mul_mem hu ha) (A.mul_mem (A.mul_mem hv hb) hz),
        _,A.add_mem (A.mul_mem hu hb) (A.mul_mem hv ha),?_,?_⟩
      · rw [map_mul,h₁,aeval_X]; ring
      · rw [map_mul,h₂,aeval_X]; ring
  obtain ⟨u,hu,v,hv,h₁,h₂⟩ := pair p
  rw [h₁] at h
  have hv0 : v = 0 := by
    by_contra hne'
    apply hne
    rw [show z = -u / v by rw [eq_div_iff hne',mul_comm]; exact eq_neg_of_add_eq_zero_right h]
    exact A.div_mem (A.neg_mem hu) hv
  rw [h₂,hv0,zero_mul,sub_zero]
  simpa [hv0] using h

theorem no_additive_square [CharZero L] (hA : K ≤ A) (hB : K ≤ B)
    (hz : z ^ 2 ∈ K) (hza : z ∉ A) (hzb : z ∉ B)
    (ha : a ∈ A) (hb : b ∈ B) (halg : IsAlgebraic K a) : a + b ≠ z := by
  classical
  intro he
  obtain ⟨p,hp,hr⟩ := halg
  have hz0 : z ≠ 0 := fun h => hza (h.symm ▸ A.zero_mem)
  let f := fun i : ℕ => a + (i : L) * (2*z)
  have hnat (H : Subfield L) (i : ℕ) : (i : L) ∈ H := by
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.cast_succ]; exact H.add_mem ih H.one_mem
  have htwo (H : Subfield L) : (2 : L) ∈ H := by simp
  have hroots (i : ℕ) : aeval (f i) p = 0 := by
    induction i with
    | zero => simpa [f] using hr
    | succ i ih =>
      rw [show f i = -b + (1 + (i : L)*2)*z by unfold f; rw [← he]; ring] at ih
      have hh' := reflect_root hB (hB hz) hzb (B.neg_mem hb)
        (B.add_mem B.one_mem (B.mul_mem (hnat B i) (htwo B))) p ih
      have ht : aeval (a - (((i : L)+1)*2)*z) p = 0 := by
        rwa [show -b - (1 + (i : L)*2)*z = a - (((i : L)+1)*2)*z by rw [← he]; ring] at hh'
      have hh'' := reflect_root hA (hA hz) hza ha (A.neg_mem
        (A.mul_mem (A.add_mem (hnat A i) A.one_mem) (htwo A))) p
        (by rw [neg_mul,← sub_eq_add_neg]; exact ht)
      rw [show f (i+1) = a - -(((i : L)+1)*2)*z by unfold f; push_cast; ring]
      exact hh''
  have inj : Function.Injective f := by
    intro i j hij
    exact Nat.cast_injective (R := L) (mul_right_cancel₀ (mul_ne_zero two_ne_zero hz0)
      (add_left_cancel hij))
  apply (Set.infinite_range_of_injective inj).not_finite
  apply (p.aroots L).toFinset.finite_toSet.subset
  rintro _ ⟨i,rfl⟩
  exact Multiset.mem_toFinset.mpr (mem_aroots.mpr ⟨hp,hroots i⟩)

end Ivrii.Formal
