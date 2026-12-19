module
public import TwoTermWeylLawLean.R9Ivrii.AppendixA.ScaleNewton
public import TwoTermWeylLawLean.R9Ivrii.AppendixA.ScaleMax

/-! # A maximal moderate field represents every residue class -/
@[expose] public section
noncomputable section
open Polynomial Filter Set
namespace Ivrii.AppendixA.Diff
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace Scale
variable {s : Scale K} {A : Subfield K} {x y : K}

theorem representative (h : Maximal s.Inside A) (hc : CrossRoot K) (hx : x ∈ s.modr) :
    ∃ y : A, s.Tiny (x-y.val) := by
  classical
  let rel (d : ℕ) := ∃ p : A[X], p.natDegree = d ∧ p ≠ 0 ∧ s.Tiny (aeval x p)
  by_cases he : ∃ d, rel d
  · obtain ⟨p,heq,hp,hpx⟩ := Nat.find_spec he
    have small (q : A[X]) (hq : q.natDegree < p.natDegree) (ht : s.Tiny (aeval x q)) :
        q = 0 := by
      by_contra hn
      exact (Nat.find_min he (heq ▸ hq)) ⟨q,rfl,hn,ht⟩
    have hd : p.natDegree ≠ 0 := by
      intro hz
      have h0 := eq_C_of_natDegree_eq_zero hz
      have he0 : aeval x p = 0 := hpx.eq (by
        rw [h0,aeval_C]
        exact h.1 _ (A.inv_mem (p.coeff 0).2))
      rw [h0,aeval_C] at he0
      exact hp (h0.trans (by rw [show p.coeff 0 = 0 from Subtype.ext he0,map_zero]))
    obtain ⟨y,hy,hpy⟩ := h.1.correct hc hx p hpx (fun hh =>
      (derivative_ne_zero.mpr hd) (small _ (natDegree_derivative_lt hd) hh))
    have hym : y ∈ s.modr := by simpa using s.modr.add_mem hy.mem hx
    have hmem : y ∈ A := by
      apply maximal_adjoin h hym
      intro q hq
      have hv : aeval y (q % p) = aeval y q := by
        rw [EuclideanDomain.mod_eq_sub_mul_div,map_sub,map_mul,hpy,zero_mul,sub_zero]
      have ht := h.1.near hx hy (q % p)
      rw [hv] at ht
      have hr := small (q % p) (natDegree_mod_lt q hd) (by simpa using hq.sub ht)
      rw [← hv,hr,map_zero]
    exact ⟨⟨y,hmem⟩,by simpa using hy.neg⟩
  have hx' : x ∈ A := maximal_adjoin h hx (by
    intro p ht
    by_cases hp : p = 0
    · rw [hp,map_zero]
    exact False.elim (he ⟨_,p,rfl,hp,ht⟩))
  exact ⟨⟨x,hx'⟩,by simp only [sub_self]; exact zero_tiny s⟩

end Scale
end Ivrii.AppendixA.Diff
