module
public import TwoTermWeylLawLean.R9Ivrii.AppendixA.ScaleTaylor

/-! # An intermediate value argument correcting a simple approximate root -/
@[expose] public section
noncomputable section
open Polynomial Filter Set
namespace Ivrii.AppendixA.Diff
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace Scale
variable {s : Scale K} {A : Subfield K} {x y : K}

theorem Inside.correct (hA : s.Inside A) (h : CrossRoot K) (hx : x ∈ s.modr) (p : A[X])
    (hp : s.Tiny (aeval x p)) (hd : ¬ s.Tiny (aeval x (derivative p))) :
    ∃ y, s.Tiny (y-x) ∧ aeval y p = 0 := by
  let a := aeval x p
  let b := aeval x (derivative p)
  by_cases ha : a = 0
  · exact ⟨x,by rw [sub_self]; exact zero_tiny s,ha⟩
  have hb : b ≠ 0 := fun he => hd (by change s.Tiny b; rw [he]; exact zero_tiny s)
  let u := (-2 : K)*b⁻¹
  have hu : u ∈ s.modr :=
    s.modr.mul_mem (s.modr.neg_mem (by rw [one_add_one_eq_two.symm]; exact s.modr.add_mem s.modr.one_mem s.modr.one_mem)) (inv_mem hd)
  have ht : s.Tiny (a*u) := hp.mul hu
  obtain ⟨r,hr,he⟩ := hA.expand hx ht.mem p
  have hn : a*u^2*r < 1 := lt_of_le_of_lt (le_abs_self _) (((hp.mul (s.modr.pow_mem hu 2)).mul hr).small)
  have he' : aeval (x+a*u) p = a * (a*u^2*r-1) := by
    rw [he]
    change a + a*u*b + (a*u)^2*r = _
    have h1 : u*b = -2 := by rw [show u = -2*b⁻¹ from rfl,mul_assoc,inv_mul_cancel₀ hb,mul_one]
    rw [mul_assoc a u b,h1]
    ring
  have hc : aeval x p * aeval (x+a*u) p < 0 := by
    rw [he',← mul_assoc]
    exact mul_neg_of_pos_of_neg (mul_self_pos.mpr ha) (sub_neg.mpr hn)
  have hm (z : K) : (p.map (algebraMap A K)).eval z = aeval z p := by rw [eval_map,aeval_def]
  obtain ⟨y,hy,hz⟩ := h (p.map (algebraMap A K)) x (x+a*u) (by rw [hm,hm]; exact hc)
  rw [add_sub_cancel_left] at hy
  exact ⟨y,ht.dom hy,(hm y).symm.trans hz⟩

end Scale
end Ivrii.AppendixA.Diff
