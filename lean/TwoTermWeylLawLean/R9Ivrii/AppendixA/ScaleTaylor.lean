module
public import TwoTermWeylLawLean.R9Ivrii.AppendixA.ScaleRing

/-! # First-order Taylor expansion with a moderate remainder -/
@[expose] public section
noncomputable section
open Polynomial Filter Set
namespace Ivrii.AppendixA.Diff
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def CrossRoot (K : Type) [Field K] [LinearOrder K] : Prop :=
  ∀ (p : K[X]) (x y : K), p.eval x * p.eval y < 0 →
    ∃ z, |z-x| ≤ |y-x| ∧ p.eval z = 0

namespace Scale
variable {s : Scale K} {A : Subfield K} {x y : K}

def Inside (s : Scale K) (A : Subfield K) := ∀ u ∈ A, u ∈ s.modr

theorem Inside.eval (hA : s.Inside A) (hx : x ∈ s.modr) (p : A[X]) :
    aeval x p ∈ s.modr := by
  induction p using Polynomial.induction_on with
  | C c => rw [aeval_C]; exact hA _ c.2
  | add f g hf hg => rw [map_add]; exact s.modr.add_mem hf hg
  | monomial n c ih =>
    rw [pow_succ,← mul_assoc,map_mul,aeval_X]
    exact s.modr.mul_mem ih hx

theorem Inside.expand (hA : s.Inside A) (hx : x ∈ s.modr) (hy : y ∈ s.modr) (p : A[X]) :
    ∃ r ∈ s.modr, aeval (x+y) p = aeval x p + y * aeval x (derivative p) + y^2*r := by
  induction p using Polynomial.induction_on with
  | C c => exact ⟨0,s.modr.zero_mem,by simp⟩
  | add f g hf hg =>
    obtain ⟨r,hr,he⟩ := hf
    obtain ⟨t,ht,hf⟩ := hg
    refine ⟨_,s.modr.add_mem hr ht,?_⟩
    simp only [map_add,he,hf]
    ring
  | monomial n c ih =>
    obtain ⟨r,hr,he⟩ := ih
    refine ⟨_,s.modr.add_mem (hA.eval hx (derivative (C c * X^n)))
      (s.modr.mul_mem hr (s.modr.add_mem hx hy)),?_⟩
    rw [pow_succ,← mul_assoc,derivative_mul,derivative_X,mul_one]
    simp only [map_mul,aeval_X,map_add] at he ⊢
    rw [he]
    ring

theorem Inside.near (hA : s.Inside A) (hx : x ∈ s.modr) (hy : s.Tiny (y-x)) (p : A[X]) :
    s.Tiny (aeval y p - aeval x p) := by
  obtain ⟨r,hr,he⟩ := hA.expand hx hy.mem p
  rw [add_sub_cancel] at he
  rw [he,add_assoc,add_sub_cancel_left,sq]
  exact (hy.mul (hA.eval hx _)).add ((hy.mul hy.mem).mul hr)

end Scale
end Ivrii.AppendixA.Diff
