module
public import TwoTermWeylLawLean.R9Ivrii.AppendixA.ScaleResidue

/-! # Removing negligible errors from approximate ring maps -/
@[expose] public section
noncomputable section
open Polynomial Filter Set
namespace Ivrii.AppendixA.Diff
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace Scale
variable {s : Scale K} {A : Subfield K} {x y : K}

theorem Inside.unique (h : s.Inside A) {a b : K} (ha : a ∈ A) (hb : b ∈ A)
    (h1 : s.Tiny (x-a)) (h2 : s.Tiny (x-b)) : a = b := by
  have hs : s.Tiny (a-b) := by simpa using h2.sub h1
  exact sub_eq_zero.mp (hs.eq (h _ (A.inv_mem (A.sub_mem ha hb))))

theorem exact_map (h : s.Inside A) (hc : CrossRoot K) {S : Type} [CommRing S]
    (f : S → K) (hf : ∀ x, f x ∈ s.modr)
    (h1 : f 1 = 1) (ha : ∀ x y, f (x+y) = f x + f y)
    (hm : ∀ x y, s.Tiny (f (x*y) - f x * f y))
    (hn : ∀ x, s.Tiny (f x) → x = 0) :
    ∃ φ : S →+* K, Function.Injective φ := by
  obtain ⟨B,hB⟩ := maximal_inside h
  choose g hg using fun x => representative hB hc (hf x)
  let u : S → K := fun x => g x
  have hu (x) : u x ∈ B := (g x).2
  have h0 : f 0 = 0 := by simpa using (ha 0 0).symm
  have hb (x : S) : s.Tiny (f x - u x) := hg x
  let φ : S →+* K :=
    { toFun := u
      map_zero' := hB.1.unique (hu 0) B.zero_mem (hb 0) (by rw [h0,sub_self]; exact zero_tiny s)
      map_one' := hB.1.unique (hu 1) B.one_mem (hb 1) (by rw [h1,sub_self]; exact zero_tiny s)
      map_add' := by
        intro x y
        apply hB.1.unique (hu _) (B.add_mem (hu x) (hu y)) (hb _)
        rw [ha,add_sub_add_comm]
        exact (hb x).add (hb y)
      map_mul' := by
        intro x y
        apply hB.1.unique (hu _) (B.mul_mem (hu x) (hu y)) (hb _)
        have he := ((hm x y).add ((hb x).mul (hf y))).add ((hb y).mul (hB.1 _ (hu x)))
        convert he using 1
        ring }
  refine ⟨φ,(injective_iff_map_eq_zero φ).mpr ?_⟩
  intro x hx
  have ht := hb x
  change u x = 0 at hx
  rw [hx,sub_zero] at ht
  exact hn x ht

end Scale
end Ivrii.AppendixA.Diff
