module
public import TwoTermWeylLawLean.R9Ivrii.AppendixA.RealizeSeries

/-! # Moderate growth and negligible elements at a large scale -/
@[expose] public section
noncomputable section
open Polynomial Filter Set
namespace Ivrii.AppendixA.Diff
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

structure Scale (K : Type) [Field K] [LinearOrder K] where
  b : K
  big : 2 ≤ b

namespace Scale
variable (s : Scale K) {x y : K}

theorem one_le : 1 ≤ s.b := le_trans (by norm_num) s.big
theorem pos : 0 < s.b := zero_lt_one.trans_le s.one_le

def modr : Subring K where
  carrier := {x | ∃ n : ℕ, |x| ≤ s.b ^ n}
  one_mem' := ⟨0,by simp⟩
  zero_mem' := ⟨0,by simp⟩
  neg_mem' := by rintro x ⟨n,h⟩; exact ⟨n,by rwa [abs_neg]⟩
  mul_mem' := by
    rintro x y ⟨n,h⟩ ⟨m,g⟩
    exact ⟨n+m,by rw [abs_mul,pow_add]; exact mul_le_mul h g (abs_nonneg _) (pow_nonneg s.pos.le _)⟩
  add_mem' := by
    rintro x y ⟨n,h⟩ ⟨m,g⟩
    have h1 := h.trans (pow_le_pow_right₀ s.one_le (le_max_left n m))
    have h2 := g.trans (pow_le_pow_right₀ s.one_le (le_max_right n m))
    refine ⟨max n m + 1,(abs_add_le ..).trans ((add_le_add h1 h2).trans ?_)⟩
    rw [← two_mul,pow_succ']
    exact mul_le_mul_of_nonneg_right s.big (pow_nonneg s.pos.le _)

def Tiny (x : K) : Prop := ∀ z ∈ s.modr, |x*z| < 1

variable {s}

theorem bound (hy : y ∈ s.modr) (h : |x| ≤ |y|) : x ∈ s.modr := by
  obtain ⟨n,hn⟩ := hy
  exact ⟨n,h.trans hn⟩

theorem Tiny.small (h : s.Tiny x) : |x| < 1 := by simpa using h 1 s.modr.one_mem

theorem Tiny.mem (h : s.Tiny x) : x ∈ s.modr := ⟨0,by simpa using h.small.le⟩

theorem Tiny.mul (h : s.Tiny x) (g : y ∈ s.modr) : s.Tiny (x*y) :=
  fun z hz => by rw [mul_assoc]; exact h _ (s.modr.mul_mem g hz)

theorem Tiny.neg (h : s.Tiny x) : s.Tiny (-x) :=
  fun z hz => by rw [neg_mul,abs_neg]; exact h _ hz

theorem Tiny.add (h : s.Tiny x) (g : s.Tiny y) : s.Tiny (x+y) := by
  intro z hz
  have h1 := h _ (s.modr.add_mem hz hz)
  have h2 := g _ (s.modr.add_mem hz hz)
  rw [← two_mul,mul_left_comm,abs_mul,abs_of_pos zero_lt_two] at h1 h2
  rw [add_mul]
  exact (abs_add_le ..).trans_lt (by linarith)

theorem Tiny.sub (h : s.Tiny x) (g : s.Tiny y) : s.Tiny (x-y) := by
  rw [sub_eq_add_neg]; exact h.add g.neg

theorem Tiny.dom (h : s.Tiny y) (g : |x| ≤ |y|) : s.Tiny x := by
  intro z hz
  exact lt_of_le_of_lt (by rw [abs_mul,abs_mul]; exact mul_le_mul_of_nonneg_right g (abs_nonneg z))
    (h _ hz)

theorem zero_tiny (s : Scale K) : s.Tiny 0 := fun z _ => by simp

theorem Tiny.eq (h : s.Tiny x) (g : x⁻¹ ∈ s.modr) : x = 0 := by
  by_contra hn
  simpa [hn] using h _ g

theorem inv_mem (h : ¬ s.Tiny x) : x⁻¹ ∈ s.modr := by
  unfold Tiny at h
  push Not at h
  obtain ⟨z,hz,he⟩ := h
  by_cases hx : x = 0
  · simp [hx]
  apply bound hz
  rw [abs_inv,inv_le_iff_one_le_mul₀ (abs_pos.mpr hx)]
  rwa [abs_mul,mul_comm] at he

end Scale
end Ivrii.AppendixA.Diff
