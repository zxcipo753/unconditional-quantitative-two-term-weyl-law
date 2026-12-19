module
public import TwoTermWeylLawLean.R9Ivrii.AppendixA.GiantScale

/-! # An ultrapower indexed by increasing truncation orders -/
@[expose] public section
noncomputable section
open Polynomial Filter Set
namespace Ivrii.AppendixA.Diff
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

abbrev NextField (K : Type) := Germ (hyperfilter ℕ : Filter ℕ) K
local notation "ι" => diag K (hyperfilter ℕ)
local notation "τ" => ultra K (hyperfilter ℕ)
namespace Scale
variable (s : Scale K)

def next : Scale (NextField K) where
  b := ι s.b
  big := Germ.const_le s.big

theorem next_tiny (f : ℕ → K) (hf : ∀ n : ℕ, ∀ᶠ m in atTop, |f m| * s.b^n < 1) :
    s.next.Tiny (τ f) := by
  intro z hz
  obtain ⟨n,hn⟩ := hz
  rw [abs_mul]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hn (abs_nonneg _))
  exact Germ.coe_lt.mpr ((hf n).filter_mono Nat.hyperfilter_le_atTop)

theorem next_bound (f : ℕ → K) (h : ∀ m, |f m| ≤ s.b) : τ f ∈ s.next.modr :=
  ⟨1,by rw [pow_one]; exact Germ.coe_le.mpr (Eventually.of_forall h)⟩

theorem next_parameter (n : ℕ) : ¬ s.next.Tiny (ι (s.b⁻¹ ^ n)) := by
  intro ht
  have hb : s.next.b ∈ s.next.modr :=
    ⟨1,by rw [pow_one,abs_of_pos s.next.pos]⟩
  rw [map_pow] at ht
  change s.next.Tiny (s.next.b⁻¹ ^ n) at ht
  have hn := ht _ (s.next.modr.pow_mem hb n)
  rw [← mul_pow,inv_mul_cancel₀ s.next.pos.ne',one_pow,abs_one] at hn
  exact lt_irrefl _ hn

theorem decay {a : K} (ha : |a| ≤ s.b) {m n : ℕ} (h : n+1 < m) :
    |(s.b⁻¹)^m*a| * s.b^n < 1 := by
  rw [abs_mul,abs_of_pos (pow_pos (inv_pos.mpr s.pos) m),inv_pow,mul_assoc,
    inv_mul_lt_one₀ (pow_pos s.pos _)]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ha (pow_nonneg s.pos.le n)) ?_
  rw [← pow_succ']
  exact pow_lt_pow_right₀ (lt_of_lt_of_le (by norm_num) s.big) h

end Scale
end Ivrii.AppendixA.Diff
