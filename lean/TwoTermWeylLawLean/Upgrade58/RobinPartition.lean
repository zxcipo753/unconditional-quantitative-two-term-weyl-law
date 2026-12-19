module

public import TwoTermWeylLawLean.Upgrade58.ModeBands

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

def spanWidth (u : ℝ) (j : ℕ) := 2 ^ j * u

theorem span_large {u : ℝ} (hu : 0 < u) (x : ℝ) : ∃ j, x < spanWidth u j := by
  obtain ⟨j,hj⟩ := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
    (eventually_gt_atTop (x / u)) |>.exists
  exact ⟨j,(div_lt_iff₀ hu).mp hj⟩

theorem span_cover {u x : ℝ} (hu : 0 < u) (hx : u ≤ x) :
    ∃ j, spanWidth u j ≤ x ∧ x ≤ 2 * spanWidth u j := by
  have h := span_large hu x
  have hl := Nat.find_spec h
  cases e : Nat.find h with
  | zero => rw [e,spanWidth,pow_zero,one_mul] at hl; exact (hl.not_ge hx).elim
  | succ j =>
    refine ⟨j,le_of_not_gt (Nat.find_min h (show j < Nat.find h by omega)),?_⟩
    rw [e,spanWidth,pow_succ',mul_assoc] at hl
    exact hl.le

def spanRule (k : ℕ) (r u x : ℝ) (n : ℕ) :=
  (n = 1 → x ≤ u) ∧
  (∀ j, j < k → n = j + 2 → spanWidth u j ≤ x ∧ x ≤ 2 * spanWidth u j) ∧
  (∀ j, n = j + k + 2 → spanWidth r j ≤ x ∧ x ≤ 2 * spanWidth r j)

theorem span_index {r u : ℝ} (hr : 0 < r) (hu : 0 < u) {k : ℕ}
    (hk : r < spanWidth u k) (x : ℝ) : ∃ n, n ≠ 0 ∧ spanRule k r u x n := by
  by_cases hl : x ≤ u
  · exact ⟨1,by decide,fun _ => hl,fun j _ he => by omega,fun j he => by omega⟩
  by_cases hh : r ≤ x
  · obtain ⟨j,hj⟩ := span_cover hr hh
    refine ⟨j+k+2,by omega,by omega,fun i hi he => by omega,fun i he => ?_⟩
    rwa [show i = j by omega]
  obtain ⟨j,hj⟩ := span_cover hu (le_of_not_ge hl)
  have hjk : j < k := by
    by_contra! h
    have ht : spanWidth u k ≤ spanWidth u j :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) hu.le
    exact hh ((hk.le.trans ht).trans hj.1)
  refine ⟨j+2,by omega,by omega,fun i _ he => ?_,fun i he => by omega⟩
  rwa [show i = j by omega]

/-- A partition of an arbitrary discrete spectrum. Ties at the threshold
follow the selected cutoff. Every other index is assigned exactly once,
even across the transition between the two geometric progressions. -/
theorem partition_spectrum (hS : Realization Ω D T S) (c : Cut) {r u : ℝ}
    (hr : 0 < r) (hu : 0 < u) :
    ∃ (k : ℕ) (f : ℕ → ℕ), (∀ j, (f ⁻¹' {j}).Finite) ∧ f ⁻¹' {0} = below S c r ∧
      (∀ j, j < k → spanWidth u j ≤ r) ∧
      ∀ i, spanRule k r u (Real.sqrt (S.μ i) - r) (f i) := by
  classical
  let k := Nat.find (span_large hu r)
  have hk : r < spanWidth u k := Nat.find_spec (span_large hu r)
  choose g hg using span_index hr hu hk
  let f := fun i => if i ∈ below S c r then 0 else g (Real.sqrt (S.μ i) - r)
  have he : f ⁻¹' {0} = below S c r := by
    ext i
    change f i = 0 ↔ _
    by_cases h : i ∈ below S c r
    · simp [f,h]
    · simp [f,h,(hg _).1]
  have hs (i) : spanRule k r u (Real.sqrt (S.μ i) - r) (f i) := by
    dsimp only [f]
    split
    · exact ⟨by omega,fun j _ h => by omega,fun j h => by omega⟩
    · exact (hg _).2
  refine ⟨k,f,?_,he,fun j hj => le_of_not_gt (Nat.find_min (span_large hu r) hj),hs⟩
  have sub (n : ℕ) (b : ℝ) (hb : ∀ i, f i = n → Real.sqrt (S.μ i) - r ≤ b) :
      (f ⁻¹' {n}).Finite := by
    refine (hS.finite .closed (r+b)).subset ?_
    intro i hi
    change S.μ i ≤ (r+b)^2
    have hi' := hb i hi
    by_cases h : 0 ≤ S.μ i
    · exact (Real.sq_sqrt h).ge.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2)
    · exact (le_of_not_ge h).trans (sq_nonneg _)
  rintro (_|_|j)
  · rw [he]; exact hS.finite c r
  · exact sub 1 u fun i hi => (hs i).1 hi
  · by_cases hj : j < k
    · exact sub _ (2 * spanWidth u j) fun i hi => ((hs i).2.1 j hj hi).2
    · exact sub _ (2 * spanWidth r (j-k)) fun i hi =>
        ((hs i).2.2 (j-k) (by omega)).2

end Weyl.Upgrade58.NonlocalRobinTraceNorm
