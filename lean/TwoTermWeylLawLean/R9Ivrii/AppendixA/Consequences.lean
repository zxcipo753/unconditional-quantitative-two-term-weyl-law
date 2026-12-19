module

public import TwoTermWeylLawLean.R9Ivrii.AppendixA.ShortBounds
public import TwoTermWeylLawLean.R9Ivrii.AppendixA.Realization
public import TwoTermWeylLawLean.R9Ivrii.Dynamical.TheoremAFromB

/-! # Sharpness witnesses, their iterates, and the uniform order criterion -/

public section
open scoped ContDiff
namespace Ivrii.AppendixA

variable {d q k N j : ℕ} {Ω : Set (E d)} {z : State d}

theorem exactOrder_le_bound (hΩ : Domain ∞ Ω) (hz : z ∈ fixed Ω q)
    (he : ExactOrder Ω q z k) (hb : Bounds d q N ∞) : k ≤ N := by
  obtain ⟨l, hl, hd⟩ := hb Ω hΩ z hz
  exact (he.2 hd).trans hl

/-- A sharp example whose linear return is the identity gives a lower bound
at every positive multiple of the period. -/
theorem iterate_lower_bound (hd : 2 ≤ d) (hΩ : Domain ∞ Ω) (hz : z ∈ fixed Ω q)
    (he : ExactOrder Ω q z k) (hk : 2 ≤ k) (hj : 0 < j)
    (hb : Bounds d (q * j) N ∞) : k ≤ N :=
  exactOrder_le_bound hΩ (fixed_mul hz)
    (exactOrder_mul_of_two_le hd hΩ hz hk hj he) hb

theorem triangle_iterate_lower_bound (hd : 2 ≤ d) (hj : 0 < j)
    (hb : Bounds d (3 * j) N ∞) : 2 ≤ N := by
  obtain ⟨Ω, hΩ, z, hz, he⟩ := Ivrii.sharp_three hd
  exact iterate_lower_bound hd hΩ hz he le_rfl hj hb

theorem doubleOrder_ge_three (d : ℕ) : 3 ≤ doubleOrder d := by
  unfold doubleOrder
  split_ifs <;> decide

/-- The second conclusion of DoubleReturns needs only the extremal example. -/
theorem double_iterate_lower_bound (hd : 2 ≤ d) (hΩ : Domain ∞ Ω) (hz : z ∈ fixed Ω 2)
    (he : ExactOrder Ω 4 z (doubleOrder d)) (hj : 0 < j)
    (hb : Bounds d (4 * j) N ∞) : doubleOrder d ≤ N := by
  have hz4 : z ∈ fixed Ω 4 := fixed_mul (j := 2) hz
  exact iterate_lower_bound hd hΩ hz4 he ((by decide : 2 ≤ 3).trans (doubleOrder_ge_three d)) hj hb

theorem doubleReturns_iff_extrema :
    DoubleReturns ↔ ∀ d : ℕ, 2 ≤ d →
      IsGreatest {k | ∃ Ω : Set (E d), Domain ∞ Ω ∧
        ∃ z ∈ fixed Ω 2, ExactOrder Ω 4 z k} (doubleOrder d) := by
  refine ⟨fun h d hd => (h d hd).1, fun h d hd => ⟨h d hd, ?_⟩⟩
  obtain ⟨Ω, hΩ, z, hz, he⟩ := (h d hd).1
  exact fun _ hj _ ho => double_iterate_lower_bound hd hΩ hz he hj ho.1.2

/-- For a four-periodic state the only possible shorter least period is two. -/
theorem shortReturns_iff_four :
    ShortReturns ↔ ∃ Ω : Set (E 2), Domain ∞ Ω ∧
      ∃ z ∈ fixed Ω 4, z ∉ fixed Ω 2 ∧ ExactOrder Ω 4 z 3 := by
  constructor
  · rintro ⟨_, Ω, hΩ, z, hz, hp, he⟩
    exact ⟨Ω, hΩ, z, hz, hp 2 (by decide) (by decide), he⟩
  rintro ⟨Ω, hΩ, z, hz, h2, he⟩
  refine ⟨fun _ hd => Ivrii.short_optimal hd, Ω, hΩ, z, hz, ?_, he⟩
  intro q hq hq4 hfix
  have h1 : z ∉ fixed Ω 1 := by rw [fixed_one_empty]; exact Set.notMem_empty _
  rcases (show q = 1 ∨ q = 2 ∨ q = 3 by omega) with rfl | rfl | rfl
  · exact h1 hfix
  · exact h2 hfix
  · apply h1
    refine ⟨⟨hz.1.1, fun i hi => hz.1.2 i (by omega)⟩, ?_⟩
    have h4 := hz.2
    rw [show 4 = Nat.succ 3 from rfl, Function.iterate_succ_apply', hfix.2] at h4
    exact h4

/-- A positive finite-regularity bound is optimal precisely when it is one
or has a smooth witness of that exact order. -/
theorem optimal_iff_witness (hN : 0 < N) (hb : Bounds d q N (↑(N + 1))) :
    Optimal d q N ↔ N = 1 ∨ ∃ Ω : Set (E d), Domain ∞ Ω ∧
      ∃ z ∈ fixed Ω q, ExactOrder Ω q z N := by
  have hs : Bounds d q N ∞ := fun Ω hΩ => hb Ω (domain_mono hΩ (by simp))
  constructor
  · intro ho
    by_cases h : N = 1
    · exact Or.inl h
    right
    have hfail : ¬ Bounds d q (N - 1) ∞ := fun b =>
      (show ¬ N ≤ N - 1 by omega) (ho.2 ⟨by omega, b⟩)
    unfold Bounds at hfail
    push Not at hfail
    obtain ⟨Ω, hΩ, z, hz, hn⟩ := hfail
    obtain ⟨l, hl, he⟩ := hs Ω hΩ z hz
    have hmin : ∀ t, Detected Ω q z t → N ≤ t := by
      intro t ht
      by_contra hlt
      exact hn t (by omega) ht
    obtain rfl := le_antisymm hl (hmin l he)
    exact ⟨Ω, hΩ, z, hz, he, fun t ht => hmin t ht⟩
  · intro h
    refine ⟨⟨hN, hs⟩, ?_⟩
    intro t ht
    rcases h with rfl | ⟨Ω, hΩ, z, hz, he⟩
    · exact ht.1
    · exact exactOrder_le_bound hΩ hz he ht.2

theorem uniformFiniteOrder_iff_witnesses :
    UniformFiniteOrder ↔ ∃ N : ℕ → ℕ → ℕ, Computable₂ N ∧
      ∀ d : ℕ, 2 ≤ d → ∀ q : ℕ, 0 < q →
        0 < N d q ∧ Bounds d q (N d q) (↑(N d q + 1)) ∧
        (N d q = 1 ∨ ∃ Ω : Set (E d), Domain ∞ Ω ∧
          ∃ z ∈ fixed Ω q, ExactOrder Ω q z (N d q)) := by
  constructor
  · rintro ⟨N, hN, hall⟩
    refine ⟨N, hN, fun d hd q hq => ?_⟩
    obtain ⟨ho, hb, _⟩ := hall d hd q hq
    exact ⟨ho.1.1, hb, (optimal_iff_witness ho.1.1 hb).mp ho⟩
  · rintro ⟨N, hN, hall⟩
    refine ⟨N, hN, fun d hd q hq => ?_⟩
    obtain ⟨hp, hb, he⟩ := hall d hd q hq
    exact ⟨(optimal_iff_witness hp hb).mpr he, hb,
      fun Ω hΩ => sectionMeasure_fixed_eq_zero (hb Ω hΩ)⟩

theorem theoremA_of_uniformFiniteOrder (h : UniformFiniteOrder) : TheoremA := by
  obtain ⟨N, _, hall⟩ := h
  apply theoremA_iff_detection.mpr
  intro d hd Ω hΩ q hq z hz
  obtain ⟨k, _, hk⟩ := (hall d hd q (by omega)).1.1.2 Ω hΩ z hz
  exact ⟨k, hk⟩

end Ivrii.AppendixA
