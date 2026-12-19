module
public import TwoTermWeylLawLean.R9ShortReturns
public import TwoTermWeylLawLean.R9AllCuts
public import TwoTermWeylLawLean.R8Gate
public import TwoTermWeylLawLean.R9ReturnRate
public import TwoTermWeylLawLean.R9Tests
public import TwoTermWeylLawLean.R9Count
public import TwoTermWeylLawLean.R9OperatorStrip

@[expose] public section
noncomputable section
open Set
namespace Weyl
open Packets Jet.Bridge

theorem jet_tail {d : ℕ} (hd : 2 ≤ d) :
    (∀ q, 4 ≤ q → (Jet.failures d q).Nonempty) ↔
    (∀ q, 9 ≤ q → (Jet.failures d q).Nonempty) := by
  refine ⟨fun h q hq => h q (by omega),fun h q hq => ?_⟩
  rcases le_or_gt 9 q with hh|hh
  · exact h q hh
  exact through_eight hd (by omega) (by omega)

theorem five_targets_iff_copies {δ : ℝ} (hδ : 0 < δ) (τ : ℝ) :
    (CompanionJets ∧ TheoremA ∧ TheoremB ∧ TheoremC ∧ TheoremD ∧ TheoremE) ↔
      ReflectedGrid ∧ ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
        (∀ q, 9 ≤ q → (Jet.failures d q).Nonempty) ∧ Phase.ScalarTests Ω δ τ := by
  rw [five_targets_iff_phase hδ τ]
  exact and_congr_right fun _ => forall_congr' fun d => forall_congr' fun Ω =>
    forall_congr' fun hΩ => and_congr (jet_tail hΩ.1) (Phase.scalar_tests hΩ hδ τ).symm

theorem theoremA_iff_nine : TheoremA ↔ ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
    ∀ L q : ℕ, 9 ≤ q → liouville Ω (nearSection Ω L 0 q) = 0 := by
  rw [theoremA_iff_four_up]
  refine ⟨fun h d Ω hΩ L q hq => h d Ω hΩ L q (by omega),fun h d Ω hΩ L q hq => ?_⟩
  rcases le_or_gt 9 q with hh|hh
  · exact h d Ω hΩ L q hh
  exact Tubes.eight_null hΩ (by omega) (by omega) _

/-- A geometric sufficient condition, with arbitrary end motion after reduction. -/
theorem five_targets_of_core_exclusion {δ τ : ℝ} (hδ : 0 < δ) (hg : ReflectedGrid)
    (hc : ∀ n j : ℕ, 1 ≤ n → 9 ≤ j → ∀ P g, ¬ Core n j P g)
    (hs : ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω → Phase.ScalarTests Ω δ τ) :
    TheoremA ∧ TheoremB ∧ TheoremC ∧ TheoremD ∧ TheoremE := by
  refine ((five_targets_iff_copies hδ τ).mpr ⟨hg,fun d Ω hΩ => ⟨?_,hs d Ω hΩ⟩⟩).2
  intro q hq
  have hd := hΩ.1
  cases d with
  | zero => omega
  | succ n =>
    by_contra hf
    obtain ⟨j,_,P,g,hh⟩ := core_of_unbounded (n:=n) (by omega) (by omega) hf
    exact hc n j (by omega) hh.length P g hh

/-- In the original positive word one must meet the cut restrictions simultaneously.
Eliminating just this paired obstruction would settle the jet side of the gate. -/
theorem jet_tail_of_challenges {d : ℕ} (hd : 2 ≤ d)
    (hc : ∀ q, 7 ≤ q → ¬ Challenge (d-1) q) :
    ∀ q, 9 ≤ q → (Jet.failures d q).Nonempty := by
  intro q hq
  cases d with
  | zero => omega
  | succ n =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    by_contra hf
    exact hc k (by omega) (challenge_of_unbounded (by omega) hf)

theorem theoremA_of_challenges
    (hc : ∀ n q, 1 ≤ n → 7 ≤ q → ¬ Challenge n q) : TheoremA := by
  apply theoremA_of_jet_failures
  intro d q hd
  exact (jet_tail hd).mpr (jet_tail_of_challenges hd fun k => hc _ k (by omega)) q

theorem five_targets_of_challenges {δ τ : ℝ} (hδ : 0 < δ) (hg : ReflectedGrid)
    (hc : ∀ n q, 1 ≤ n → 7 ≤ q → ¬ Challenge n q)
    (hs : ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω → Phase.ScalarTests Ω δ τ) :
    TheoremA ∧ TheoremB ∧ TheoremC ∧ TheoremD ∧ TheoremE := by
  refine ((five_targets_iff_copies hδ τ).mpr ⟨hg,fun d Ω hΩ => ⟨?_,hs d Ω hΩ⟩⟩).2
  have hd := hΩ.1
  exact jet_tail_of_challenges hd fun k => hc _ k (by omega)

end Weyl
