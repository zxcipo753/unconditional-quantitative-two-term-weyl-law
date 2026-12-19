module

public import TwoTermWeylLawLean.TrialEdges
public import TwoTermWeylLawLean.TrialNormals

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Jet

open Variation

variable {d k j : ℕ}

variable {Ω : Set (V d)} {x : Logbook d} {q : ℕ} {C : Slice d}

theorem Cycle.germs (h : Cycle Ω q x) (hΩ : Domain Ω) (hc : SliceAt x.1 C)
    (hf : Flat Ω q j x) : Germs q j (realization Ω x C) :=
  ⟨hc.angle.contDiffAt,hc.base.contDiffAt,h.at_vel hΩ hc,
    fun i hi => h.at_pos hΩ hc i (hi.2.trans (Nat.le_succ q)),
    fun i hi => h.at_len hΩ hc i hi.2,fun i hi => h.unit hΩ hc i hi j,
    h.close hΩ hc hf,hc.slope_eq Ω,hc.line_eq Ω,hc.rear Ω,hc.bij,
    h.edges hΩ hc hf,h.normal hΩ hc,h.positive hΩ hc,h.turns hΩ hc⟩

theorem trial_of_flat (hΩ : Domain Ω) (hq : 1 ≤ q) (hj : 2 ≤ j)
    (hx : x ∈ periodicRecords Ω q) (hf : Flat Ω q j x) : feasible d q j := by
  have h := recorded_cycle hΩ hx
  obtain ⟨C,hC⟩ := slice_exists (le_trans (by decide) hΩ.1) x.1 h.hist.1
  exact ((h.germs hΩ hC hf).valid hq hj).feasible hq (by omega)

/-- A single failing polynomial order bounds the order of each actual
return, uniformly in the domain. The maximum with two is used only for
the rank deduction from the differentiated normal equations. -/
theorem return_order_bound (hΩ : Domain Ω) (hq : 1 ≤ q) (hj : j ∈ failures d q)
    (hx : x ∈ periodicRecords Ω q) :
    ∃ n ∈ Icc 1 (max 2 j), iteratedFDeriv ℝ n (sectionDefect Ω q x) x.1 ≠ 0 := by
  by_contra! h
  have ht := trial_of_flat hΩ hq (le_max_left 2 j) hx h
  exact hj.2 (ht.lower hq hj.1 (le_max_right _ _))

theorem nonflat_of_failure (hΩ : Domain Ω) (hq : 1 ≤ q) (hj : (failures d q).Nonempty) :
    Nonflat Ω q := by
  intro x hx
  obtain ⟨n,hn,he⟩ := return_order_bound hΩ hq (Nat.sInf_mem hj) hx
  exact ⟨n,hn.1,he⟩

end Jet

/-- The finite-order input for periods starting at four alone suffices
for both generalized periodic nullity and the ordinary completeness
statement. No estimate on boxes or sublevel volumes is needed. -/
theorem theoremA_of_jet_failures
    (h : ∀ (d q : ℕ), 2 ≤ d → 4 ≤ q → (Jet.failures d q).Nonempty) :
    TheoremA := by
  apply theoremA_iff_four_up.mpr
  intro d Ω hΩ L q hq
  exact Variation.section_null hΩ (Jet.nonflat_of_failure hΩ (by omega) (h d q hΩ.1 hq)) L

theorem theoremA_of_termination (h : ∀ d, 2 ≤ d → Jet.Terminates d) : TheoremA :=
  theoremA_of_jet_failures fun d q hd hq => (h d hd q (by omega)).1

def CompanionJets : Prop :=
  ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω → Jet.Terminates d

theorem theoremA_of_companion (h : CompanionJets) : TheoremA := by
  apply theoremA_iff_four_up.mpr
  intro d Ω hΩ L q hq
  have ht := h d Ω hΩ q (by omega)
  exact Variation.section_null hΩ (Jet.nonflat_of_failure hΩ (by omega) ht.1) L

theorem theoremE_iff_local_of_companion (h : CompanionJets) :
    TheoremE ↔ ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω → LocalE Ω :=
  theoremE_iff_local_of_A (theoremA_of_companion h)

end Weyl
