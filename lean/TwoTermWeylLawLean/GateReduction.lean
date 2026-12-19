module

public import TwoTermWeylLawLean.AnalyticTubes
public import TwoTermWeylLawLean.SmoothTubes
public import TwoTermWeylLawLean.JetToReturn
public import TwoTermWeylLawLean.JetTwoIndex
public import TwoTermWeylLawLean.JetThreeObstruction
public import TwoTermWeylLawLean.AuxBridge.All
public import TwoTermWeylLawLean.ClampedDimensions
public import TwoTermWeylLawLean.TopForms
public import TwoTermWeylLawLean.BranchExponents
public import TwoTermWeylLawLean.Jets
public import TwoTermWeylLawLean.Maxwell
public import TwoTermWeylLawLean.PacketReduction
public import TwoTermWeylLawLean.Upgrade58.RobinLaw
public import TwoTermWeylLawLean.ClosedLocal
public import TwoTermWeylLawLean.ClosedObservation
public import TwoTermWeylLawLean.SystemCutoffs
public import TwoTermWeylLawLean.StokesReduction

@[expose] public section

open Set MeasureTheory Filter
open scoped Topology ENNReal ContDiff

namespace Weyl

/-- The box exponent search needs no independent termination hypothesis. -/
theorem Jet.terminates_iff_failures {d : ℕ} (hd : 2 ≤ d) :
    Jet.Terminates d ↔ ∀ q, 3 ≤ q → (Jet.failures d q).Nonempty := by
  refine ⟨fun h q hq => (h q (by omega)).1, fun h q hq => ?_⟩
  have hf : (Jet.failures d q).Nonempty := by
    by_cases h3 : 3 ≤ q
    · exact h q h3
    rcases (show q = 1 ∨ q = 2 by omega) with rfl|rfl
    · exact ⟨1,le_rfl,Jet.one_infeasible d 1⟩
    · exact ⟨2,Jet.two_failure hd⟩
  exact ⟨hf,Jet.exponents_nonempty_of_failures hd hq hf⟩

theorem Jet.terminates_iff_four_up {d : ℕ} (hd : 2 ≤ d) :
    Jet.Terminates d ↔ ∀ q, 4 ≤ q → (Jet.failures d q).Nonempty := by
  rw [Jet.terminates_iff_failures hd]
  refine ⟨fun h q hq => h q (by omega), fun h q hq => ?_⟩
  rcases hq.eq_or_lt with rfl | hq
  · exact ⟨3, Jet.three_failure d⟩
  · exact h q hq

theorem analyticD_of_C (hC : TheoremC) {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω) :
    AnalyticD Ω :=
  analyticD_from_geometry hΩ hC (Analytic.analytic_tubes hΩ)

theorem companion_iff_obstruction :
    CompanionJets ↔ ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
      ∀ q, 4 ≤ q → (Jet.failures d q).Nonempty := by
  exact ⟨fun h d Ω ho => (Jet.terminates_iff_four_up ho.1).mp (h d Ω ho),
    fun h d Ω ho => (Jet.terminates_iff_four_up ho.1).mpr (h d Ω ho)⟩

theorem theoremD_of_companion (dynamic : TheoremC) (companion : CompanionJets) : TheoremD := by
  intro dim domain valid
  have jets := companion dim domain valid
  exact ⟨generalD_from_geometry valid dynamic jets (fun _ bounds _ positive _ =>
    Tubes.smooth_tubes valid jets bounds positive), analyticD_of_C dynamic valid⟩

/-- For bounded Robin coefficients only the first power and the closed
cutoff are needed. The smooth pure wall assertions follow from E. -/
def RobinClosed {d : ℕ} (Ω : Set (V d)) : Prop :=
  ∀ σ : V d → ℝ, MemLp σ ⊤ (area Ω) → Spectral Ω ∅ σ fun S =>
    Law Ω (count S.μ .closed 1) (a d) (b d)

theorem scalar_of_local_robin {d : ℕ} {Ω : Set (V d)} (he : LocalE Ω)
    (hr : RobinClosed Ω) : ScalarB Ω := by
  refine ⟨fun w => smooth_scalar_of_local he w contDiff_const, fun σ hσ => ?_⟩
  apply all_powers
  obtain ⟨h,h'⟩ := hr σ hσ
  exact ⟨h,fun S hs c => either_cutoff hs (h' S hs) c⟩

/-- An equivalence of propositions, isolating the remaining inputs to A–E.
The reverse implication uses the actual smooth and analytic tube estimates. -/
theorem five_targets_iff :
    (CompanionJets ∧ TheoremA ∧ TheoremB ∧ TheoremC ∧ TheoremD ∧ TheoremE) ↔
      TheoremC ∧ ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
        (∀ q, 4 ≤ q → (Jet.failures d q).Nonempty) ∧
        LocalE Ω ∧ RobinClosed Ω ∧ HigherB Ω ∧ FormsB Ω ∧ ElasticB Ω ∧ StokesB Ω := by
  constructor
  · rintro ⟨companion,_,hb,hc,_,he⟩
    refine ⟨hc, fun d Ω ho => ?_⟩
    obtain ⟨hs,hr⟩ := hb.1 d Ω ho
    refine ⟨companion_iff_obstruction.mp companion d Ω ho, (he.1 d Ω ho).2, ?_, hr⟩
    intro σ hσ
    obtain ⟨hx,hy⟩ := hs.2 σ hσ
    exact ⟨hx,fun S hS => hy S hS .closed 1 le_rfl⟩
  · rintro ⟨hc,h⟩
    have companion := companion_iff_obstruction.mpr fun d Ω ho => (h d Ω ho).1
    refine ⟨companion, theoremA_of_companion companion, ⟨?_,?_⟩,hc,theoremD_of_companion hc companion,
      (theoremE_iff_local_of_companion companion).mpr
      fun d Ω ho => (h d Ω ho).2.1⟩
    · intro d Ω ho
      obtain ⟨_,he,hr,ht⟩ := h d Ω ho
      exact ⟨scalar_of_local_robin he hr,ht⟩
    · exact maxwell_from_forms fun Ω ho => (h 3 Ω ho).2.2.2.2.1

open Upgrade58.NonlocalRobinTraceNorm

theorem robinClosed_of_local {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    (he : LocalE Ω) : RobinClosed Ω := by
  intro σ hσ
  obtain ⟨T,ht,_,hm⟩ := multiplier hσ
  exact ⟨Boundary.robin_basis hΩ MeasurableSet.empty hσ,fun S hS =>
    full_law hΩ he ht ((multiplier_iff MeasurableSet.empty hm).mpr hS) .closed 1 le_rfl⟩

theorem scalar_of_local {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    (he : LocalE Ω) : ScalarB Ω :=
  scalar_of_local_robin he (robinClosed_of_local hΩ he)

theorem smooth_basis {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ}
    (hΩ : Domain Ω) (hd : Partition Ω D) (hσ : ContDiff ℝ ∞ σ) :
    ∃ S, BasisFor Ω D σ S := by
  have hc := hΩ.2.2.2.1.isCompact_closure.of_isClosed_subset isClosed_frontier
    frontier_subset_closure
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hσ.continuous.continuousOn
  apply Boundary.robin_basis hΩ hd.2.1.measurableSet
  exact memLp_top_of_bound hσ.continuous.aestronglyMeasurable C
    ((Boundary.wall_ae Ω).mono fun y hy => hC y hy)

/-- The remaining local input contains only asymptotic assertions. -/
def LocalEstimates {d : ℕ} (Ω : Set (V d)) : Prop :=
  ∀ D, Partition Ω D → ∀ σ : V d → ℝ, ContDiff ℝ ∞ σ →
    ∀ S, BasisFor Ω D σ S → ∀ c,
      (∀ᵐ x ∂dx Ω, LocalLaw S c x) ∧
      (∀ ψ, ContDiff ℝ ∞ ψ → WeightedLaw Ω D S c ψ)

theorem local_iff_estimates {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω) :
    LocalE Ω ↔ LocalEstimates Ω :=
  ⟨fun h D hd σ hσ => (h D hd σ hσ).2,
    fun h D hd σ hσ => ⟨smooth_basis hΩ hd hσ,h D hd σ hσ⟩⟩

/-- Neither existence of scalar bases nor an independent rough Robin
counting estimate is needed in the remaining local input. -/
theorem five_targets_iff_estimates :
    (CompanionJets ∧ TheoremA ∧ TheoremB ∧ TheoremC ∧ TheoremD ∧ TheoremE) ↔
      TheoremC ∧ ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
        (∀ q, 4 ≤ q → (Jet.failures d q).Nonempty) ∧
        LocalEstimates Ω ∧ HigherB Ω ∧ FormsB Ω ∧ ElasticB Ω ∧ StokesB Ω := by
  rw [five_targets_iff]
  constructor
  · rintro ⟨hc,h⟩
    refine ⟨hc,fun d Ω ho => ?_⟩
    obtain ⟨hj,he,_,hr⟩ := h d Ω ho
    exact ⟨hj,(local_iff_estimates ho).mp he,hr⟩
  · rintro ⟨hc,h⟩
    refine ⟨hc,fun d Ω ho => ?_⟩
    obtain ⟨hj,he,hr⟩ := h d Ω ho
    have hl := (local_iff_estimates ho).mpr he
    exact ⟨hj,hl,robinClosed_of_local ho hl,hr⟩

/-- Closed spectral data require only one choice of basis. All powers,
strict cutoffs, rough scalar Robin coefficients, tangential matrix friction,
Maxwell and the endpoint coclosed degrees follow from these inputs. -/
theorem five_targets_iff_closed :
    (CompanionJets ∧ TheoremA ∧ TheoremB ∧ TheoremC ∧ TheoremD ∧ TheoremE) ↔
      ClosedObservation ∧ ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
        (∀ q, 4 ≤ q → (Jet.failures d q).Nonempty) ∧
        ClosedLocal Ω ∧ HigherB Ω ∧ InteriorForms Ω ∧ ElasticB Ω ∧ Slip.ConstantSlip Ω := by
  rw [five_targets_iff_estimates,theoremC_iff_closed]
  apply and_congr_right
  intro _
  refine forall_congr' fun d => forall_congr' fun Ω => forall_congr' fun hΩ => ?_
  rw [← local_iff_estimates hΩ,local_iff_closed hΩ.2.2.1,
    forms_iff_interior hΩ,Slip.stokes_iff_constant hΩ]

end Weyl
