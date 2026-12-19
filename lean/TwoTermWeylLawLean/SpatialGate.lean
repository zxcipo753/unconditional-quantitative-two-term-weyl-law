module
public import TwoTermWeylLawLean.EstimateGate
public import TwoTermWeylLawLean.Upgrade58.CountableMaximal
@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl
variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d}

open Upgrade58 Upgrade58.NonlocalRobinTraceNorm

/-- One common defining polynomial per domain, with integer size tests.
For a fixed compact set and B, only rational trial frequencies and rational
follow times enter the remaining spectral estimate. -/
def SpatialTests (Ω : Set (V d)) : Prop :=
  ∃ G : MvPolynomial (Fin d) ℝ, (∀ y ∈ frontier Ω, wallValue G y = 0) ∧
    IntegerBoxes Ω G false ∧ WeakLoss Ω G ∧
    ∀ D, Partition Ω D → ∀ σ : V d → ℝ, ContDiff ℝ ∞ σ →
      ∃ S, BasisFor Ω D σ S ∧ ∀ K : Set (V d), IsCompact K → K ⊆ Ω →
        ∀ B : ℝ, 1 ≤ B → ∃ s : ℝ, 0 < s ∧ RationalRows Ω S K B s

theorem SpatialTests.interior (ho : Domain Ω) (h : SpatialTests Ω) : InteriorLocal Ω := by
  obtain ⟨G,hw,hv,he,h⟩ := h
  intro D hd σ hσ
  obtain ⟨S,hS,hm⟩ := h D hd σ hσ
  exact ⟨S,hS,((maximal_of_countable ho hw hv he hS hm).2 S hS .closed).2.mono
    fun _ hx => hx.2⟩

theorem five_targets_of_spatial (ho : SparseObservation)
    (h : ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
      (∀ q, 4 ≤ q → Jet.Infinite.obstructed d q) ∧
      (∀ D, Partition Ω D → NaturalData Ω D) ∧ SpatialTests Ω ∧
      Systems.HigherLaws Ω ∧ InteriorForms Ω ∧ Systems.UnitElastic Ω ∧ Systems.UnitSlip Ω) :
    TheoremA ∧ TheoremB ∧ TheoremC ∧ TheoremD ∧ TheoremE := by
  refine five_targets_of_natural ho (fun d Ω hΩ => ?_)
  obtain ⟨hj,hn,hs,hr⟩ := h d Ω hΩ
  exact ⟨hj,hn,hs.interior hΩ,hr⟩

end Weyl
