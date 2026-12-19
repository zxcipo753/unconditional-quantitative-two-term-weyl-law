module
public import TwoTermWeylLawLean.Upgrade58.NaturalMass
public import TwoTermWeylLawLean.Upgrade58.CumulativeWeighted
public import TwoTermWeylLawLean.Upgrade58.ScalarInterior
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet Real Asymptotics

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}


theorem cumulative_all (hΩ : Domain Ω) (hD : MeasurableSet D)
    (hR : Realization Ω D U R) (c : Cut) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ r : ℝ in atTop, bandMass hR (lowSet hR c r) ≤ B*r^d := by
  obtain ⟨S,hS⟩ := realization hΩ D (constantOp_symm Ω 0)
  obtain ⟨B,hB,h⟩ := (natural_mass hΩ hD hS).bounds hΩ hR c
  exact ⟨B,hB,h.mono fun _ hr => hr.2⟩

theorem trace_of_local (hΩ : Domain Ω) (hD : MeasurableSet D)
    (hS : Realization Ω D (constantOp Ω 0) S)
    (hc : mixedRemainder Ω D S .closed =o[atTop] (fun t : ℝ => t^(d-1)))
    (hl : ∀ᵐ x ∂dx Ω, LocalLaw S .closed x)
    (ht : U.IsSymmetric) (hR : Realization Ω D U R) (c : Cut)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ r : ℝ in atTop, traceClose hS hR c r ε :=
  (natural_mass hΩ hD hS).transfer hΩ hD
    (small_of_tests hΩ hS hc (tests_of_local hΩ ((constantOp_iff hD 0).mp hS) hc hl))
    hc ht hR c hε

def NaturalWeighted (Ω D : Set (V d)) : Prop :=
  ∃ S, BasisFor Ω D 0 S ∧ ∀ ψ, ContDiff ℝ ∞ ψ → WeightedLaw Ω D S .closed ψ

theorem NaturalWeighted.data (h : NaturalWeighted Ω D) (hΩ : Domain Ω) (hD : MeasurableSet D) :
    CumulativeData Ω D := by
  obtain ⟨S,hs,hw⟩ := h
  have hS := (constantOp_iff hD 0).mpr hs
  exact ⟨S,hS,natural_mass hΩ hD hS,hw⟩

theorem NaturalWeighted.transfer (h : NaturalWeighted Ω D) (hΩ : Domain Ω)
    (hD : MeasurableSet D) (ht : U.IsSymmetric) (hR : Realization Ω D U R)
    (c : Cut) {ψ : Func d} (hψ : ContDiff ℝ ∞ ψ) : WeightedLaw Ω D R c ψ :=
  (h.data hΩ hD).weighted hΩ hD ht hR c hψ

theorem closedLocal_iff_natural (hΩ : Domain Ω) : ClosedLocal Ω ↔
    (∀ D, Partition Ω D → NaturalWeighted Ω D) ∧ InteriorLocal Ω := by
  constructor
  · intro h
    constructor
    · intro D hd
      obtain ⟨S,hs,_,hw⟩ := h D hd 0 contDiff_const
      exact ⟨S,hs,hw⟩
    · intro D hd σ hσ
      obtain ⟨R,hR,hl,_⟩ := h D hd σ hσ
      exact ⟨R,hR,hl⟩
  · rintro ⟨hn,hi⟩
    exact closedLocal_of_cumulative hΩ (fun D hd => (hn D hd).data hΩ hd.2.1.measurableSet) hi

end Weyl.Upgrade58.NonlocalRobinTraceNorm

