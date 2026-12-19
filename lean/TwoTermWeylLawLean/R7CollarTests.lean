module
public import TwoTermWeylLawLean.R7SharpInterior
public import TwoTermWeylLawLean.R7CollarCut

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ ψ : Func d}

open Windows

/-- Only weights vanishing at depth δ and beyond. The width is fixed
before taking any spectral limit. -/
def WallUnit (Ω D : Set (V d)) (S : Spectrum d) (δ : ℝ) : Prop :=
  ∀ w : V d → ℝ, ContDiff ℝ ∞ w → (∀ x ∈ closure Ω, 0 ≤ w x) →
    (∀ x, δ ≤ infDist x Ωᶜ → w x = 0) →
    UnitMean d (bulkTest Ω S w) (a d * (∫ x, w x ∂dx Ω))
      (b d * ((∫ x in frontier Ω \ D, w x ∂area Ω) - ∫ x in D, w x ∂area Ω))

theorem wall_unit_iff (hΩ : Domain Ω) (h : BasisFor Ω D σ S) (hl : LocalBlocks Ω S)
    {δ : ℝ} (hδ : 0 < δ) : WallUnit Ω D S δ ↔ UnitWeights Ω D S := by
  refine ⟨?_,fun hh w hw hp _ => hh w hw hp⟩
  intro hh
  apply (unitWeights_iff hΩ h hl).mpr
  intro w hw hp
  have hd : 1 ≤ d := le_trans (by decide) hΩ.1
  apply (means_iff hd (bulk_mono hΩ h hw.continuous hp)).mpr
  change RealTests Ω D S w
  obtain ⟨u,v,hu,hv,hs,he,hp',hadd⟩ := collar_split hδ Ω hw hp
  rw [← hadd]
  refine tests_add hΩ h hu hv (sharp_interior_test hΩ h hl hu hs) ?_
  have hm := bulk_mono hΩ h hv.continuous hp'
  exact ((hh v hv hp' he).samples hd hm
    (fun _ _ hlt => lower_shell hΩ h hl hv.continuous hp' hlt)).full hd hm

def CollarTests (Ω : Set (V d)) (δ : ℝ) :=
  ∀ D, Partition Ω D → ∃ S, BasisFor Ω D 0 S ∧
    Blocks (dx Ω) Ω (bulkError S) 0 ∧ WallUnit Ω D S δ ∧
    (D ≠ frontier Ω → ∀ σ : V d → ℝ, ContDiff ℝ ∞ σ →
      ∃ R, BasisFor Ω D σ R ∧ Stops (dx Ω) (spanGap R S))

theorem collar_iff (hΩ : Domain Ω) {δ : ℝ} (hδ : 0 < δ) :
    CollarTests Ω δ ↔ IntegratedTests Ω := by
  constructor
  · intro hh D hD
    obtain ⟨S,h,hb,hw,hs⟩ := hh D hD
    exact ⟨S,h,(wall_unit_iff hΩ h ((single_block hΩ h).mp hb) hδ).mp hw,hb,hs⟩
  intro hh D hD
  obtain ⟨S,h,hw,hb,hs⟩ := hh D hD
  exact ⟨S,h,hb,(wall_unit_iff hΩ h ((single_block hΩ h).mp hb) hδ).mpr hw,hs⟩

end Weyl.Packets
