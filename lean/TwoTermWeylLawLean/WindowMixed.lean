module
public import TwoTermWeylLawLean.WindowNatural
public import TwoTermWeylLawLean.WindowGap

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Windows
open Upgrade58.NonlocalRobinTraceNorm
variable {d : ℕ} {N : ℝ → ℝ} {A B : ℝ}

variable {Ω D : Set (V d)} {σ : V d → ℝ} {S R : Spectrum d} {T U : Operator Ω}


open Boundary Dirichlet

/-- Only the natural boundary coefficient needs absolute estimates.
For the perturbations it suffices to control new excursions of a difference. -/
def MixedTests (Ω : Set (V d)) : Prop :=
  ∀ D, Partition Ω D → ∃ S, BasisFor Ω D 0 S ∧ PositiveWeights Ω D S ∧
    LocalBlocks Ω S ∧ ∀ σ : V d → ℝ, ContDiff ℝ ∞ σ →
      ∃ R, BasisFor Ω D σ R ∧ NoReentry Ω S R

theorem mixed_iff (hΩ : Domain Ω) : MixedTests Ω ↔ ClosedLocal Ω := by
  constructor
  · intro h
    apply (closedLocal_iff_natural hΩ).mpr
    constructor
    · intro D hd
      obtain ⟨S,hs,hw,_⟩ := h D hd
      exact (natural_iff hΩ).mp ⟨S,hs,hw⟩
    intro D hd σ hσ
    obtain ⟨S,hs,hw,hb,hg⟩ := h D hd
    obtain ⟨R,hr,he⟩ := hg σ hσ
    have hD := hd.2.1.measurableSet
    have hl := (localBlocks_iff hΩ hs).mp hb
    have hc := natural_count hs (hw.complex hΩ hs contDiff_const)
    have hf : MemLp σ ⊤ (area Ω) := by
      obtain ⟨C,hC⟩ := hΩ.2.2.2.1.isCompact_closure.exists_bound_of_continuousOn
        hσ.continuous.continuousOn
      exact memLp_top_of_bound hσ.continuous.aestronglyMeasurable C
        ((wall_ae Ω).mono fun y hy => hC y (frontier_subset_closure hy))
    obtain ⟨U,ht,_,hu⟩ := multiplier hf
    exact ⟨R,hr,(he.full hΩ hD ((constantOp_iff hD 0).mpr hs) hc hl ht
      ((multiplier_iff hD hu).mpr hr)).mono fun _ hx => hx .closed⟩
  intro h D hd
  obtain ⟨S,hs,hl,hw⟩ := h D hd 0 contDiff_const
  refine ⟨S,hs,?_,(localBlocks_iff hΩ hs).mpr hl,?_⟩
  · intro w hh hp
    exact (means_iff (le_trans (by decide) hΩ.1) (bulk_mono hΩ hs hh.continuous hp)).mpr
      (real_weight (hw _ (Complex.ofRealCLM.contDiff.comp hh)))
  intro σ hσ
  obtain ⟨R,hr,hR,_⟩ := h D hd σ hσ
  exact ⟨R,hr,noReentry_of_local hl hR⟩

end Weyl.Windows
