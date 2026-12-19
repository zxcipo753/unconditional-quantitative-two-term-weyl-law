module
public import TwoTermWeylLawLean.R5Rise

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Windows
open Upgrade58.NonlocalRobinTraceNorm
variable {d : ℕ} {N : ℝ → ℝ} {A B : ℝ}
variable {Ω D : Set (V d)} {σ : V d → ℝ} {S R : Spectrum d}

open Boundary Dirichlet

theorem full_boundary (hS : BasisFor Ω (frontier Ω) 0 S) (σ : V d → ℝ) :
    BasisFor Ω (frontier Ω) σ S := by
  refine ⟨fun j => ⟨(hS.1 j).1,(hS.1 j).2.1,fun v hv => ?_⟩,hS.2⟩
  simpa only [sdiff_self,setIntegral_empty] using (hS.1 j).2.2 v hv

def UnitTests (Ω : Set (V d)) :=
  ∀ D, Partition Ω D → ∃ S, BasisFor Ω D 0 S ∧ UnitWeights Ω D S ∧ LocalBlocks Ω S ∧
    (D ≠ frontier Ω → ∀ σ : V d → ℝ, ContDiff ℝ ∞ σ →
      ∃ R, BasisFor Ω D σ R ∧ NoReentry Ω S R)

theorem unit_tests (hΩ : Domain Ω) : UnitTests Ω ↔ MixedTests Ω := by
  constructor
  · intro h D hd
    obtain ⟨S,hs,hw,hb,hg⟩ := h D hd
    refine ⟨S,hs,hw.positive hΩ hs hb,hb,fun σ hσ => ?_⟩
    by_cases he : D = frontier Ω
    · subst D
      have hl := (localBlocks_iff hΩ hs).mp hb
      exact ⟨S,full_boundary hs σ,noReentry_of_local hl hl⟩
    exact hg he σ hσ
  intro h D hd
  obtain ⟨S,hs,hw,hb,hg⟩ := h D hd
  exact ⟨S,hs,(unitWeights_iff hΩ hs hb).mpr hw,hb,fun _ => hg⟩

def NaturalRise (Ω : Set (V d)) (S : Spectrum d) :=
  ∀ q : ℚ,
    let f := fun (n : ℕ) x => fluctuation S x n .closed q
    let b := a d * (d*(q:ℝ))
    Rises (dx Ω) f b ∧ ∀ e : ℝ, 0 < e → ∀ δ : ℝ, 0 < δ →
      ∃ᶠ m in atTop, (dx Ω).real {x | e < |f m x-b|} < δ

theorem NaturalRise.localBlocks (hΩ : Domain Ω) (hs : BasisFor Ω D 0 S)
    (h : NaturalRise Ω S) : LocalBlocks Ω S := by
  have := finite_dx hΩ.2.2.2.1
  intro q
  exact (h q).1.blocks (fun n => ((diag_integrable hs _).sub
    (integrable_const _)).div_const _) Ω (h q).2

theorem gaps_stop (hΩ : Domain Ω) (hd : Partition Ω D)
    (hs : BasisFor Ω D 0 S) (hw : UnitWeights Ω D S) (hb : LocalBlocks Ω S)
    (hσ : ContDiff ℝ ∞ σ) (hr : BasisFor Ω D σ R)
    (hg : ∀ q : ℚ, Rises (dx Ω) (gaps R S .closed q) 0) : NoReentry Ω S R := by
  have := finite_dx hΩ.2.2.2.1
  have hD := hd.2.1.measurableSet
  have hf : MemLp σ ⊤ (area Ω) := by
    obtain ⟨C,hC⟩ := hΩ.2.2.2.1.isCompact_closure.exists_bound_of_continuousOn
      hσ.continuous.continuousOn
    exact memLp_top_of_bound hσ.continuous.aestronglyMeasurable C
      ((wall_ae Ω).mono fun y hy => hC y (frontier_subset_closure hy))
  obtain ⟨U,ht,_,hu⟩ := multiplier hf
  have hc := natural_count hs ((hw.positive hΩ hs hb).complex hΩ hs contDiff_const)
  exact fun q => (hg q).gap (fun _ he => trace_of_local hΩ hD
    ((constantOp_iff hD 0).mpr hs) hc ((localBlocks_iff hΩ hs).mp hb) ht
    ((multiplier_iff hD hu).mpr hr) .closed he)


end Weyl.Windows
