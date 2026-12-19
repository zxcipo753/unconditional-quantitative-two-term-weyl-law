module
public import TwoTermWeylLawLean.R10TraceZero

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Fringe
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Packets
variable {d : ℕ} {Ω D : Set (V d)} {S : Spectrum d} {φ : Func d}


open Windows
variable {u v : V d → ℝ}

def unit (Ω D : Set (V d)) (S : Spectrum d) (w : V d → ℝ) :=
  UnitMean d (bulkTest Ω S w) (a d * (∫ x, w x ∂dx Ω))
    (b d * ((∫ x in frontier Ω \ D, w x ∂area Ω) - ∫ x in D, w x ∂area Ω))

theorem unit_iff (hΩ : Domain Ω) (h : BasisFor Ω D 0 S)
    (hl : LocalBlocks Ω S) (hu : ContDiff ℝ ∞ u) (hp : ∀ x ∈ closure Ω, 0 ≤ u x) :
    unit Ω D S u ↔ RealTests Ω D S u := by
  have hd : 1 ≤ d := le_trans (by decide) hΩ.1
  have hm := bulk_mono hΩ h hu.continuous hp
  rw [RealTests,← means_iff hd hm,means_unit hd hm]
  exact (and_iff_left (fun _ _ hlt => lower_shell hΩ h hl hu.continuous hp hlt)).symm

theorem same_trace (hΩ : Domain Ω) (hD : MeasurableSet D) (h : BasisFor Ω D 0 S)
    (hl : LocalBlocks Ω S) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hp : ∀ x ∈ closure Ω, 0 ≤ u x) (hq : ∀ x ∈ closure Ω, 0 ≤ v x)
    (he : EqOn u v (frontier Ω)) :
    unit Ω D S u ↔ unit Ω D S v := by
  rw [unit_iff hΩ h hl hu hp,unit_iff hΩ h hl hv hq]
  exact ⟨trace_transfer hΩ hD h hl hu hv he,trace_transfer hΩ hD h hl hv hu he.symm⟩

/-- One smooth nonnegative extension per trace suffices. The extension can
be chosen separately for each realization. -/
def TraceMeans (Ω D : Set (V d)) (S : Spectrum d) :=
  ∀ u : V d → ℝ, ContDiff ℝ ∞ u → (∀ x ∈ closure Ω, 0 ≤ u x) →
    ∃ v : V d → ℝ, ContDiff ℝ ∞ v ∧ (∀ x ∈ closure Ω, 0 ≤ v x) ∧
      EqOn u v (frontier Ω) ∧ unit Ω D S v

theorem trace_means (hΩ : Domain Ω) (hD : MeasurableSet D)
    (h : BasisFor Ω D 0 S) (hl : LocalBlocks Ω S) :
    TraceMeans Ω D S ↔ UnitWeights Ω D S := by
  refine ⟨fun ha u hu hp => ?_,fun ha u hu hp => ⟨u,hu,hp,fun _ _ => rfl,ha u hu hp⟩⟩
  obtain ⟨v,hv,hq,he,hh⟩ := ha u hu hp
  exact (same_trace hΩ hD h hl hu hv hp hq he).mpr hh

def TraceTests (Ω : Set (V d)) :=
  ∀ D, Partition Ω D → ∃ S, BasisFor Ω D 0 S ∧
    Blocks (dx Ω) Ω (bulkError S) 0 ∧ TraceMeans Ω D S ∧
    (D ≠ frontier Ω → ∀ σ : V d → ℝ, ContDiff ℝ ∞ σ →
      ∃ R, BasisFor Ω D σ R ∧ Stops (dx Ω) (spanGap R S))

theorem trace_tests (hΩ : Domain Ω) {δ : ℝ} (hδ : 0 < δ) :
    TraceTests Ω ↔ CollarTests Ω δ := by
  refine forall_congr' fun D => forall_congr' fun hD => exists_congr fun S =>
    and_congr_right fun h => and_congr_right fun hb => ?_
  have hl := (single_block hΩ h).mp hb
  exact and_congr ((trace_means hΩ hD.2.1.measurableSet h hl).trans
    (wall_unit_iff hΩ h hl hδ).symm) Iff.rfl


end Weyl.Fringe
