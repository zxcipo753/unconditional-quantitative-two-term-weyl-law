module
public import TwoTermWeylLawLean.R6Interpolate
public import TwoTermWeylLawLean.R6Samples

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}


open Windows

theorem pointwise (hΩ : Domain Ω) (h : BasisFor Ω D σ S) :
    ∀ᵐ x ∂dx Ω, ∀ c : Cut,
      Tendsto (fun t : ℝ => diagonal S c t x / t^d) atTop (𝓝 (a d)) := by
  filter_upwards [ae_integer hΩ h .closed] with x hx
  exact interpolate (ordered_diagonal h x) hx

theorem natural_count (hΩ : Domain Ω) (hD : MeasurableSet D) (h : BasisFor Ω D 0 S) (c : Cut) :
    Tendsto (fun t => count S.μ c 1 t / t^d) atTop (𝓝 (a d * vol Ω)) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact interpolate (ordered_count h) ((natural_count_limit hΩ hD h).comp hn) c

end Weyl.Packets
