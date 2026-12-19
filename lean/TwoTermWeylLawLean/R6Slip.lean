module
public import TwoTermWeylLawLean.R6Flow
public import TwoTermWeylLawLean.R6BucklingLower

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}


open Windows
variable {U : Set (V 2)}

/-- Uniform in the friction parameter, even when it varies with t. -/
theorem planar_slip_floor (hU : Domain U) {b : ℝ} (hb : b < a 2 * vol U) :
    ∀ᶠ t : ℝ in atTop, ∀ r : ℝ, b < slipCount U r t / t^2 := by
  filter_upwards [buckling_lower hU hb,eventually_gt_atTop 0] with t ht hp r
  obtain ⟨n,hn,he⟩ := ht
  exact he.trans_le (div_le_div_of_nonneg_right (stream_rank hU r t hn) (by positivity))

theorem planar_slip_limit (hU : Domain U) (he : ElasticMeans U) (r : ℝ) :
    Tendsto (fun t => slipCount U r t / t^2) atTop (𝓝 (a 2 * vol U)) := by
  apply tendsto_order.mpr
  refine ⟨fun _ hb => (planar_slip_floor hU hb).mono fun _ hx => hx r,fun _ hb => ?_⟩
  exact slip_leading_upper hU he r (by norm_num; exact hb)

end Weyl.Packets
