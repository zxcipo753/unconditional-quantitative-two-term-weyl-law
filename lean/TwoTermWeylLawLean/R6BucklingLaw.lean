module
public import TwoTermWeylLawLean.R6BucklingLower

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}


def bucklingN (Ω : Set (V d)) (t : ℝ) : ℝ :=
  (sSup (dimensions (clamped Ω 2) (energy Ω 1) (energy Ω 2) .closed (t^2)) : ℕ)

theorem buckling_subset (hΩ : Domain Ω) {t : ℝ} (ht : 0 < t) :
    dimensions (clamped Ω 2) (energy Ω 1) (energy Ω 2) .closed (t^2) ⊆
      dimensions (clamped Ω 1) (mass Ω) (energy Ω 1) .closed (t^2) := by
  rintro n ⟨v,hv⟩
  refine ⟨v,fun z hz => ?_⟩
  obtain ⟨hf,hm,he⟩ := hv z hz
  let f := ∑ i, z i • v i
  have hp : 0 < t^2 := by positivity
  have h₁ := Clamped.tangent hΩ hf (by decide) hp
  have h₂ : energy Ω 2 f / (t^2)^2 ≤ energy Ω 1 f / t^2 := by
    rw [sq (t^2),div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀' hp).mpr he) hp.le
  have h₃ : energy Ω 1 f / t^2 ≤ mass Ω f := by
    change mass Ω f + (2:ℕ) * (energy Ω 1 f / t^2 - mass Ω f) ≤ _ at h₁
    push_cast at h₁
    linarith only [h₁,h₂]
  exact ⟨Clamped.first hf (by decide),(div_pos hm hp).trans_le h₃,(div_le_iff₀' hp).mp h₃⟩

theorem buckling_limit (hΩ : Domain Ω) :
    Tendsto (fun t => bucklingN Ω t / t^d) atTop (𝓝 (a d * vol Ω)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [buckling_lower hΩ hb,eventually_gt_atTop 0] with t ht hp
    obtain ⟨n,hn,he⟩ := ht
    exact he.trans_le (div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_csSup
      ((Clamped.bounded hΩ le_rfl .closed _).mono (buckling_subset hΩ hp)) hn)) (by positivity))
  intro b hb
  filter_upwards [(clamped_limit hΩ le_rfl .closed).eventually (gt_mem_nhds hb),
    eventually_gt_atTop 0] with t ht hp
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (Nat.cast_le.mpr (csSup_le_csSup'
    (Clamped.bounded hΩ le_rfl .closed _) (buckling_subset hΩ hp))) (by positivity)) ht

end Weyl.Packets
