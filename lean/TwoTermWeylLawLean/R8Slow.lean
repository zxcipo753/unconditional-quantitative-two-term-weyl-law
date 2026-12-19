module
public import TwoTermWeylLawLean.R8Stability

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Riesz
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

def Slow (hS : Realization Ω D T S) (hR : Realization Ω D U R) :=
  ∀ s : ℝ, Tendsto (fun t => (total hR (t+s) - total hS (t+s) -
    (total hR t - total hS t))/t^d) atTop (𝓝 0)

theorem slow_of_limit (hS : Realization Ω D T S) (hR : Realization Ω D U R)
    {L : ℝ} (h : Tendsto (fun t => (total hR t - total hS t)/t^d) atTop (𝓝 L)) :
    Slow hS hR := by
  intro s
  have ht : Tendsto (fun t : ℝ => t+s) atTop atTop := tendsto_id.atTop_add tendsto_const_nhds
  have hh := ((h.comp ht).mul ((fixed_ratio s).pow d)).sub h
  rw [one_pow,mul_one,sub_self] at hh
  refine hh.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with t ht'
  change 0 < t+s at ht'
  dsimp only [Function.comp_apply]
  rw [div_pow,sub_div (total hR (t+s) - total hS (t+s)),
    ← mul_div_assoc,div_mul_cancel₀ _ (by positivity)]

theorem scaled_small {f : ℝ → ℝ} {s ε : ℝ} (hs : 0 < s) (he : 0 < ε)
    (h : Tendsto (fun t => f t / t^d) atTop (𝓝 0)) :
    ∀ᶠ t : ℝ in atTop, |f t| < ε*s*t^d := by
  filter_upwards [h.abs.eventually (gt_mem_nhds
    (show |(0:ℝ)| < ε*s by rw [abs_zero]; positivity)),eventually_gt_atTop 0] with t hh ht
  simp only [abs_div,abs_of_pos (by positivity : 0 < t^d)] at hh
  exact (div_lt_iff₀ (by positivity : 0 < t^d)).mp hh

end Weyl.Riesz
