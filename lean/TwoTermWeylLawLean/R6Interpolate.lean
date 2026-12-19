module
public import TwoTermWeylLawLean.R6Leading

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}


theorem interpolate {N : Cut → ℝ → ℝ} (hn : CutOrdered N) {A : ℝ}
    (hl : Tendsto (fun n : ℕ => N .closed (n+1) / ((n:ℝ)+1)^d) atTop (𝓝 A)) (c : Cut) :
    Tendsto (fun t => N c t / t^d) atTop (𝓝 A) := by
  have shift (s : ℝ) :
      Tendsto (fun t : ℝ => N .closed ((⌊t+s⌋₊:ℝ)+1) / t^d) atTop (𝓝 A) := by
    have hp : Tendsto (fun t : ℝ => t+s) atTop atTop := tendsto_id.atTop_add tendsto_const_nhds
    have hr : Tendsto (fun t : ℝ => ((⌊t+s⌋₊:ℝ)+1) / t) atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (fixed_ratio s) (fixed_ratio (s+1)) ?_ ?_
      · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
        exact div_le_div_of_nonneg_right (Nat.lt_floor_add_one _).le ht.le
      filter_upwards [eventually_gt_atTop (0:ℝ),hp.eventually (eventually_ge_atTop 0)] with t ht hu
      exact div_le_div_of_nonneg_right (by rw [← add_assoc]; exact add_le_add_left (Nat.floor_le hu) _) ht.le
    have hh := (hl.comp (tendsto_nat_floor_atTop.comp hp)).mul (hr.pow d)
    rw [one_pow,mul_one] at hh
    refine hh.congr fun t => ?_
    simp only [Function.comp_apply,div_pow]
    rw [div_mul_div_cancel₀ (by positivity)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (shift (-2)) (shift 0) ?_ ?_
  · filter_upwards [eventually_ge_atTop (2:ℝ)] with t ht
    exact div_le_div_of_nonneg_right (hn _ _ _ _ (by positivity) (by
      linarith [Nat.floor_le (show 0 ≤ t + -2 by linarith)])) (pow_nonneg (by linarith) _)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [add_zero]
  exact div_le_div_of_nonneg_right (hn _ _ _ _ ht (Nat.lt_floor_add_one _)) (by positivity)

end Weyl.Packets
