module
public import TwoTermWeylLawLean.R6Natural

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}

open Windows

theorem natural_weighted (hΩ : Domain Ω) (hD : MeasurableSet D) (h : BasisFor Ω D 0 S)
    {w : V d → ℝ} (hw : ContDiff ℝ ∞ w) :
    Tendsto (fun t => bulkTest Ω S w t / t^d) atTop (𝓝 (a d * ∫ x, w x ∂dx Ω)) := by
  let u := fun x => w x + 1
  let v := fun x => w x - 1
  have hu : ContDiff ℝ ∞ u := hw.add contDiff_const
  have hv : ContDiff ℝ ∞ v := hw.sub contDiff_const
  have he (x) : u x^2 - v x^2 = 4*w x := by unfold u v; ring
  have ht := ((natural_square hΩ hD h hu).sub (natural_square hΩ hD h hv)).div_const 4
  rw [← mul_sub,← integral_sub (square_int hΩ hu.continuous) (square_int hΩ hv.continuous)] at ht
  simp only [he,integral_const_mul] at ht
  rw [show a d * (4 * ∫ x, w x ∂dx Ω) / 4 = a d * ∫ x, w x ∂dx Ω by ring] at ht
  refine ht.congr fun t => ?_
  unfold bulkTest
  dsimp only
  rw [← sub_div,← integral_sub (real_int (w:=fun x => u x^2) hΩ h (hu.continuous.pow 2) t)
    (real_int (w:=fun x => v x^2) hΩ h (hv.continuous.pow 2) t)]
  simp only [← sub_mul,he,mul_assoc,integral_const_mul]
  ring

theorem natural_count_limit (hΩ : Domain Ω) (hD : MeasurableSet D) (h : BasisFor Ω D 0 S) :
    Tendsto (fun t => count S.μ .closed 1 t / t^d) atTop (𝓝 (a d * vol Ω)) := by
  have ht := natural_weighted hΩ hD h (w:=fun _ => 1) contDiff_const
  simp only [bulkTest,one_mul,trace_count h] at ht
  simpa only [integral_const,smul_eq_mul,mul_one,
    dx,measureReal_def,Measure.restrict_apply_univ,vol] using ht

theorem translated {N : ℝ → ℝ} {A : ℝ}
    (h : Tendsto (fun t => N t / t^d) atTop (𝓝 A)) (s : ℝ) :
    Tendsto (fun t => N (t+s) / t^d) atTop (𝓝 A) := by
  have hs : Tendsto (fun t : ℝ => t+s) atTop atTop := tendsto_id.atTop_add tendsto_const_nhds
  have ht := (h.comp hs).mul ((fixed_ratio s).pow d)
  rw [one_pow,mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [hs.eventually (eventually_gt_atTop 0)] with t hts
  simp only [Function.comp_apply,div_pow]
  change 0 < t+s at hts
  rw [div_mul_div_cancel₀ (by positivity)]

end Weyl.Packets
