module
public import TwoTermWeylLawLean.R7MeanSamples
public import TwoTermWeylLawLean.R7MeanOrder

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ ψ : Func d}

open Windows

theorem mean_offset (hΩ : Domain Ω) (h : BasisFor Ω D σ S) (c : Cut) (q : ℝ) :
    ∀ᵐ x ∂dx Ω, Tendsto (fun n : ℕ => meanError h c (n+q) x / (n:ℝ)^(d+1))
      atTop (𝓝 0) := by
  have hr : Summable fun n : ℕ => (1/((n:ℝ)+1))^2 := by
    have hh := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr
      (by decide : 1 < 2))
    simpa only [div_pow,one_pow,Nat.cast_add,Nat.cast_one] using hh
  let T := fun n : ℕ => max 1 ((n:ℝ)+q)
  filter_upwards [mean_samples hΩ h c (T:=T) (fun _ => le_max_left _ _) hr] with x hx
  have hl := hx.tendsto_atTop_zero.sqrt
  simp only [Real.sqrt_sq_eq_abs,Real.sqrt_zero,← Real.norm_eq_abs] at hl
  have hu := tendsto_zero_iff_norm_tendsto_zero.mpr hl
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have he := (hu.mul ((moving_ratio ht (tendsto_const_nhds (x:=q))).pow d)).mul
    (moving_ratio ht (tendsto_const_nhds (x:=1)))
  rw [zero_mul,zero_mul] at he
  refine he.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0),ht.eventually
    (eventually_gt_atTop (1-q))] with n hn hn'
  have hq : 1 < (n:ℝ)+q := by linarith
  dsimp only [T]
  rw [max_eq_right hq.le,div_pow,pow_succ]
  have hp := zero_lt_one.trans hq
  field_simp

theorem mean_two (hΩ : Domain Ω) (h : BasisFor Ω D σ S) (c : Cut) :
    ∀ᵐ x ∂dx Ω, twoTerms (d+2) (meanValue h c x) (2/((d:ℝ)+2)*a d) 0 := by
  filter_upwards [ae_all_iff.mpr (fun q : ℚ => mean_offset hΩ h c q)] with x hx
  apply (samples_iff (by omega) (mean_order h c x)).mp
  intro q
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have he := ((moving_power ht (tendsto_const_nhds (x:=(q:ℝ))) (d+2)).const_mul
    (2/((d:ℝ)+2)*a d)).add (hx q)
  refine he.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
  simp only [sample,error_eq,mainMean,div_pow,show d+2-1=d+1 by omega]
  field_simp
  ring

/-- Zero surface coefficient a.e. for the actual local Riesz mean,
simultaneously for both cuts and the full frequency limit. -/
theorem mean_pointwise (hΩ : Domain Ω) (h : BasisFor Ω D σ S) :
    ∀ᵐ x ∂dx Ω, ∀ c : Cut, Tendsto (fun t => meanError h c t x / t^(d+1))
      atTop (𝓝 0) := by
  filter_upwards [mean_two hΩ h .closed,mean_two hΩ h .strict] with x hx hy c
  have hh : twoTerms (d+2) (meanValue h c x) (2/((d:ℝ)+2)*a d) 0 := by
    cases c <;> assumption
  simpa only [error_eq,mainMean,zero_mul,sub_zero,show d+2-1=d+1 by omega] using
    hh.tendsto_div_nhds_zero

end Weyl.Packets

