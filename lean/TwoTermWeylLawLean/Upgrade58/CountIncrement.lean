module

public import TwoTermWeylLawLean.Upgrade58.RobinLaw

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

open Real Asymptotics

theorem shift_ratio {u : ℝ → ℝ} (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun r => (r + u r) / r) atTop (𝓝 1) := by
  have h : Tendsto (fun r => 1 + u r * r⁻¹) atTop (𝓝 (1 + 0*0)) :=
    tendsto_const_nhds.add (hu.mul tendsto_inv_atTop_zero)
  simp only [mul_zero,add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [add_div,div_self hr.ne',div_eq_mul_inv]

theorem power_increment {u : ℝ → ℝ} (hu : Tendsto u atTop (𝓝 0)) (n : ℕ) :
    Tendsto (fun r => r * (((r + u r) / r)^n - 1)) atTop (𝓝 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih.add (hu.mul ((shift_ratio hu).pow n))
    simp only [zero_mul, add_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [pow_succ]
    field_simp
    ring

/-- The two cutoffs in the difference can be different. Only the shared
leading coefficients of the two counting laws are used. -/
theorem count_increment {u : ℝ → ℝ} (hu : Tendsto u atTop (𝓝 0)) (hd : 2 ≤ d)
    {c c' : Cut} (hS : mixedRemainder Ω D S c =o[atTop] (fun t : ℝ => t^(d-1)))
    (hR : mixedRemainder Ω D R c' =o[atTop] (fun t : ℝ => t^(d-1))) :
    Tendsto (fun r : ℝ => (count R.μ c' 1 (r+u r) - count S.μ c 1 r) / r^(d-1))
      atTop (𝓝 0) := by
  let b₀ := b d * ((area Ω).real (frontier Ω \ D) - (area Ω).real D)
  have ht : Tendsto (fun r => r + u r) atTop atTop := tendsto_id.atTop_add hu
  have hp := (shift_ratio hu).pow (d-1)
  have h₁ := ((hR.tendsto_div_nhds_zero.comp ht).mul hp).sub hS.tendsto_div_nhds_zero
  have h₂ := (power_increment hu d).const_mul (a d * vol Ω)
  have h₃ := (hp.sub_const 1).const_mul b₀
  have h := (h₁.add h₂).add h₃
  simp only [one_pow,sub_self,mul_zero,zero_mul,add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_gt_atTop 0)] with r hr ht'
  dsimp only [Function.comp_apply,mixedRemainder,b₀]
  change 0 < r + u r at ht'
  rw [div_pow,div_pow,show r^d = r^(d-1)*r by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ d)],
    show (r+u r)^d = (r+u r)^(d-1)*(r+u r) by
      rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ d)]]
  field_simp
  ring

end Weyl.Upgrade58.NonlocalRobinTraceNorm
