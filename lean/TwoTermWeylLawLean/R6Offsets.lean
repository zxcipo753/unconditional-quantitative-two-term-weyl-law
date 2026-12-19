module
public import TwoTermWeylLawLean.R6Octave

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}


open Windows
variable {r : ℕ → ℝ}

theorem zero_of_squares (hr : Summable fun n => (r n)^2) :
    Tendsto r atTop (𝓝 0) := by
  have hh := hr.tendsto_atTop_zero.sqrt
  simp only [Real.sqrt_sq_eq_abs,Real.sqrt_zero,← Real.norm_eq_abs] at hh
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hh

theorem offset (hΩ : Domain Ω) (h : BasisFor Ω D σ S) (hr : Summable fun n => (r n)^2)
    (s : ℝ) :
    ∀ᵐ x ∂dx Ω, Tendsto (fun n =>
      r n * sample d (sectionDiag S x) (a d) n s) atTop (𝓝 0) := by
  let T := fun n : ℕ => max 1 ((n:ℝ)+s)
  have hd : 1 ≤ d := le_trans (by decide) hΩ.1
  have hp := (moving_power (s:=s) (r:=fun n : ℕ => (n:ℝ)) (v:=fun _ => s)
    tendsto_natCast_atTop_atTop tendsto_const_nhds d).const_mul (a d)
  have ht := (zero_of_squares hr).mul hp
  rw [zero_mul] at ht
  filter_upwards [ae_samples hΩ h .closed (T:=T) (fun _ => le_max_left _ _) hr] with x hx
  have hh := ((zero_of_squares hx).mul (((fixed_ratio s).comp
    tendsto_natCast_atTop_atTop).pow (d-1))).add ht
  rw [zero_mul,zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1+|s|))] with n hn
  have hn' : 0 < (n:ℝ) := by linarith [abs_nonneg s]
  have hns : 1 ≤ (n:ℝ)+s := by linarith [neg_le_abs s]
  have hns' := zero_lt_one.trans_le hns
  simp only [Function.comp_apply,T,max_eq_right hns,residual,sample,sectionDiag]
  rw [div_pow,div_pow,show (n:ℝ)^d = (n:ℝ)^(d-1)*n by rw [← pow_succ,Nat.sub_add_cancel hd]]
  field_simp
  ring

end Weyl.Packets
