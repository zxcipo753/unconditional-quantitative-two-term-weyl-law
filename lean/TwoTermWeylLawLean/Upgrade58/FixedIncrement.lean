module
public import TwoTermWeylLawLean.Upgrade58.NaturalWeighted
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet Real Asymptotics

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}


theorem fixed_ratio (s : ℝ) :
    Tendsto (fun r : ℝ => (r+s)/r) atTop (𝓝 1) := by
  have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul s
  simpa only [mul_zero,add_zero] using
    (show Tendsto (fun r : ℝ => (r+s)/r) atTop (𝓝 (1+s*0)) by
      refine (h.const_add 1).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with r hr
      rw [add_div,div_self hr.ne',div_eq_mul_inv])

theorem fixed_power (s : ℝ) (n : ℕ) :
    Tendsto (fun r : ℝ => r * (((r+s)/r)^n-1)) atTop (𝓝 (n*s)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih.add (((fixed_ratio s).pow n).const_mul s)
    rw [Nat.cast_succ,add_mul,one_mul]
    simp only [one_pow,mul_one] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [pow_succ]
    field_simp
    ring

def twoTerms (d : ℕ) (f : ℝ → ℝ) (A B : ℝ) : Prop :=
  (fun r => f r - A*r^d - B*r^(d-1)) =o[atTop] (fun r : ℝ => r^(d-1))

theorem twoTerms.translate {f : ℝ → ℝ} {A B : ℝ} (h : twoTerms d f A B)
    (hd : 1 ≤ d) (s : ℝ) :
    Tendsto (fun r : ℝ => (f (r+s) - f r) / r^(d-1)) atTop (𝓝 (A*(d*s))) := by
  have ht : Tendsto (fun r : ℝ => r+s) atTop atTop := tendsto_id.atTop_add tendsto_const_nhds
  have hp := (fixed_ratio s).pow (d-1)
  have he := IsLittleO.tendsto_div_nhds_zero h
  have hh := ((((he.comp ht).mul hp).sub he).add ((fixed_power s d).const_mul A)).add
    ((hp.sub_const 1).const_mul B)
  simp only [one_pow,sub_self,mul_zero,zero_mul,add_zero,zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_gt_atTop 0)] with r hr ht'
  dsimp only [Function.comp_apply]
  change 0 < r+s at ht'
  rw [div_pow,div_pow,show r^d = r^(d-1)*r by rw [← pow_succ,Nat.sub_add_cancel hd],
    show (r+s)^d = (r+s)^(d-1)*(r+s) by rw [← pow_succ,Nat.sub_add_cancel hd]]
  field_simp
  ring

theorem twoTerms.band {f : ℝ → ℝ} {A B : ℝ} (h : twoTerms d f A B)
    (hd : 1 ≤ d) (s : ℝ) :
    Tendsto (fun r : ℝ => (f (r+s) - f (r-s)) / r^(d-1)) atTop (𝓝 (A*(2*d*s))) := by
  have ht := (h.translate hd s).sub (h.translate hd (-s))
  rw [show A*(2*d*s) = A*(d*s)-A*(d*(-s)) by ring]
  exact ht.congr fun r => by rw [← sub_eq_add_neg]; ring

theorem twoTerms.counting {c : Cut}
    (h : mixedRemainder Ω D S c =o[atTop] (fun t : ℝ => t^(d-1))) :
    twoTerms d (count S.μ c 1) (a d * vol Ω)
      (b d * ((area Ω).real (frontier Ω \ D) - (area Ω).real D)) := by
  refine h.congr (fun r => ?_) (fun _ => rfl)
  unfold mixedRemainder
  ring

end Weyl.Upgrade58.NonlocalRobinTraceNorm

