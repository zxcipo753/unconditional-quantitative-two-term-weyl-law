module
public import TwoTermWeylLawLean.R8SharpWindow
public import TwoTermWeylLawLean.R8Slow

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Riesz
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

/-- Fixed-shift control of the first Riesz difference suffices for
pointwise two-term transfer at the original sharp cutoff. -/
theorem sharp_transfer (hd : 1 ≤ d) (hS : Realization Ω D T S) (hR : Realization Ω D U R)
    {c : Cut} {A B : ℝ} (h : Law Ω (count S.μ c 1) A B) (hl : Slow hS hR) :
    Law Ω (count R.μ c 1) A B := by
  have hh : twoTerms d (count S.μ c 1) (A*vol Ω) (B*surf Ω) := h
  have hg : (fun t => count R.μ c 1 t - count S.μ c 1 t) =o[atTop]
      (fun t : ℝ => t^(d-1)) := by
    refine isLittleO_iff.mpr fun ε he => ?_
    have ht : Tendsto (fun s : ℝ => A*vol Ω*(2*d*s)) (𝓝[>] 0) (𝓝 0) := by
      have hz : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [mul_zero] using (hz.const_mul (2*(d:ℝ))).const_mul (A*vol Ω)
    have he' : 0 < ε/2 := by positivity
    obtain ⟨s,hs,hb⟩ := ((show ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s from self_mem_nhdsWithin).and
      (ht.eventually (gt_mem_nhds he'))).exists
    have hu := scaled_small (d:=d) (f:=fun t => shiftError hS hR t (t+s)) hs he' (hl s)
    have hv := scaled_small (d:=d) (f:=fun t => shiftError hS hR t (t + -s)) hs he' (hl (-s))
    filter_upwards [hu,hv,(hh.band hd s).eventually (gt_mem_nhds hb),eventually_gt_atTop s]
      with t ha ha' hk ht'
    have hp := hs.trans ht'
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < t^(d-1))]
    refine (sharp_window hd hS hR c hs ht' he' ha.le ha'.le).trans ?_
    linarith only [(div_lt_iff₀ (by positivity : 0 < t^(d-1))).mp hk]
  refine (hg.add h).congr' (Eventually.of_forall fun t => ?_) (EventuallyEq.refl ..)
  unfold remainder
  ring

end Weyl.Riesz
