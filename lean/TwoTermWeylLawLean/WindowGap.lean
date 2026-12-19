module
public import TwoTermWeylLawLean.WindowEntries

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Windows
open Upgrade58.NonlocalRobinTraceNorm
variable {d : ℕ} {N : ℝ → ℝ} {A B : ℝ}

variable {Ω D : Set (V d)} {σ : V d → ℝ} {S R : Spectrum d} {T U : Operator Ω}


def NoReentry (Ω : Set (V d)) (S R : Spectrum d) : Prop :=
  ∀ q : ℚ, Stops (dx Ω) (fun n => diagGap R S .closed ((n:ℝ)+q))

theorem noReentry_of_local (hl : ∀ᵐ x ∂dx Ω, LocalLaw S .closed x)
    (hr : ∀ᵐ x ∂dx Ω, LocalLaw R .closed x) : NoReentry Ω S R := by
  intro q
  apply stops_of_limit
  filter_upwards [hl,hr] with x hx hy
  have he := (hy.tendsto_div_nhds_zero.sub hx.tendsto_div_nhds_zero).comp
    (tendsto_atTop_add_const_right atTop (q:ℝ) tendsto_natCast_atTop_atTop)
  rw [sub_zero] at he
  refine he.congr fun n => ?_
  simp only [diagGap,Function.comp_apply,← sub_div,sub_sub_sub_cancel_right]

theorem NoReentry.full (h : NoReentry Ω S R) (hΩ : Domain Ω) (hD : MeasurableSet D)
    (hS : Realization Ω D (constantOp Ω 0) S)
    (hc : mixedRemainder Ω D S .closed =o[atTop] (fun t : ℝ => t^(d-1)))
    (hl : ∀ᵐ x ∂dx Ω, LocalLaw S .closed x)
    (ht : U.IsSymmetric) (hR : Realization Ω D U R) :
    ∀ᵐ x ∂dx Ω, ∀ c, LocalLaw R c x := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨p,hp,he⟩ := common_shifts (fun _ hε => trace_of_local hΩ hD hS hc hl ht hR .closed hε) hn
  filter_upwards [hl,ae_all_iff.mpr (fun q => (h q).limit hp.tendsto_atTop
    (he.mono fun _ hx => hx q))] with x hx hh
  have hd : 1 ≤ d := le_trans (by decide) hΩ.1
  have hs : Samples d (fun t => diagonal R .closed t x) (a d) 0 := by
    intro q
    have hb : twoTerms d (fun t => diagonal S .closed t x) (a d) 0 := by
      simpa only [twoTerms,LocalLaw,zero_mul,sub_zero] using hx
    have hg := ((hh q).mul (((fixed_ratio q).pow (d-1)).comp hn)).add (samples hd hb q)
    rw [zero_mul,zero_add] at hg
    refine hg.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ),
      (tendsto_atTop_add_const_right atTop (q:ℝ) hn).eventually (eventually_gt_atTop 0)] with n hn' ha
    change 0 < (n:ℝ)+q at ha
    simp only [diagGap,sample,Function.comp_apply,div_pow]
    field_simp
    ring
  have hr := hs.full hd (mono_cut (hR.ordered x) .closed)
  simp only [twoTerms,zero_mul,sub_zero] at hr
  exact (hR.ordered x).transfer (P:=fun t => a d*t^d) (Q:=fun t => t^(d-1))
    (c:=.closed) (by fun_prop) (by fun_prop) hr

end Weyl.Windows
