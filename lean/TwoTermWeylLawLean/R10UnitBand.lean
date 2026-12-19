module
public import TwoTermWeylLawLean.R10LogCount
public import TwoTermWeylLawLean.R9Bracket

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Fringe
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Packets
variable {d : ℕ} {Ω D : Set (V d)} {S : Spectrum d} {φ : Func d}


theorem factor_mono {r s : ℝ} (hr : 0 ≤ r) (hs : r ≤ s) :
    factor r ≤ factor s :=
  add_le_add le_rfl (Real.log_le_log (by positivity) (by linarith))

theorem factor_double {r : ℝ} (hr : 0 ≤ r) : factor (2*r) ≤ 2*factor r := by
  have hh := Real.log_le_log (by positivity : 0 < 1+2*r)
    (show 1+2*r ≤ (1+r)^2 by nlinarith)
  rw [Real.log_pow] at hh
  unfold factor
  push_cast at hh
  linarith

theorem unit_band (hΩ : Domain Ω) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ r : ℝ in atTop,
      ∀ {D : Set (V d)} {S : Spectrum d}, MeasurableSet D →
      BasisFor Ω D 0 S → ∀ c : Cut, ∀ s : ℝ, |s-r| ≤ 1 →
        |count S.μ c 1 s - a d*vol Ω*r^d| ≤ K*r^(d-1)*factor r := by
  obtain ⟨C,hC,hc⟩ := count_log hΩ
  obtain ⟨t,ht⟩ := eventually_atTop.mp hc
  have ha := coefficient_pos d
  have hv : 0 ≤ vol Ω := measureReal_nonneg
  refine ⟨(2*C+a d*vol Ω*d)*2^(d-1),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (t+1),eventually_ge_atTop 2] with r hr hr'
  intro D S hD h c s hs
  have hp : 0 ≤ r := by linarith
  have hn : 0 ≤ s := by linarith [(abs_le.mp hs).1]
  have hu : s ≤ 2*r := by linarith [(abs_le.mp hs).2]
  have hl := factor_one hp
  have hf := (factor_mono hn hu).trans (factor_double hp)
  have hg : |s^d-r^d| ≤ 1*d*(2*r)^(d-1) := by
    refine (abs_pow_sub_pow_le s r d).trans ?_
    have hm : max |s| |r| ≤ 2*r := by
      rw [abs_of_nonneg hn,abs_of_nonneg hp]
      exact max_le hu (by linarith)
    gcongr
  have h₁ := ht s (by linarith [(abs_le.mp hs).1]) hD h c
  have h₂ : C*s^(d-1)*factor s ≤ C*(2*r)^(d-1)*(2*factor r) := by
    have hf' := factor_one hn
    gcongr
  refine (abs_sub_le _ (a d*vol Ω*s^d) _).trans (le_trans (b:=C*(2*r)^(d-1)*(2*factor r) +
    a d*vol Ω*(1*d*(2*r)^(d-1)) * factor r) (add_le_add (h₁.trans h₂) ?_) (le_of_eq ?_))
  · rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ a d*vol Ω)]
    exact (mul_le_mul_of_nonneg_left hg (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) hl)
  rw [mul_pow]; ring


end Weyl.Fringe
