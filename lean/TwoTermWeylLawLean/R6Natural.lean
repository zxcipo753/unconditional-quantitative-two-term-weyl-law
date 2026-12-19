module
public import TwoTermWeylLawLean.R6Trim
public import TwoTermWeylLawLean.R6Remainder

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}

open Windows

theorem coefficient_pos (d : ℕ) : 0 < a d := div_pos (div_pos (by positivity)
    (Real.Gamma_pos_of_pos (by positivity))) (by positivity)

theorem natural_square (hΩ : Domain Ω) (hD : MeasurableSet D) (h : BasisFor Ω D 0 S)
    {w : V d → ℝ} (hw : ContDiff ℝ ∞ w) :
    Tendsto (fun t => bulkTest Ω S (fun x => w x^2) t / t^d)
      atTop (𝓝 (a d * ∫ x, w x^2 ∂dx Ω)) := by
  have hd : 1 ≤ d := le_trans (by decide) hΩ.1
  obtain ⟨M,hm⟩ := hΩ.2.2.2.1.isCompact_closure.exists_bound_of_continuousOn
    hw.continuous.continuousOn
  obtain ⟨B,hB,hb⟩ := weighted_budget hΩ hD h
  obtain ⟨A,hA,ha⟩ := profile hΩ
  have hpos := coefficient_pos d
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let K := 4*M^2*(B + a d)
  have hK : 0 ≤ K := by unfold K; positivity
  have hz : Tendsto (fun r : ℝ => K*(A/r)) atTop (𝓝 0) := by
    have hl : Tendsto (fun r : ℝ => A/r) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa only [mul_zero] using hl.const_mul K
  obtain ⟨r,hr,he⟩ := ((eventually_gt_atTop 0).and
    (hz.eventually (gt_mem_nhds (half_pos hε)))).exists
  obtain ⟨k,hk,hn,hk₁,hk₂,hk₃⟩ := ha r hr
  obtain ⟨j,hj,hs,hj'⟩ := deep_cut hΩ hk.continuous hk₁
  obtain ⟨C,_,hc⟩ := square_bound hΩ h (k:=w*j) (hw.mul hj)
    (tsupport_mul_subset_right.trans hs)
  have ht : Tendsto (fun t : ℝ => C/t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [hb,eventually_ge_atTop r,eventually_ge_atTop 1,
    ht.eventually (gt_mem_nhds (half_pos hε))] with t hbt hrt ht' hct
  have hp := zero_lt_one.trans_le ht'
  have h₁ := hbt k hk hn fun i x => (hk₂ i x).trans
    (mul_le_mul_of_nonneg_right hrt (hn x))
  obtain ⟨h₂,h₃⟩ := weight_compare hΩ h hw.continuous hj.continuous hk.continuous hm hj' t
  have h₄ := hc t ht'
  have h₅ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 4*M^2)
  have h₆ := mul_le_mul_of_nonneg_left (abs_le.mp h₃).1
    (by positivity : 0 ≤ a d*t^d)
  have h₇ := mul_le_mul_of_nonneg_left (abs_le.mp h₃).2
    (by positivity : 0 ≤ a d*t^d)
  have h₈ := mul_lt_mul_of_pos_right ((mul_le_mul_of_nonneg_left hk₃ hK).trans_lt he)
    (by positivity : 0 < t^d)
  have h₉ : C*t^(d-1) < ε/2*t^d := by
    rw [show t^d = t^(d-1)*t by rw [← pow_succ,Nat.sub_add_cancel hd]]
    exact (mul_lt_mul_of_pos_right ((div_lt_iff₀ hp).mp hct) (by positivity :
      0 < t^(d-1))).trans_eq (by ring)
  rw [Real.dist_eq,abs_lt,lt_sub_iff_add_lt,lt_div_iff₀ (by positivity),sub_lt_iff_lt_add,
    div_lt_iff₀ (by positivity)]
  unfold K at h₈
  unfold bulkTest at h₂ h₄ ⊢
  constructor <;> linarith only [abs_le.mp h₂,abs_le.mp h₄,h₅,h₆,h₇,h₈,h₉]

end Weyl.Packets
