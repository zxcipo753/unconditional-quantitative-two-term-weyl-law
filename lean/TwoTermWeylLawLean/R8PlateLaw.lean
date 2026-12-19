module
public import TwoTermWeylLawLean.R8PlateCeiling

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Windows Module

variable {d n : ℕ} {Ω : Set (V d)} {S : Spectrum d} {f g k : Func d}

variable {α : ℝ}

theorem plate_top (hΩ : Domain Ω) (ha : -1 / ((d:ℝ)-1) < α) (hb : α < 1)
    {b : ℝ} (h : a d * vol Ω < b) :
    ∀ᶠ t : ℝ in atTop, ∀ P : Func d → Prop, (∀ f, P f → ContDiff ℝ ∞ f) →
      ∀ c : Cut, plateN Ω P α c t / t^d < b := by
  obtain ⟨S,hS⟩ := Dirichlet.basis hΩ
  have hd : 0 < d := lt_of_lt_of_le (by decide) hΩ.1
  let A := a d * vol Ω
  have ht := natural_count_limit hΩ isClosed_frontier.measurableSet hS
  have hl : Tendsto (fun x : ℝ => A*(1+x)^d+d*(A*x^d)+x) (𝓝[>] 0) (𝓝 A) := by
    have hz : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_pow hd.ne',add_zero,one_pow,mul_one,mul_zero] using
      ((((hz.const_add 1).pow d).const_mul A).add (((hz.pow d).const_mul A).const_mul
        (d:ℝ))).add hz
  obtain ⟨x,hx,he⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and
    (hl.eventually (gt_mem_nhds h))).exists
  have hp : 1 < 1+x := by linarith
  have hh := ((count_dilate ht (zero_lt_one.trans hp)).add
    ((count_dilate ht hx).const_mul (d:ℝ))).add_const x
  filter_upwards [hh.eventually (gt_mem_nhds he),plate_ceiling hΩ hS ha hb hx hp hx,
    eventually_gt_atTop 0] with t h₁ h₂ ht'
  intro P hP c
  refine (div_le_div_of_nonneg_right (h₂ P hP c) (by positivity)).trans_lt ?_
  rw [add_div,add_div,mul_div_cancel_right₀ _ (by positivity : t^d ≠ 0),mul_div_assoc]
  exact h₁

/-- Sharp volume law for all three plate boundary conditions and any
intermediate smooth trial class containing the clamped space. -/
theorem plate_limit (hΩ : Domain Ω) (ha : -1 / ((d:ℝ)-1) < α) (hb : α < 1)
    {P : Func d → Prop} (hp : ∀ f, P f → ContDiff ℝ ∞ f)
    (hc : ∀ f, clamped Ω 2 f → P f) (c : Cut) :
    Tendsto (fun t => plateN Ω P α c t / t^d) atTop (𝓝 (a d * vol Ω)) := by
  apply tendsto_order.mpr
  constructor
  · intro b h
    filter_upwards [(clamped_limit hΩ (by decide : 1 ≤ 2) c).eventually (lt_mem_nhds h),
      eventually_gt_atTop 0] with t ht ht'
    exact ht.trans_le (div_le_div_of_nonneg_right (plate_dominates hΩ ha hb hp hc c t)
      (by positivity))
  intro b h
  exact (plate_top hΩ ha hb h).mono fun _ ht => ht _ hp c

end Weyl.Packets
