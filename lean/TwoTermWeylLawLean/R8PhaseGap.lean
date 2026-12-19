module
public import TwoTermWeylLawLean.R7Gate

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Phase
open Windows Packets HalfSpace Upgrade58.NonlocalRobinTraceNorm
variable {d p m : ℕ} {Ω : Set (V d)} {N M : ℝ → ℝ} {A B C : ℝ}

/-- Both counts are evaluated at the same sharp frequency.
The model only measures the difference of the boundary terms. -/
def Gap (Ω : Set (V d)) (N M phase : ℝ → ℝ) :=
  Tendsto (fun t => (N t - M t)/t^(d-1) - phase t * surf Ω) atTop (𝓝 0)

theorem gap_iff (hm : Law Ω M A C) {phase : ℝ → ℝ}
    (hp : Tendsto phase atTop (𝓝 (B-C))) : Gap Ω N M phase ↔ Law Ω N A B := by
  have hz : ∀ᶠ t : ℝ in atTop, t^(d-1) ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    positivity
  have he : Gap Ω N M phase ↔ Law Ω (fun t => N t - M t) 0 (B-C) := by
    have hh := hp.mul_const (surf Ω)
    have hf : Law Ω (fun t => N t - M t) 0 (B-C) ↔
        Tendsto (fun t => (N t - M t)/t^(d-1)) atTop (𝓝 ((B-C)*surf Ω)) := by
      rw [Law,isLittleO_iff_tendsto' (hz.mono fun _ h he => (h he).elim)]
      conv_rhs => rw [← tendsto_sub_nhds_zero_iff]
      apply tendsto_congr'
      filter_upwards [hz] with t ht
      simp only [remainder,zero_mul,sub_zero,sub_div,mul_div_cancel_right₀ _ ht]
    rw [hf,Gap]
    constructor
    · intro h
      simpa only [zero_add,sub_add_cancel] using (Tendsto.add h hh)
    intro h
    simpa only [sub_self] using h.sub hh
  rw [he]
  constructor
  · intro h
    simpa only [zero_add,sub_add_cancel] using h.add hm
  intro h
  simpa only [sub_self] using h.subtract hm

theorem multiple (h : Law Ω M A B) (c : ℝ) : Law Ω (fun t => c*M t) (c*A) (c*B) := by
  refine (Asymptotics.IsLittleO.const_mul_left h c).congr' (Eventually.of_forall fun t => ?_)
    (EventuallyEq.refl ..)
  unfold remainder
  ring
end Weyl.Phase
