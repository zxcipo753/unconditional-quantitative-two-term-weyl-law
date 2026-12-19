module

public import TwoTermWeylLawLean.MeanTime
public import TwoTermWeylLawLean.Screen

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Budget

variable {d : ℕ} {Ω : Set (V d)} {L : ℕ} {ε D u : ℝ}

def good (Ω : Set (V d)) (D u : ℝ) (L : ℕ) (ε : ℝ) :=
  (discarded Ω D L ∪ {z | duration Ω L ε z < u})ᶜ

theorem selection_measurable (hΩ : Domain Ω) (hm : MeasurableSet (discarded Ω D L))
    (u ε : ℝ) : MeasurableSet (good Ω D u L ε) :=
  (hm.union (measurableSet_lt (duration_measurable hΩ L ε) measurable_const)).compl

theorem rejection (hΩ : Domain Ω) (hu : 0 < u) (D ε : ℝ) (L : ℕ) :
    (liouville Ω).real (good Ω D u L ε)ᶜ ≤ (liouville Ω).real (discarded Ω D L) +
      (1+16*u) * ∫ z, rate Ω L ε z ∂liouville Ω := by
  have hm : MeasurableSet {z | duration Ω L ε z < u} :=
    measurableSet_lt (duration_measurable hΩ L ε) measurable_const
  rw [good,compl_compl]
  refine (measureReal_union_le _ _).trans (add_le_add_right ?_ _)
  rw [← integral_indicator_one hm,← integral_const_mul]
  refine integral_mono_of_nonneg ?_ ((rate_integrable hΩ L ε).const_mul _) ?_
  · filter_upwards with z
    simp only [Pi.zero_apply]
    exact indicator_nonneg (f := fun _ : State d => (1:ℝ)) (fun _ _ => zero_le_one) z
  · filter_upwards with z
    have hp := rate_pos Ω L ε z
    by_cases hz : duration Ω L ε z < u
    · rw [indicator_of_mem (show z ∈ {z | duration Ω L ε z < u} from hz),Pi.one_apply]
      nlinarith [rate_identity Ω L ε z]
    rw [indicator_of_notMem (show z ∉ {z | duration Ω L ε z < u} from hz)]
    positivity

theorem reciprocal_le (hu : 0 < u) {z : State d} (hz : z ∈ good Ω D u L ε) :
    1 / duration Ω L ε z ≤ (16+1/u) * rate Ω L ε z := by
  have hh : u ≤ duration Ω L ε z := le_of_not_gt fun hh => hz (Or.inr hh)
  have ht := hu.trans_le hh
  have hp := rate_pos Ω L ε z
  rw [div_le_iff₀ ht]
  have hb := mul_le_mul_of_nonneg_left ((le_div_iff₀ hu).mpr (by simpa using hh) :
    1 ≤ duration Ω L ε z / u) hp.le
  rw [div_eq_mul_inv] at hb
  rw [div_eq_mul_inv]
  linarith [rate_identity Ω L ε z]

theorem retained_mean (hΩ : Domain Ω) (hu : 0 < u) (hm : MeasurableSet (discarded Ω D L))
    (ε : ℝ) :
    (∫ z in good Ω D u L ε, 1/duration Ω L ε z ∂liouville Ω) ≤
      (16+1/u) * ∫ z, rate Ω L ε z ∂liouville Ω := by
  have hs := selection_measurable hΩ hm u ε
  rw [← integral_indicator hs,← integral_const_mul]
  refine integral_mono_of_nonneg ?_ ((rate_integrable hΩ L ε).const_mul _) ?_
  · filter_upwards with z
    simp only [Pi.zero_apply]
    exact indicator_nonneg (fun w _ => div_nonneg zero_le_one (duration_nonneg Ω L ε w)) _
  · filter_upwards with z
    by_cases hz : z ∈ good Ω D u L ε
    · rw [indicator_of_mem hz]
      exact reciprocal_le hu hz
    rw [indicator_of_notMem hz]
    exact mul_nonneg (by positivity) (rate_pos _ _ _ _).le

end Budget
end Weyl
