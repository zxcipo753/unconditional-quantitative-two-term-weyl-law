module

public import TwoTermWeylLawLean.RayTime

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Budget

open Charge

variable {d : ℕ} {Ω : Set (V d)} {L : ℕ} {ε : ℝ}

theorem rate_le (hL : 0 < L) (z : State d) :
    rate Ω L ε z ≤ 1/(L:ℝ) + reciprocal Ω L z + W Ω L ε z := by
  have hl : 0 < (L:ℝ) := by exact_mod_cast hL
  have hi := (reciprocal_range Ω L z).1
  have hw : 0 ≤ W Ω L ε z := W_nonneg
  have hr : 1/(1+(L:ℝ)) ≤ 1/L := one_div_le_one_div_of_le hl (by linarith)
  have hp : 0 < 1/(L:ℝ) := by positivity
  rw [rate,max_le_iff,max_le_iff]
  exact ⟨by linarith,by linarith,by linarith⟩

theorem rate_integrable (hΩ : Domain Ω) (L : ℕ) (ε : ℝ) :
    Integrable (rate Ω L ε) (liouville Ω) := by
  have : IsFiniteMeasure (liouville Ω) := finite_liouville hΩ.2.2.2.1
  refine (integrable_const (1:ℝ)).mono' (rate_measurable hΩ L ε).aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_of_pos (rate_pos _ _ _ _),rate,max_le_iff,max_le_iff]
  exact ⟨div_le_self zero_le_one (by simp),(reciprocal_range Ω L z).2,W_le_one⟩

theorem rate_mean (hΩ : Domain Ω) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ L : ℕ, 0 < L → ∀ ε : ℝ,
      (∫ z, rate Ω L ε z ∂liouville Ω) ≤ B / L + ∫ z, W Ω L ε z ∂liouville Ω := by
  have : IsFiniteMeasure (liouville Ω) := finite_liouville hΩ.2.2.2.1
  obtain ⟨K,hK,hh⟩ := stopping_cost hΩ
  refine ⟨(liouville Ω).real univ + K,add_nonneg measureReal_nonneg hK.le,?_⟩
  intro L hL ε
  have hr : Integrable (reciprocal Ω L) (liouville Ω) := by
    refine (integrable_const (1:ℝ)).mono' (reciprocal_measurable hΩ L).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (reciprocal_range Ω L z).1]
    exact (reciprocal_range Ω L z).2
  have hw := W_integrable hΩ (measurable_W hΩ.2.2.1 L ε)
  have hi : Integrable (fun _ => 1/(L:ℝ)) (liouville Ω) := integrable_const _
  have hb := integral_mono (rate_integrable hΩ L ε) ((hi.add hr).add hw) (rate_le hL)
  simp only [Pi.add_apply] at hb
  have ha : Integrable (fun x => 1/(L:ℝ) + reciprocal Ω L x) (liouville Ω) := hi.add hr
  rw [integral_add ha hw,integral_add hi hr,integral_const,smul_eq_mul,
    mul_one_div] at hb
  rw [add_div]
  exact hb.trans (add_le_add_left (add_le_add_right (hh L hL) _) _)

end Budget
end Weyl
