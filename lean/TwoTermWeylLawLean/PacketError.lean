module

public import TwoTermWeylLawLean.RayBudget

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Budget

variable {d : ℕ} {Ω : Set (V d)} {t a : ℝ} {L : ℕ}

def loss (t : ℝ) := Real.sqrt t⁻¹ + t⁻¹ * (1+|Real.log t⁻¹|)

theorem loss_le (ht : 1 ≤ t) (ha : 0 < a) (hl : 0 < L) (hL : (L:ℝ) ≤ a * Real.log t) :
    loss t ≤ 8*a * (1/(L:ℝ)) := by
  have hp : 0 < t := by linarith
  have hu := Real.one_le_sqrt.mpr ht
  have hq := Real.sqrt_pos.mpr hp
  have hr := Real.log_le_sub_one_of_pos hq
  rw [Real.log_sqrt hp.le] at hr
  have hb : 1 + Real.log t ≤ 2 * Real.sqrt t := by linarith
  have h₁ : loss t ≤ 4 / Real.sqrt t := by
    rw [loss,Real.sqrt_inv,Real.log_inv,abs_neg,abs_of_nonneg (Real.log_nonneg ht)]
    have hh : t⁻¹ * (1 + Real.log t) ≤ 3 / Real.sqrt t := by
      rw [inv_mul_eq_div,div_le_div_iff₀ hp hq]
      nlinarith [mul_le_mul_of_nonneg_right hb hq.le,Real.sq_sqrt hp.le]
    rw [show 4/Real.sqrt t = (Real.sqrt t)⁻¹ + 3/Real.sqrt t by ring]
    exact add_le_add_right hh _
  refine h₁.trans ?_
  rw [mul_one_div,div_le_div_iff₀ hq (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hb ha.le]

def packetCost (Ω : Set (V d)) (D u β t : ℝ) (L : ℕ) :=
  (liouville Ω).real (good Ω D u L (t ^ (-β)))ᶜ +
    (∫ z in good Ω D u L (t ^ (-β)), 1 / duration Ω L (t ^ (-β)) z ∂liouville Ω) + loss t

theorem packet_cost_le (hΩ : Domain Ω) {D u : ℝ} (hD : 0 ≤ D) (hu : 0 < u) (ha : 0 < a) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, 1 ≤ t → (L:ℝ) ≤ a * Real.log t →
      ∀ β : ℝ, packetCost Ω D u β t L ≤ K * dynamicCost Ω β t L := by
  obtain ⟨K,hK,hb⟩ := observation_budget hΩ hD hu
  refine ⟨K+8*a,by positivity,?_⟩
  filter_upwards [hb,eventually_gt_atTop 0] with L hh hl
  intro t ht hL β
  have h₁ := (hh (t ^ (-β))).2
  have h₂ := loss_le ht ha hl hL
  have hw : 0 ≤ ∫ z, W Ω L (t ^ (-β)) z ∂liouville Ω := integral_nonneg fun _ => W_nonneg
  rw [packetCost,dynamicCost,add_mul]
  exact add_le_add h₁ (h₂.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right hw) (by positivity)))

end Budget
end Weyl
