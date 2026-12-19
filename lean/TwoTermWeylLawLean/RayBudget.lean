module

public import TwoTermWeylLawLean.Selection

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Budget

open Collar Charge

variable {d : ℕ} {Ω : Set (V d)} {L : ℕ} {ε D u : ℝ} {z : State d}

/-- The quantitative budget holds simultaneously for all tolerances,
with integer L tending to infinity. -/
theorem observation_budget (hΩ : Domain Ω) (hD : 0 ≤ D) (hu : 0 < u) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ L : ℕ in atTop, ∀ ε : ℝ,
      MeasurableSet (good Ω D u L ε) ∧
      (liouville Ω).real (good Ω D u L ε)ᶜ +
        (∫ z in good Ω D u L ε, 1 / duration Ω L ε z ∂liouville Ω) ≤
        K * (1/(L:ℝ) + ∫ z, W Ω L ε z ∂liouville Ω) := by
  obtain ⟨A,hA,ha⟩ := screen hΩ hD
  obtain ⟨B,hB,hb⟩ := rate_mean hΩ
  let H := (1+16*u)+(16+1/u)
  have hh : 0 < H := by unfold H; positivity
  refine ⟨A+H*B+H,by positivity,?_⟩
  filter_upwards [ha,eventually_gt_atTop 0] with L h hl
  intro ε
  refine ⟨selection_measurable hΩ h.1 u ε,?_⟩
  have hr := rejection hΩ hu D ε L
  have hg := retained_mean hΩ hu h.1 ε
  have hw : 0 ≤ ∫ z, W Ω L ε z ∂liouville Ω := integral_nonneg fun _ => W_nonneg
  have hl' : 0 < (L:ℝ) := by exact_mod_cast hl
  have hm := mul_le_mul_of_nonneg_left (hb L hl ε) hh.le
  have he := h.2
  have h₁ := mul_nonneg (show 0 ≤ A+H*B by positivity) hw
  have h₂ := mul_nonneg hh.le (inv_nonneg.mpr hl'.le)
  unfold H at *
  simp only [div_eq_mul_inv] at hm he hr hg h₁ h₂ ⊢
  linarith

theorem safe (hΩ : Domain Ω) (hu : 0 < u) (hz : z ∈ good Ω D u L ε) :
    ∃ o, Regular Ω z o ∧ u ≤ duration Ω L ε z ∧ 8 * duration Ω L ε z < L ∧
      (∀ t ≤ 8 * duration Ω L ε z, ¬ Near Ω L ε z t) ∧
      (∀ n : ℕ, o.t n ≤ 8 * duration Ω L ε z → n ≤ L ∧ amount Ω o n ≤ L) ∧
      (L:ℝ)⁻¹ < sd Ω z.1 ∧
      (∀ t ∈ Icc (-D) (2*(L:ℝ)+D), Impact.flow Ω t z ∉ thin Ω ((L:ℝ)⁻¹^2) (L:ℝ)⁻¹) := by
  have hreg : ∃ o, Regular Ω z o := by
    by_contra hn
    exact hz (Or.inl (Or.inr hn))
  obtain ⟨o,h⟩ := hreg
  have ht : u ≤ duration Ω L ε z := le_of_not_gt fun hc => hz (Or.inr hc)
  have hp := hu.trans_le ht
  obtain ⟨hL,hc,hr⟩ := (regular_duration (ε := ε) (L := L) hΩ.2.2.1 h
    (s := 16 * duration Ω L ε z) (by positivity)).mp le_rfl
  refine ⟨o,h,ht,by linarith,?_,?_,?_,?_⟩
  · intro t hh hn
    linarith [hr t hn]
  · intro n hn
    have he : n < first Ω o L + 1 := by
      unfold stop at hc
      have := h.mono.lt_iff_lt.mp (show o.t n < o.t (first Ω o L+1) by linarith)
      omega
    have ha : amount Ω o n ≤ (L:ℝ) := by
      cases n with
      | zero => simp [amount]
      | succ k => exact no_earlier (by omega)
    exact ⟨by exact_mod_cast (amount_lower hΩ h n).trans ha,ha⟩
  · exact lt_of_not_ge fun hh => hz (Or.inl (Or.inl (Or.inl hh)))
  · intro t hh he
    exact hz (Or.inl (Or.inl (Or.inr ⟨⟨o,h⟩,t,hh,he⟩)))

end Budget
end Weyl
