module

public import TwoTermWeylLawLean.ThresholdHit

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Charge

open Collar

variable {d : ℕ} {Ω : Set (V d)} {r C c : ℝ} {M : ℝ≥0∞}

theorem cost_majorant (hΩ : Domain Ω) (hb : Bounds Ω r C M)
    (hc : 0 < c) (hc' : c ≤ 1)
    (hs : ∀ z o, Regular Ω z o → ∀ i : ℤ, o.t i + c * alpha Ω o i ≤ o.t (i+1))
    (L : ℕ) (z : State d) :
    ENNReal.ofReal ((L:ℝ)^2) * ENNReal.ofReal (reciprocal Ω L z) ≤
      ENNReal.ofReal (2*(L:ℝ)) + ∑ n ∈ Finset.range L, portion Ω (density Ω r C c) n z := by
  by_cases h : ∃ o, Regular Ω z o
  · obtain ⟨o,h⟩ := h
    rw [reciprocal_eq hΩ.2.2.1 h,← ENNReal.ofReal_mul (by positivity),mul_one_div]
    let f := fun n : ℕ => bill Ω (density Ω r C c) (n+1) z
    have hf (n : ℕ) (hn : stop Ω o L ≤ n+1) :
        ENNReal.ofReal ((L:ℝ)^2) ≤ ENNReal.ofReal ((n:ℝ)+2) * f n := by
      have he : o.t ((first Ω o L+1:ℕ) : ℤ) ≤ n+1 := by rw [Nat.cast_succ]; exact hn
      have hi := path_cost hΩ hb hc hc' h (hs z o h) _ he
      rw [show (n:ℝ)+1+1 = (n:ℝ)+2 by ring] at hi
      exact (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (first_crossing hΩ h L).le 2)).trans hi
    refine (time_sum (stop_pos h L) (sq_nonneg _) f hf L).trans (add_le_add_left ?_ _)
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) L]
  simp [reciprocal,h]

/-- Mean reciprocal of the first arclength at which the cumulative
logarithmic charge strictly exceeds L. The proof uses no flux hypothesis. -/
theorem stopping_cost (hΩ : Domain Ω) :
    ∃ K : ℝ, 0 < K ∧ ∀ L : ℕ, 0 < L →
      (∫ z, reciprocal Ω L z ∂liouville Ω) ≤ K / (L:ℝ) := by
  obtain ⟨r,C,M,hb⟩ := uniform hΩ
  obtain ⟨c,hc,hc',hs⟩ := spacing hΩ hb
  have : IsFiniteMeasure (liouville Ω) := finite_liouville hΩ.2.2.2.1
  let g := density Ω r C c
  let D := ENNReal.ofReal 2 * (liouville Ω univ + ∫⁻ z, g z ∂liouville Ω)
  have hD : D ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr
    ⟨measure_ne_top _ _,density_finite hΩ hb hc⟩)
  refine ⟨D.toReal+1,by positivity,?_⟩
  intro L hL
  have hl : 0 < (L:ℝ) := by exact_mod_cast hL
  have hle : ENNReal.ofReal ((L:ℝ)^2) *
      (∫⁻ z, ENNReal.ofReal (reciprocal Ω L z) ∂liouville Ω) ≤ D * L := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact (lintegral_mono (cost_majorant hΩ hb hc hc' hs L)).trans_eq
      (total_mean hΩ (density_measurable Ω r C c) L)
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top hD (ENNReal.natCast_ne_top L)) hle
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_mul,
    ENNReal.toReal_natCast] at hr
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => (reciprocal_range Ω L z).1)
    (reciprocal_measurable hΩ L).aestronglyMeasurable,le_div_iff₀ hl]
  apply le_of_mul_le_mul_right _ hl
  linarith

end Charge
end Weyl
