module

public import TwoTermWeylLawLean.StoppingCost

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Budget

open Collar

variable {d : ℕ} {Ω : Set (V d)} {D : ℝ}

def discarded (Ω : Set (V d)) (D : ℝ) (L : ℕ) : Set (State d) :=
  {z | sd Ω z.1 ≤ (L:ℝ)⁻¹} ∪ visits Ω (-D) (2*L+D) (L:ℝ)⁻¹ ∪
    {z | ¬ ∃ o, Regular Ω z o}

theorem no_orbit_borel (ho : IsOpen Ω) : MeasurableSet {z | ¬ ∃ o, Regular Ω z o} := by
  have hh := BorelFlight.project_regular ho MeasurableSet.univ
  simp only [mem_univ,and_true] at hh
  exact hh.compl

theorem window_arithmetic {x : ℝ} (hx : 1 ≤ x) (hd : D ≤ x) :
    (2*x+D+x⁻¹- -D) * (x⁻¹)^2 ≤ 5 / x := by
  have hp : 0 < x := by linarith
  have hi : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx
  calc
    _ ≤ 5*x * (x⁻¹)^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = _ := by field_simp

theorem screen (hΩ : Domain Ω) (hD : 0 ≤ D) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ L : ℕ in atTop, MeasurableSet (discarded Ω D L) ∧
      (liouville Ω).real (discarded Ω D L) ≤ A / L := by
  have : IsFiniteMeasure (liouville Ω) := finite_liouville hΩ.2.2.2.1
  obtain ⟨K,hK,hh⟩ := collar_loss hΩ
  refine ⟨6*K.toReal,by positivity,?_⟩
  have hlim : Tendsto (fun L : ℕ => (L:ℝ)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually hh,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop D),eventually_ge_atTop 1] with L h hd hl
  have hl' : (1:ℝ) ≤ L := by exact_mod_cast hl
  have hp : 0 < (L:ℝ) := by linarith
  obtain ⟨hx,hv⟩ := h
  obtain ⟨hm,hv⟩ := hv (-D) (2*L+D)
  have hs : MeasurableSet {z : State d | sd Ω z.1 ≤ (L:ℝ)⁻¹} :=
    measurableSet_le ((sd_cont Ω).measurable.comp measurable_fst) measurable_const
  refine ⟨(hs.union hm).union (no_orbit_borel hΩ.2.2.1),?_⟩
  have h₁ := ENNReal.toReal_mono (ENNReal.mul_ne_top hK ENNReal.ofReal_ne_top) hx
  have h₂ := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top hK ENNReal.ofReal_ne_top) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) hv
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at h₁
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by linarith [inv_pos.mpr hp] : 0 ≤ 2*(L:ℝ)+D+(L:ℝ)⁻¹- -D),
    ENNReal.toReal_ofReal (by positivity)] at h₂
  have h₃ : (liouville Ω).real {z | ¬ ∃ o, Regular Ω z o} = 0 := by
    rw [measureReal_def,ae_iff.mp (Impact.regular_ae hΩ),ENNReal.toReal_zero]
  unfold discarded
  refine (measureReal_union_le _ _).trans ((add_le_add_left (measureReal_union_le _ _) _).trans ?_)
  rw [h₃,add_zero,measureReal_def,measureReal_def]
  refine (add_le_add h₁ h₂).trans ?_
  have h₄ := mul_le_mul_of_nonneg_left (window_arithmetic hl' hd) (ENNReal.toReal_nonneg (a := K))
  simp only [div_eq_mul_inv] at h₄ ⊢
  linarith

end Budget
end Weyl
