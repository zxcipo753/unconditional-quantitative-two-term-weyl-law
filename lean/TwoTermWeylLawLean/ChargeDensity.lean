module

public import TwoTermWeylLawLean.ChargeScale

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Charge

open Collar Impact

variable {d : ℕ} {Ω : Set (V d)} {r C c : ℝ} {M : ℝ≥0∞}

def scaleCost (c : ℝ) (n : ℕ) := (2*((n:ℝ)+2)/(c*width n))^2

def summand (c : ℝ) (n : ℕ) := (2/c)^2 * (((n:ℝ)+2)^2 * width n)

theorem scale_integral (hc : 0 < c) (n : ℕ) :
    scaleCost c n * (width n)^3 = summand c n := by
  have hp := (width_range n).1
  unfold scaleCost summand
  field_simp

theorem finite_series (c : ℝ) : (∑' n : ℕ, ENNReal.ofReal (summand c n)) ≠ ⊤ := by
  have hh (k : ℕ) : Summable (fun n : ℕ => (n:ℝ)^k * width n) :=
    summable_pow_mul_geometric_of_norm_lt_one k (by norm_num)
  have hs : Summable (summand c) := by
    refine (((hh 2).add (((hh 1).mul_left 4).add ((hh 0).mul_left 4))).mul_left
      ((2/c)^2)).congr ?_
    intro n
    simp only [summand]
    ring
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by unfold summand width; positivity) hs]
  exact ENNReal.ofReal_ne_top

def density (Ω : Set (V d)) (r C c : ℝ) (z : State d) : ℝ≥0∞ :=
  ∑' n : ℕ, (region Ω r C (width n)).indicator (fun _ => ENNReal.ofReal (scaleCost c n)) z

theorem density_measurable (Ω : Set (V d)) (r C c : ℝ) :
    Measurable (density Ω r C c) :=
  Measurable.tsum fun n => measurable_const.indicator (region_measurable Ω r C (width n))

theorem density_finite (hΩ : Domain Ω) (hb : Bounds Ω r C M) (hc : 0 < c) :
    (∫⁻ z, density Ω r C c z ∂liouville Ω) ≠ ⊤ := by
  obtain ⟨K,hK,hh⟩ := region_bound hΩ hb
  unfold density
  rw [lintegral_tsum (fun n =>
    (measurable_const.indicator (region_measurable Ω r C (width n))).aemeasurable)]
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hK (finite_series c)) ?_
  rw [← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro n
  dsimp only
  rw [lintegral_indicator_const (region_measurable _ _ _ _)]
  obtain ⟨hp,hl⟩ := width_range n
  refine (mul_le_mul_right (hh _ hp.le hl) _).trans_eq ?_
  rw [mul_left_comm,← ENNReal.ofReal_mul (by unfold scaleCost; positivity),scale_integral hc]

theorem density_dominates {z : State d} {a : ℝ} (hc : 0 < c) (ha : a ∈ Ioc (0 : ℝ) 1)
    (hz : ∀ n, a ≤ width n → z ∈ region Ω r C (width n)) :
    ENNReal.ofReal ((weight a / (c*a))^2) ≤ density Ω r C c z := by
  obtain ⟨n,hl,hu,hw⟩ := scale ha
  unfold density
  refine le_trans ?_ (le_tsum _ n)
  rw [indicator_of_mem (hz n hl)]
  have hp := ha.1
  have hn := (width_range n).1
  have hg := weight_ge ha
  apply ENNReal.ofReal_le_ofReal
  unfold scaleCost
  apply pow_le_pow_left₀ (div_nonneg (by linarith) (by positivity))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ ((n:ℝ)+2) * (c*(2*a)) := by gcongr
    _ = _ := by ring

end Charge
end Weyl
