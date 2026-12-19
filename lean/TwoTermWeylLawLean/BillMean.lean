module

public import TwoTermWeylLawLean.PathCost

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Charge

open Impact

variable {d : ℕ} {Ω : Set (V d)} {g : State d → ℝ≥0∞}

theorem bill_measurable (ho : IsOpen Ω) (hg : Measurable g) (T : ℝ) :
    Measurable (bill Ω g T) :=
  Measurable.lintegral_prod_right (hg.comp (flow_joint ho))

theorem bill_mean (hΩ : Domain Ω) (hg : Measurable g) (T : ℝ) :
    (∫⁻ z, bill Ω g T z ∂liouville Ω) =
      (∫⁻ z, g z ∂liouville Ω) * ENNReal.ofReal (T+1) := by
  have : IsFiniteMeasure (liouville Ω) := finite_liouville hΩ.2.2.2.1
  have hh (t : ℝ) := (flow_preserving hΩ t).lintegral_comp hg
  unfold bill
  rw [lintegral_lintegral_swap (f := fun z t => g (flow Ω t z)) (hg.comp (flow_joint hΩ.2.2.1)).aemeasurable,
    lintegral_congr hh,setLIntegral_const,Real.volume_Ico,sub_zero]

def portion (Ω : Set (V d)) (g : State d → ℝ≥0∞) (n : ℕ) (z : State d) :=
  ENNReal.ofReal (2/((n:ℝ)+2)) * bill Ω g (n+1) z

theorem portion_measurable (ho : IsOpen Ω) (hg : Measurable g) (n : ℕ) :
    Measurable (portion Ω g n) :=
  measurable_const.mul (bill_measurable ho hg _)

theorem portion_mean (hΩ : Domain Ω) (hg : Measurable g) (n : ℕ) :
    (∫⁻ z, portion Ω g n z ∂liouville Ω) = ENNReal.ofReal 2 * ∫⁻ z, g z ∂liouville Ω := by
  unfold portion
  rw [lintegral_const_mul _ (bill_measurable hΩ.2.2.1 hg _),bill_mean hΩ hg,
    mul_comm (∫⁻ z, g z ∂liouville Ω),← mul_assoc,← ENNReal.ofReal_mul (by positivity),
    show (n:ℝ)+1+1 = (n:ℝ)+2 by ring,div_mul_cancel₀ _ (by positivity)]

theorem total_mean (hΩ : Domain Ω) (hg : Measurable g) (L : ℕ) :
    (∫⁻ z, (ENNReal.ofReal (2*(L:ℝ)) + ∑ n ∈ Finset.range L, portion Ω g n z) ∂liouville Ω) =
      (ENNReal.ofReal 2 * (liouville Ω univ + ∫⁻ z, g z ∂liouville Ω)) * L := by
  rw [lintegral_add_left measurable_const,lintegral_const,
    lintegral_finsetSum _ (fun n _ => portion_measurable hΩ.2.2.1 hg n)]
  simp only [portion_mean hΩ hg,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_natCast]
  ring

end Charge
end Weyl
