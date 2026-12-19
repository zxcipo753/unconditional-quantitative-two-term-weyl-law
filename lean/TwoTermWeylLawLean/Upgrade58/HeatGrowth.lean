module
public import TwoTermWeylLawLean.Upgrade58.CountGrowth
public import TwoTermWeylLawLean.Upgrade58.WindowFree
public import TwoTermWeylLawLean.Upgrade58.HeatDifference
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet Real Asymptotics

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}


theorem heat_bulk (hΩ : Domain Ω) (hD : MeasurableSet D) (ht : T.IsSymmetric)
    (hS : Realization Ω D T S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℝ in atTop,
      Summable (heatTerm S (r^2)⁻¹) ∧ ∑' i, heatTerm S (r^2)⁻¹ i ≤ C*r^d := by
  obtain ⟨B,hB,h⟩ := count_growth hΩ hD ht hS
  have hg : ∀ᶠ r : ℝ in atTop, ∑ _i ∈ lowSet hS .closed r, (1 : ℝ) ≤ B*r^d := by
    filter_upwards [h] with r hr
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one,low_count hS]
    exact hr _
  simpa only [mul_one] using heat_growth hS (w := fun _ => 1) (fun _ => zero_le_one) hB hg

theorem heat_wall (hΩ : Domain Ω) (hD : MeasurableSet D)
    (hS : Realization Ω D T S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℝ in atTop,
      Summable (fun i => heatTerm S (r^2)⁻¹ i * ‖wallVector hS i‖^2) ∧
      ∑' i, heatTerm S (r^2)⁻¹ i * ‖wallVector hS i‖^2 ≤ C*r^d := by
  obtain ⟨B,hB,h⟩ := cumulative_all hΩ hD hS .closed
  exact heat_growth hS (w := fun i => ‖wallVector hS i‖^2) (fun _ => sq_nonneg _) hB.le h

theorem heat_stability (hΩ : Domain Ω) (hD : MeasurableSet D)
    (ht : T.IsSymmetric) (hu : U.IsSymmetric)
    (hS : Realization Ω D T S) (hR : Realization Ω D U R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℝ in atTop,
      |(∑' i, heatTerm R (r^2)⁻¹ i) - (∑' i, heatTerm S (r^2)⁻¹ i)| ≤
        C*‖T-U‖*r^(d-2) := by
  obtain ⟨_,_,hs⟩ := heat_bulk hΩ hD ht hS
  obtain ⟨_,_,hr⟩ := heat_bulk hΩ hD hu hR
  obtain ⟨A,hA,ha⟩ := heat_wall hΩ hD hS
  obtain ⟨B,hB,hb⟩ := heat_wall hΩ hD hR
  refine ⟨max A B,le_max_of_le_left hA,?_⟩
  filter_upwards [hs,hr,ha,hb,eventually_gt_atTop 0] with r hs' hr' ha' hb' hp
  have aux {x K : ℝ} (hx : x ≤ K*r^d) (hk : K ≤ max A B) :
      (r^2)⁻¹*‖T-U‖*x ≤ max A B*‖T-U‖*r^(d-2) := by
    refine (mul_le_mul_of_nonneg_left (hx.trans (mul_le_mul_of_nonneg_right hk (by positivity)))
      (by positivity : 0 ≤ (r^2)⁻¹*‖T-U‖)).trans_eq ?_
    have he : r^d = r^(d-2)*r^2 := (pow_sub_mul_pow _ hΩ.1).symm
    rw [he]
    field_simp
  rw [abs_sub_le_iff]
  refine ⟨(heat_difference hΩ ht hS hR (by positivity) hs'.1 hr'.1 hb'.1).trans
    (aux hb'.2 (le_max_right _ _)),?_⟩
  have hh := heat_difference hΩ hu hR hS (by positivity) hr'.1 hs'.1 ha'.1
  rw [norm_sub_rev U T] at hh
  exact hh.trans (aux ha'.2 (le_max_left _ _))

end Weyl.Upgrade58.NonlocalRobinTraceNorm

