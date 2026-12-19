module
public import TwoTermWeylLawLean.R8OrderedGap

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Riesz
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

def discrepancy (S R : Spectrum d) (c : Cut) (x : ℝ) :=
  |counting S c x - counting R c x|

theorem discrepancy_int (hS : Realization Ω D T S) (hR : Realization Ω D U R)
    (c : Cut) {s t : ℝ} (h : s^2 ≤ t^2) :
    IntegrableOn (discrepancy S R c) (Ioc (s^2) (t^2)) :=
  ((primitive hS c h).1.sub (primitive hR c h).1).abs

theorem discrepancy_bound (hΩ : Domain Ω) (ht : T.IsSymmetric) (hu : U.IsSymmetric)
    (hS : Realization Ω D T S) (hR : Realization Ω D U R)
    (c : Cut) {s t : ℝ} (h : s^2 ≤ t^2) :
    (∫ x in Ioc (s^2) (t^2), discrepancy S R c x) ≤
      ‖T-U‖ * (bandMass hS (lowSet hS .closed t) + 2*bandMass hR (lowSet hR .closed t)) := by
  have hv := symm_upper ht U
  obtain ⟨P,hP⟩ := realization hΩ D hv
  obtain ⟨ha,hb⟩ := ordered_gap hΩ ht hv hS hP (fun x => (upper_cost T U x).1) c h
  obtain ⟨he,hf⟩ := ordered_gap hΩ hu hv hR hP (fun x => (upper_cost T U x).2) c h
  have hi := (primitive hP c h).1
  have hj := (primitive hS c h).1.sub hi
  have hk := (primitive hR c h).1.sub hi
  refine (integral_mono (discrepancy_int hS hR c h) (hj.add hk) fun x => ?_).trans ?_
  · simp only [discrepancy,Pi.add_apply,Pi.sub_apply]
    exact abs_le.mpr ⟨by linarith [ha x],by linarith [he x]⟩
  simp only [Pi.add_apply]
  rw [integral_add hj hk]
  exact (add_le_add hb hf).trans_eq (by ring)

/-- Uniform over the lower endpoint and either convention. -/
theorem count_integral (hΩ : Domain Ω) (hD : MeasurableSet D)
    (ht : T.IsSymmetric) (hu : U.IsSymmetric)
    (hS : Realization Ω D T S) (hR : Realization Ω D U R) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop, ∀ c : Cut, ∀ s : ℝ, s^2 ≤ t^2 →
      (∫ x in Ioc (s^2) (t^2), discrepancy S R c x) ≤ C*‖T-U‖*t^d := by
  obtain ⟨A,hA,ha⟩ := cumulative_all hΩ hD hS .closed
  obtain ⟨B,hB,hb⟩ := cumulative_all hΩ hD hR .closed
  refine ⟨A+2*B,by positivity,?_⟩
  filter_upwards [ha,hb] with t h₁ h₂
  intro c s hs
  refine (discrepancy_bound hΩ ht hu hS hR c hs).trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂
    (by norm_num : (0:ℝ) ≤ 2))) (norm_nonneg _)).trans_eq (by ring)

end Weyl.Riesz
