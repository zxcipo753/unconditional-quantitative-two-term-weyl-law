module

public import TwoTermWeylLawLean.ChargeScale

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Charge

theorem weighted_squares (s : Finset ℕ) (a w : ℕ → ℝ) (ha : ∀ i, 0 < a i) :
    (∑ i ∈ s, w i)^2 ≤ (∑ i ∈ s, a i) * ∑ i ∈ s, (w i / a i)^2 * a i := by
  have he (i : ℕ) : Real.sqrt (a i) * ((w i / a i) * Real.sqrt (a i)) = w i := by
    rw [mul_left_comm,← sq,Real.sq_sqrt (ha i).le,div_mul_cancel₀ _ (ha i).ne']
  simpa only [he, mul_pow, Real.sq_sqrt (ha _).le] using Finset.sum_mul_sq_le_sq_mul_sq s
    (fun i => Real.sqrt (a i)) (fun i => (w i / a i) * Real.sqrt (a i))

/-- Bound a squared sum by the integral of a common majorant over
disjoint intervals. Neither the intervals nor their number are fixed
independently of the path. -/
theorem interval_cost (s : Finset ℕ) (a w : ℕ → ℝ) (ha : ∀ i, 0 < a i)
    (B : ℕ → Set ℝ) (hd : (s : Set ℕ).PairwiseDisjoint B)
    (hm : ∀ i ∈ s, MeasurableSet (B i)) (hl : ∀ i ∈ s, volume (B i) = ENNReal.ofReal (a i))
    (J : Set ℝ) (hs : ∀ i ∈ s, B i ⊆ J)
    (f : ℝ → ℝ≥0∞) (hf : ∀ i ∈ s, ∀ t ∈ B i, ENNReal.ofReal ((w i / a i)^2) ≤ f t) :
    ENNReal.ofReal ((∑ i ∈ s, w i)^2) ≤ volume J * ∫⁻ t in J, f t := by
  have hsub : (⋃ i ∈ s, B i) ⊆ J := iUnion₂_subset hs
  refine (ENNReal.ofReal_le_ofReal (weighted_squares s a w ha)).trans ?_
  rw [ENNReal.ofReal_mul (Finset.sum_nonneg fun i _ => (ha i).le)]
  apply mul_le_mul'
  · rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => (ha i).le)]
    refine le_trans ?_ (measure_mono hsub)
    rw [measure_biUnion_finset hd hm]
    exact le_of_eq (Finset.sum_congr rfl fun i hi => (hl i hi).symm)
  · rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (ha i).le)]
    refine le_trans ?_ (lintegral_mono_set hsub)
    rw [lintegral_biUnion_finset hd hm]
    apply Finset.sum_le_sum
    intro i hi
    rw [ENNReal.ofReal_mul (sq_nonneg _),← hl i hi,← setLIntegral_const]
    exact setLIntegral_mono' (hm _ hi) (hf _ hi)

end Charge
end Weyl
