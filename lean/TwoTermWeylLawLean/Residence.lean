module

public import TwoTermWeylLawLean.VariationBound

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Collar

open Impact

variable {d : ℕ} {Ω : Set (V d)} {o : Orbit d} {z : State d} {s t C r a : ℝ} {M : ℝ≥0∞}

/-- A near miss suffices. There need not be a hit in this interval. -/
theorem residence (ho : IsOpen Ω) (h : Regular Ω z o) (hb : Bounds Ω r C M)
    (ha : 0 ≤ a) (hr : a^2 + a ≤ r) (hs : flow Ω s z ∈ thin Ω (a^2) a)
    (ht : t ∈ Icc s (s+a)) :
    flow Ω t z ∈ thin Ω ((2+C)*a^2) ((1+C)*a) := by
  have h₁ : sd Ω (flow Ω s z).1 ≤ a^2 := hs.1
  have h₂ : incidence Ω (flow Ω s z) ≤ a := hs.2
  have hx (u : ℝ) (hu : u ∈ Icc s (s+a)) : sd Ω (flow Ω u z).1 ≤ r := by
    linarith [hu.2,distance_growth ho h hu.1]
  have hh (u : ℝ) (hu : u ∈ Icc s (s+a)) : flow Ω u z ∈ thin Ω r ((1+C)*a) := by
    have h₃ := incidence_growth ho h hb hu.1 (fun w hw => hx w (Icc_subset_Icc le_rfl hu.2 hw))
    have h₄ := mul_le_mul_of_nonneg_left (show u-s ≤ a by linarith [hu.2]) hb.positive.le
    exact ⟨hx u hu,by linarith⟩
  have h₄ := depth_growth ho h hb ht.1 (fun w hw => hh w (Icc_subset_Icc le_rfl ht.2 hw))
  have h₅ := mul_le_mul_of_nonneg_left (show t-s ≤ a by linarith [ht.2])
    (mul_nonneg (add_pos one_pos hb.positive).le ha)
  exact ⟨by linarith,(hh t ht).2⟩

/-- Visits include all and only complete regular initial data meeting
the two inequalities together at some real time of the closed interval. -/
def visits (Ω : Set (V d)) (A B a : ℝ) : Set (State d) :=
  {z | (∃ o, Regular Ω z o) ∧ ∃ s ∈ Icc A B, flow Ω s z ∈ thin Ω (a^2) a}

theorem visits_le (hΩ : Domain Ω) (hb : Bounds Ω r C M) (A B : ℝ)
    (ha : 0 ≤ a) (hr : a^2 + a ≤ r) :
    ENNReal.ofReal a * liouville Ω (visits Ω A B a) ≤
      liouville Ω (thin Ω ((2+C)*a^2) ((1+C)*a)) * ENNReal.ofReal (B+a-A) := by
  apply visit_bound hΩ (thin_measurable _ _ _)
  rintro z ⟨⟨o,h⟩,s,hs,hh⟩
  exact ⟨s,hs,fun _ ht => residence hΩ.2.2.1 h hb ha hr hh ht⟩

end Collar
end Weyl
