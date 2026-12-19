module
public import TwoTermWeylLawLean.R9Ivrii.Recurrence

/-! ## The two time directions and the exceptional set

The conditional result uses the measure map equation, not a hypothesis
that the exceptional set is null. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal
namespace Ivrii

variable {d : ℕ} {Ω : Set (E d)} {z : State d}

theorem accumulating_first (h : Domain ∞ Ω) (hz : z ∈ phase Ω) (ha : Accumulates Ω z) :
    z ∈ through (incoming Ω '' accumulatingSection Ω) := by
  have ht : Transverse Ω z := ha.1 0
  have hb : B Ω z ∈ accumulatingSection Ω := ⟨ht.next h hz.2,ha.tail⟩
  exact through_back (t := flight Ω z) ⟨B Ω z,hb,incoming_bounce h ht⟩

theorem accumulating_flow_null (hd : 2 ≤ d) (h : Domain ∞ Ω)
    (hs : sectionMeasure Ω (accumulatingSection Ω) = 0) :
    flowMeasure Ω (accumulations Ω) = 0 := by
  let S := through (incoming Ω '' accumulatingSection Ω)
  have hn : μH[((2*d-1 : ℕ) : ℝ)] S = 0 :=
    incoming_sweep_null hd h (fun _ hz => hz.1) hs
  have hr : μH[((2*d-1 : ℕ) : ℝ)] (reverseVel '' S) = 0 :=
    smooth_image_null (Nat.cast_nonneg _) hn fun _ _ =>
      reverseVel_smooth.contDiffAt.of_le (by simp)
  have hi : accumulations Ω ⊆ S ∪ reverseVel '' S := by
    rintro w ⟨hw,ha|ha⟩
    · exact Or.inl (accumulating_first h hw ha)
    · exact Or.inr ⟨_,accumulating_first h (reverseVel_phase hw) ha,reverseVel_twice w⟩
  apply Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  exact measure_mono_null hi (measure_union_null hn hr)

theorem exceptional_null_of_conservative (hd : 2 ≤ d) (h : Domain ∞ Ω)
    (hc : Conservative (regularMap Ω) (sectionMeasure Ω)) :
    flowMeasure Ω (exceptional Ω) = 0 :=
  (exceptional_null_iff hd h).mpr (accumulating_flow_null hd h (accumulatingSection_null h hc))

theorem exceptional_null_of_invariant (hd : 2 ≤ d) (h : Domain ∞ Ω)
    (hi : (sectionMeasure Ω).map (regularMap Ω) = sectionMeasure Ω) :
    flowMeasure Ω (exceptional Ω) = 0 :=
  (exceptional_null_iff hd h).mpr
    (accumulating_flow_null hd h (accumulatingSection_null_of_invariant h hi))

theorem theoremA_of_detection_and_invariance
    (hj : ∀ d : ℕ, 2 ≤ d → ∀ Ω : Set (E d), Domain ∞ Ω →
      ∀ q : ℕ, 3 ≤ q → ∀ z ∈ fixed Ω q, ∃ k, Detected Ω q z k)
    (hi : ∀ d : ℕ, 2 ≤ d → ∀ Ω : Set (E d), Domain ∞ Ω →
      (sectionMeasure Ω).map (regularMap Ω) = sectionMeasure Ω) : TheoremA :=
  theoremA_iff.mpr fun d hd Ω h => ⟨hj d hd Ω h,exceptional_null_of_invariant hd h (hi d hd Ω h)⟩

end Ivrii
