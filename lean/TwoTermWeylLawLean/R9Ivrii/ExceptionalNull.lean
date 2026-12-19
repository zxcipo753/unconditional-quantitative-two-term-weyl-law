module
public import TwoTermWeylLawLean.R9Ivrii.Wandering

/-! ## Unconditional exceptional-set theorem, §18.3

Use compact coordinate windows on the full boundary unit bundle and
the canonical density, then transfer nullity to the measures in
SpecGate. No hypothesis of global invariance or convexity is needed. -/

public section
noncomputable section
open Set MeasureTheory TopologicalSpace
open scoped ContDiff
namespace Ivrii

variable {d : ℕ} {Ω : Set (E d)}

theorem accumulating_surface_zero (h : Domain ∞ Ω) :
    μH[((2*d-2 : ℕ) : ℝ)] (accumulatingSection Ω) = 0 := by
  apply measure_mono_null (accumulating_avoiding h)
  apply measure_iUnion_null
  intro V
  apply measure_iUnion_null
  intro N
  exact h.wandering_surface_null
    (h.avoiding_measurable (isOpen_of_mem_countableBasis V.prop).measurableSet N)
    (fun _ hz => hz.1) (h.avoiding_disjoint V N)

theorem accumulating_section_zero (h : Domain ∞ Ω) :
    sectionMeasure Ω (accumulatingSection Ω) = 0 := by
  apply withDensity_absolutelyContinuous
  exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self (accumulating_surface_zero h)

theorem accumulations_null (hd : 2 ≤ d) (h : Domain ∞ Ω) :
    flowMeasure Ω (accumulations Ω) = 0 :=
  accumulating_flow_null hd h (accumulating_section_zero h)

theorem exceptional_null (hd : 2 ≤ d) (h : Domain ∞ Ω) :
    flowMeasure Ω (exceptional Ω) = 0 :=
  (exceptional_null_iff hd h).mpr (accumulations_null hd h)

/-- The remaining mathematical assertion for Theorem A is finite-order
detection at periodic states for q ≥ 3, including repeated orbits. -/
theorem theoremA_iff_detection :
    TheoremA ↔ ∀ d : ℕ, 2 ≤ d → ∀ Ω : Set (E d), Domain ∞ Ω →
      ∀ q : ℕ, 3 ≤ q → ∀ z ∈ fixed Ω q, ∃ k, Detected Ω q z k := by
  rw [theoremA_iff]
  exact ⟨fun hh d hd Ω h => (hh d hd Ω h).1,
    fun hh d hd Ω h => ⟨hh d hd Ω h,exceptional_null hd h⟩⟩

end Ivrii
