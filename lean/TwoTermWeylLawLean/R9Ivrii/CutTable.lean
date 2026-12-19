module
public import TwoTermWeylLawLean.R9Ivrii.CutReduction

/-! ## All-period measure, dimension and covering conclusions with exceptional patches -/

public section
noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal
namespace Ivrii

variable {n : ℕ} {Ω : Set (E (n+1))}
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {ι : Type} [Countable ι]

theorem table_off_cuts (hn : 1 ≤ n) (h : Domain ∞ Ω) (g : ι → E (n+1) → Y)
    (hm : ∀ a ∈ frontier Ω, (∀ j, ¬CutAt Ω (g j) a) → InfinitePatch Ω a ∨ PlanePatch Ω a) :
    IvriiNull Ω ∧ flowMeasure Ω (exceptional Ω) = 0 ∧
    Covered (2*(n+1)-3) (sectionSpace Ω) (periodic Ω) ∧
    Covered (2*(n+1)-2) (phase Ω) (periodicFlow Ω) ∧
    dimH (periodic Ω) ≤ ((2*(n+1)-3 : ℕ) : ℝ≥0∞) ∧
    dimH (periodicFlow Ω) ≤ ((2*(n+1)-2 : ℕ) : ℝ≥0∞) := by
  apply periodic_consequences (by omega) h
  apply periodic_cover_off_cuts h g
  intro q z hz hc
  apply detected_infinite_interior hn h hz
  intro i _ hi
  have hr : Regular Ω (i+1) z := ⟨hz.1.1,fun j hj => hz.1.2 j (by omega)⟩
  exact hm _ (hr.section h).1 (hc _ (by omega))

theorem table_off_countable (hn : 1 ≤ n) (h : Domain ∞ Ω)
    (S : Set (E (n+1))) (hs : S.Countable)
    (hm : ∀ a ∈ frontier Ω, a ∉ S → InfinitePatch Ω a ∨ PlanePatch Ω a) :
    IvriiNull Ω ∧ flowMeasure Ω (exceptional Ω) = 0 ∧
    Covered (2*(n+1)-3) (sectionSpace Ω) (periodic Ω) ∧
    Covered (2*(n+1)-2) (phase Ω) (periodicFlow Ω) ∧
    dimH (periodic Ω) ≤ ((2*(n+1)-3 : ℕ) : ℝ≥0∞) ∧
    dimH (periodicFlow Ω) ≤ ((2*(n+1)-2 : ℕ) : ℝ≥0∞) := by
  let _ : Countable S := hs.to_subtype
  apply table_off_cuts hn h (fun j : S => fun a => a - j.val)
  intro a ha hc
  exact hm a ha fun h' => hc ⟨a,h'⟩ (point_cut Ω (by omega) a)

end Ivrii
