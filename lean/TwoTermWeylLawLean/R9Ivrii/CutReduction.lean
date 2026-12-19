module
public import TwoTermWeylLawLean.R9Ivrii.BoundaryCut

/-! ## Removing a countable family of transverse boundary constraints -/

public section
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace ENNReal
namespace Ivrii

variable {d : ℕ} {Ω : Set (E d)}
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {ι : Type} [Countable ι]

theorem periodic_cover_off_cuts (h : Domain ∞ Ω) (g : ι → E d → Y)
    (hd : ∀ q, ∀ z ∈ fixed Ω (q+1),
      (∀ i ≤ q+1, ∀ j, ¬CutAt Ω (g j) (pos ((B Ω)^[i] z))) →
      ∃ k, Detected Ω (q+1) z k) :
    Covered (2*d-3) (sectionSpace Ω) (periodic Ω) := by
  let T : ℕ ⊕ (ℕ × ι) → Set (State d)
    | .inl q => {z | z ∈ fixed Ω (q+1) ∧ ∃ k, Detected Ω (q+1) z k}
    | .inr (i,j) => {z | Regular Ω i z ∧ CutAt Ω (g j) (pos ((B Ω)^[i] z))}
  have ht : ∀ l, Covered (2*d-3) (sectionSpace Ω) (T l) := by
    rintro (q|⟨i,j⟩)
    · exact detected_cover h (q := q+1) (fun _ hx => hx.1) (fun _ hx => hx.2)
    · exact cut_cover h (g j) i
  apply (Covered.iUnion ht).mono
  intro z hz
  obtain ⟨q,hq⟩ := mem_iUnion.mp hz
  by_cases hc : ∃ i ≤ q+1, ∃ j, CutAt Ω (g j) (pos ((B Ω)^[i] z))
  · obtain ⟨i,hi,j,hg⟩ := hc
    exact mem_iUnion.mpr ⟨.inr (i,j),⟨hq.1.1,fun k hk => hq.1.2 k (hk.trans_le hi)⟩,hg⟩
  · exact mem_iUnion.mpr ⟨.inl q,hq,hd q z hq (fun i hi j hj => hc ⟨i,hi,j,hj⟩)⟩

theorem periodic_consequences (hd : 2 ≤ d) (h : Domain ∞ Ω)
    (hc : Covered (2*d-3) (sectionSpace Ω) (periodic Ω)) :
    IvriiNull Ω ∧ flowMeasure Ω (exceptional Ω) = 0 ∧
    Covered (2*d-3) (sectionSpace Ω) (periodic Ω) ∧
    Covered (2*d-2) (phase Ω) (periodicFlow Ω) ∧
    dimH (periodic Ω) ≤ ((2*d-3 : ℕ) : ℝ≥0∞) ∧
    dimH (periodicFlow Ω) ≤ ((2*d-2 : ℕ) : ℝ≥0∞) := by
  have hf : Covered (2*d-2) (phase Ω) (periodicFlow Ω) := by
    rw [show 2*d-2 = 2*d-3+1 by omega]
    exact hc.flow_cover h periodic_first
  exact ⟨ivrii_of_cover hd hc,exceptional_null hd h,hc,hf,hc.dimension,hf.dimension⟩

end Ivrii
