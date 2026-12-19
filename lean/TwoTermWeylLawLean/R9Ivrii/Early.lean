module
public import TwoTermWeylLawLean.R9Ivrii.Boundary

/-! ## Unconditional nullity for two collisions on arbitrary smooth tables

In particular this handles the planar and spatial cases without any
hypothesis on convexity or the order of a jet. -/

public section
noncomputable section
open Set MeasureTheory
open scoped ENNReal ContDiff
namespace Ivrii

variable {d : ℕ} {Ω : Set (E d)}

theorem Domain.two_bounds (h : Domain ∞ Ω) :
    DimensionBounds (d-1) (fixed Ω 2) := by
  let p := fun x => state x (normal Ω x)
  have hp : DifferentiableOn ℝ p (frontier Ω) :=
    (WithLp.contDiff_toLp.differentiable (n := 1) one_ne_zero).comp_differentiableOn
      (differentiableOn_id.prodMk h.normal_differentiable)
  apply (h.boundary_bounds.image hp).mono
  intro z hz
  exact ⟨pos z, hz.1.1.1, by simp only [p, ← two_normal h hz, eta_state]⟩

theorem Domain.two_dimensions (hd : 2 ≤ d) (h : Domain ∞ Ω) :
    dimH (fixed Ω 2) ≤ ((d-1 : ℕ) : ℝ≥0∞) ∧
    dimH (suspend Ω (fixed Ω 2)) ≤ (d : ℝ≥0∞) :=
  ⟨h.two_bounds.1, by simpa only [show d-1+1 = d by omega] using h.two_bounds.flow (Ω := Ω)⟩

theorem Domain.two_null (hd : 2 ≤ d) (h : Domain ∞ Ω) :
    sectionMeasure Ω (fixed Ω 2) = 0 ∧ flowMeasure Ω (suspend Ω (fixed Ω 2)) = 0 := by
  obtain ⟨hs, hf⟩ := h.two_dimensions hd
  exact ⟨section_null_of_dim hd (hs.trans (Nat.cast_le.mpr (by omega))),
    flow_null_of_dim hd (hf.trans (Nat.cast_le.mpr (by omega)))⟩

theorem planar_two (Ω : Set (E 2)) (h : Domain ∞ Ω) :
    sectionMeasure Ω (fixed Ω 2) = 0 ∧ flowMeasure Ω (suspend Ω (fixed Ω 2)) = 0 :=
  h.two_null (by decide)

theorem spatial_two (Ω : Set (E 3)) (h : Domain ∞ Ω) :
    sectionMeasure Ω (fixed Ω 2) = 0 ∧ flowMeasure Ω (suspend Ω (fixed Ω 2)) = 0 :=
  h.two_null (by decide)

/-- For all remaining periods it is enough to prove pointwise finite
order. There is no uniformity requirement over q or over points. -/
theorem nullity_from_three (hd : 2 ≤ d) (h : Domain ∞ Ω)
    (hjets : ∀ q : ℕ, 3 ≤ q → ∀ z ∈ fixed Ω q, ∃ k, Detected Ω q z k) : IvriiNull Ω := by
  have hall : DimensionBounds (2*d-3) (periodic Ω) := by
    apply DimensionBounds.iUnion
    intro i
    by_cases hi : 3 ≤ i+1
    · exact fixed_bounds Ω _ (hjets _ hi)
    rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
    · apply fixed_bounds
      rw [fixed_one_empty]
      exact fun _ hz => hz.elim
    · exact ⟨h.two_bounds.1.trans (Nat.cast_le.mpr (by omega)),
        h.two_bounds.2.trans (Nat.cast_le.mpr (by omega))⟩
  exact ⟨section_null_of_dim hd hall.1, flow_null_of_dim hd
    (hall.flow.trans (Nat.cast_le.mpr (by omega)))⟩

theorem nullity_at_finite_regularity {q N : ℕ} (hd : 2 ≤ d)
    (h : Bounds d q N (↑(N+1))) (ho : Domain (↑(N+1)) Ω) :
    sectionMeasure Ω (fixed Ω q) = 0 := by
  apply section_null_of_dim hd
  apply (fixed_bounds Ω q ?_).1
  intro z hz
  obtain ⟨k, _, hk⟩ := h Ω ho z hz
  exact ⟨k, hk⟩

end Ivrii
