module
public import TwoTermWeylLawLean.R9Ivrii.FormalData
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! ## Dimension and nullity under suspension (§§18.3–4)
The upper bound for the flow uses arbitrary real flight times as an overestimate.
It does not require any measurability or uniform lower bound on the roof function. -/

public section
noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal ContDiff
namespace Ivrii

variable {d k : ℕ} {Ω : Set (E d)} {S M : Set (State d)}

theorem dimH_image_bound {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {U : Set X} {p : X → State d}
    (hp : DifferentiableOn ℝ p U) :
    dimH (p '' U) ≤ (Module.finrank ℝ X : ℝ≥0∞) := by
  calc
    _ ≤ dimH U := hp.dimH_image_le
    _ ≤ dimH (univ : Set X) := dimH_mono (subset_univ _)
    _ = _ := Real.dimH_univ_eq_finrank X

theorem Covered.dimension (h : Covered k M S) : dimH S ≤ (k : ℝ≥0∞) := by
  obtain ⟨U, p, hp, hs⟩ := h
  refine (dimH_mono hs).trans ?_
  rw [dimH_iUnion]
  refine iSup_le fun i => ?_
  simpa only [E, finrank_euclideanSpace_fin] using
    dimH_image_bound ((hp i).1.2.1.differentiableOn (by simp))

@[expose] def along (w : State d × ℝ) : State d := state (ray w.1 w.2) (vel w.1)

theorem along_smooth : ContDiff ℝ ∞ (along (d := d)) := by
  have h : ContDiff ℝ ∞ (fun w : State d × ℝ => w.1.ofLp) :=
    WithLp.contDiff_ofLp.comp contDiff_fst
  exact WithLp.contDiff_toLp.comp
    ((h.fst.add (contDiff_snd.smul h.snd)).prodMk h.snd)

theorem Covered.suspended_dimension (h : Covered k M S) :
    dimH (suspend Ω S) ≤ ((k+1 : ℕ) : ℝ≥0∞) := by
  obtain ⟨U, p, hp, hs⟩ := h
  let F (i : ℕ) := fun w : E k × ℝ => along (p i w.1, w.2)
  have hsub : suspend Ω S ⊆ ⋃ i, F i '' (U i ×ˢ (univ : Set ℝ)) := by
    rintro w ⟨z, hz, t, _, rfl⟩
    obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.mp (hs hz)
    exact mem_iUnion.mpr ⟨i, (x,t), ⟨hx, mem_univ _⟩, rfl⟩
  refine (dimH_mono hsub).trans ?_
  rw [dimH_iUnion]
  refine iSup_le fun i => ?_
  have hf : ContDiffOn ℝ ∞ (F i) (U i ×ˢ (univ : Set ℝ)) :=
    along_smooth.comp_contDiffOn
      (((hp i).1.2.1.comp contDiff_fst.contDiffOn (fun x (hx : x ∈ U i ×ˢ (univ : Set ℝ)) => hx.1)).prodMk
        contDiff_snd.contDiffOn)
  simpa only [E, Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self] using
    dimH_image_bound (hf.differentiableOn (by simp))

theorem section_null_of_dim (hd : 2 ≤ d) (h : dimH S ≤ ((2*d-3 : ℕ) : ℝ≥0∞)) :
    sectionMeasure Ω S = 0 := by
  have lt : dimH S < (((2*d-2 : ℕ) : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_natCast]
    exact h.trans_lt (Nat.cast_lt.mpr (by omega))
  apply withDensity_absolutelyContinuous
  apply Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  simpa only [NNReal.coe_natCast] using hausdorffMeasure_of_dimH_lt lt

theorem flow_null_of_dim (hd : 2 ≤ d) (h : dimH S ≤ ((2*d-2 : ℕ) : ℝ≥0∞)) :
    flowMeasure Ω S = 0 := by
  have lt : dimH S < (((2*d-1 : ℕ) : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_natCast]
    exact h.trans_lt (Nat.cast_lt.mpr (by omega))
  apply Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  simpa only [NNReal.coe_natCast] using hausdorffMeasure_of_dimH_lt lt

/-- A cover of just the collision section suffices for *both* null assertions. -/
theorem Covered.nullity (hd : 2 ≤ d) (h : Covered (2*d-3) (sectionSpace Ω) S) :
    sectionMeasure Ω S = 0 ∧ flowMeasure Ω (suspend Ω S) = 0 := by
  refine ⟨section_null_of_dim hd h.dimension, flow_null_of_dim hd ?_⟩
  simpa only [show 2*d-3+1 = 2*d-2 by omega] using h.suspended_dimension (Ω := Ω)

theorem ivrii_of_cover (hd : 2 ≤ d)
    (h : Covered (2*d-3) (sectionSpace Ω) (periodic Ω)) : IvriiNull Ω :=
  h.nullity hd

end Ivrii
