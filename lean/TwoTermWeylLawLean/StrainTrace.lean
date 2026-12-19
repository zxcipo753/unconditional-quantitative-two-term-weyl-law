module
public import TwoTermWeylLawLean.FluxComponent
public import TwoTermWeylLawLean.StrainSystems

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Strain
open Dirichlet Boundary Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω U : Set (V d)} {u : VectorField d}

theorem wall_control (hΩ : Domain Ω) (j : Fin d) : Flux.Control Ω (frontier Ω) j := by
  have hc := hΩ.2.2.2.1.isCompact_closure.of_isClosed_subset isClosed_frontier
    frontier_subset_closure
  refine hc.induction_on (p := fun S => Flux.Control Ω S j) ?_ ?_ ?_
    (fun _ hy => Flux.component hΩ hy j)
  · refine ⟨1,one_pos,fun u _ t ht => ?_⟩
    have h := strain_nonneg Ω u
    have h' := velocity_nonneg Ω u
    have ht' : 0 < t := by linarith
    rw [setIntegral_empty]; positivity
  · rintro S T hs ⟨C,hC,h⟩
    refine ⟨C,hC,fun u hu t ht => le_trans ?_ (h u hu t ht)⟩
    exact integral_mono_measure (Measure.restrict_mono hs le_rfl)
      (Eventually.of_forall fun _ => sq_nonneg _) (hu j).2.1.norm.integrable_sq.restrict
  · rintro S T ⟨C,hC,h⟩ ⟨B,hB,h'⟩
    refine ⟨C+B,by positivity,fun u hu t ht => ?_⟩
    have hi := (hu j).2.1.norm.integrable_sq
    rw [add_mul]
    refine le_trans ?_ (add_le_add (h u hu t ht) (h' u hu t ht))
    rw [← integral_add_measure hi.restrict hi.restrict]
    exact integral_mono_measure (Measure.restrict_union_le _ _)
      (Eventually.of_forall fun _ => sq_nonneg _) (hi.restrict.add_measure hi.restrict)

/-- Uniform trace control by the symmetric gradient alone, without requiring
the field to satisfy either of the mixed boundary conditions. -/
theorem trace (hΩ : Domain Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : VectorField d, allFields Ω u → ∀ t : ℝ, 1 ≤ t →
      (∫ x, Slip.wallMass u x ∂area Ω) ≤ C * (strain Ω u/t + t*velocityMass Ω u) := by
  have : Nonempty (Fin d) := ⟨⟨0,by have := hΩ.1; omega⟩⟩
  have h (j : Fin d) := wall_control hΩ j
  unfold Flux.Control at h
  choose C hC hc using h
  refine ⟨∑ i, C i,Finset.sum_pos (fun i _ => hC i) Finset.univ_nonempty,fun u hu t ht => ?_⟩
  have he : (area Ω).restrict (frontier Ω) = area Ω := by
    rw [area,Measure.restrict_smul,Measure.restrict_restrict_of_subset Subset.rfl]
  unfold Slip.wallMass
  rw [integral_finsetSum _ (fun i _ => (hu i).2.1.norm.integrable_sq),Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by simpa only [he] using hc i u hu t ht

end Weyl.Strain
