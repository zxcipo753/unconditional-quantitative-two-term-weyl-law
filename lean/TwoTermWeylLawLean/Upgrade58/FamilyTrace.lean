module
public import TwoTermWeylLawLean.Upgrade58.TracePatch
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal

namespace Weyl.Boundary
open Dirichlet
variable {d : ℕ} {Ω U V' : Set (V d)}

def FamilyBound (Ω U : Set (V d)) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (v : ℕ → traceGraph Ω) (I : Finset ℕ) (M : ℝ), 0 ≤ M →
    (∀ᵐ x ∂dx Ω, ∑ i ∈ I, ‖(v i).val.1 none x‖^2 ≤ M) →
    ∑ i ∈ I, (∫ x in U, ‖(v i).val.2 x‖^2 ∂area Ω) ≤ C*M

theorem Patch.family (hΩ : Domain Ω) (h : Patch Ω U) : FamilyBound Ω U := by
  have := finite_dx hΩ.2.2.2.1
  obtain ⟨B,C,hB,hC,h⟩ := h
  refine ⟨C*B,by positivity,fun v I M hM hm => ?_⟩
  let A := ∑ i ∈ I, ‖(v i).val.1‖^2
  have ht : Tendsto (fun t : ℝ => C * (A/t + B*M)) atTop (𝓝 (C*B*M)) := by
    simpa only [zero_add,mul_assoc] using
      (((tendsto_const_nhds (x := A)).div_atTop (show Tendsto (fun r : ℝ => r) atTop atTop from tendsto_id)).add_const
        (B*M)).const_mul C
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht'
  obtain ⟨S,hS,hs,hu⟩ := h t ht'
  have hp : 0 < t := by linarith
  have hb : ∑ i ∈ I, ‖piece S ((v i).val.1 none)‖^2 ≤ B/t*M := by
    simp_rw [piece_sq hS]
    have hi (i) (_ : i ∈ I) : Integrable (fun x => ‖(v i).val.1 none x‖^2) ((dx Ω).restrict S) :=
      (Lp.memLp _).norm.integrable_sq.restrict
    rw [← integral_finsetSum I hi]
    refine (integral_mono_ae (integrable_finsetSum I hi) (integrable_const M)
      (ae_restrict_of_ae hm)).trans ?_
    rw [setIntegral_const,smul_eq_mul]
    exact mul_le_mul_of_nonneg_right hs hM
  refine (Finset.sum_le_sum (s := I) (fun i _ => hu (v i))).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) hC.le
  exact (mul_le_mul_of_nonneg_left hb hp.le).trans_eq (by field_simp)

theorem FamilyBound.mono (h : FamilyBound Ω U) (hs : V' ⊆ U) :
    FamilyBound Ω V' := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun v I M hM hm => le_trans ?_ (h v I M hM hm)⟩
  exact Finset.sum_le_sum fun i _ => integral_mono_measure (Measure.restrict_mono hs le_rfl)
    (Eventually.of_forall fun _ => sq_nonneg _) (Lp.memLp (v i).val.2).norm.integrable_sq.restrict

theorem FamilyBound.union (h : FamilyBound Ω U) (h' : FamilyBound Ω V') :
    FamilyBound Ω (U ∪ V') := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨B,hB,h'⟩ := h'
  refine ⟨C+B,by positivity,fun v I M hM hm => ?_⟩
  rw [add_mul]
  refine le_trans ?_ (add_le_add (h v I M hM hm) (h' v I M hM hm))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi := (Lp.memLp (v i).val.2).norm.integrable_sq
  rw [← integral_add_measure hi.restrict hi.restrict]
  exact integral_mono_measure (Measure.restrict_union_le _ _)
    (Eventually.of_forall fun _ => sq_nonneg _) (hi.restrict.add_measure hi.restrict)

/-- A finite family version of the trace bound. Sending the thickness
to zero removes all dependence on derivatives of the individual fields. -/
theorem family_trace (hΩ : Domain Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : ℕ → traceGraph Ω) (I : Finset ℕ) (M : ℝ), 0 ≤ M →
      (∀ᵐ x ∂dx Ω, ∑ i ∈ I, ‖(v i).val.1 none x‖^2 ≤ M) →
      ∑ i ∈ I, ‖(v i).val.2‖^2 ≤ C*M := by
  have hc := hΩ.2.2.2.1.isCompact_closure.of_isClosed_subset isClosed_frontier
    frontier_subset_closure
  have hd : FamilyBound Ω (frontier Ω) := by
    refine hc.induction_on (p := FamilyBound Ω) ?_
      (fun _ _ h g => g.mono h) (fun _ _ h g => h.union g) ?_
    · refine ⟨1,one_pos,fun v I M hM _ => ?_⟩
      simpa only [setIntegral_empty,Finset.sum_const_zero,one_mul] using hM
    · cases d with
      | zero => have := hΩ.1; omega
      | succ n =>
        intro y hy
        obtain ⟨U,hu,h⟩ := local_patch hΩ hy
        exact ⟨U,hu,h.family hΩ⟩
  obtain ⟨C,hC,h⟩ := hd
  refine ⟨C,hC,fun v I M hM hm => ?_⟩
  have he : (area Ω).restrict (frontier Ω) = area Ω := by
    rw [area,Measure.restrict_smul,Measure.restrict_restrict_of_subset Subset.rfl]
  simpa only [he,L2_sq] using h v I M hM hm

end Weyl.Boundary
