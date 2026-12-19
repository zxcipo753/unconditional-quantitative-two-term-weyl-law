module

public import TwoTermWeylLawLean.TracePair
public import TwoTermWeylLawLean.TraceDual

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Boundary
open Dirichlet

variable {d n : ℕ}

def Controlled (Ω S : Set (V d)) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ u : traceGraph Ω, ∀ t : ℝ, 1 ≤ t →
    (∫ x in S, ‖u.val.2 x‖^2 ∂area Ω) ≤ C * (‖u.val.1‖^2 / t + t * ‖u.val.1 none‖^2)

theorem Controlled.mono {Ω S T : Set (V d)} (h : Controlled Ω T) (hs : S ⊆ T) :
    Controlled Ω S := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun u t ht => le_trans ?_ (h u t ht)⟩
  exact integral_mono_measure (Measure.restrict_mono hs le_rfl)
    (Eventually.of_forall fun _ => sq_nonneg _) (Lp.memLp u.val.2).norm.integrable_sq.restrict

theorem Controlled.union {Ω S T : Set (V d)} (h : Controlled Ω S) (h' : Controlled Ω T) :
    Controlled Ω (S ∪ T) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨B,hB,h'⟩ := h'
  refine ⟨C+B,by positivity,fun u t ht => ?_⟩
  have hi := (Lp.memLp u.val.2).norm.integrable_sq
  rw [add_mul]
  refine le_trans ?_ (add_le_add (h u t ht) (h' u t ht))
  rw [← integral_add_measure hi.restrict hi.restrict]
  exact integral_mono_measure (Measure.restrict_union_le _ _)
    (Eventually.of_forall fun _ => sq_nonneg _) (hi.restrict.add_measure hi.restrict)

theorem local_control {Ω : Set (V (n+1))} (hΩ : Domain Ω)
    {y : V (n+1)} (hy : y ∈ frontier Ω) :
    ∃ U ∈ 𝓝[frontier Ω] y, Controlled Ω U := by
  obtain ⟨i,K,a,ρ,hk,hs,ha,hρ,hj,hw,he,hp⟩ := chart hΩ hy
  obtain ⟨k,C,hk',hk1,hC,h⟩ := local_test hΩ hk hj hs hρ he hp
  let U := frontier Ω ∩ closedBall y (ρ/2)
  have hu : U ⊆ K := fun _ hx =>
    he ⟨hx.1,closedBall_subset_closedBall (half_le_self hρ.le) hx.2⟩
  have hm : MeasurableSet U := isClosed_frontier.measurableSet.inter measurableSet_closedBall
  refine ⟨U,inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
    (closedBall_mem_nhds y (half_pos hρ))),C/a^2,by positivity,fun u t ht => ?_⟩
  let f := fun x => u.val.2 x * k x * weight Ω i x
  have hf : MemLp f 2 (area Ω) := by
    obtain ⟨M,hM⟩ := hΩ.2.2.2.1.isCompact_closure.exists_bound_of_continuousOn
      hk'.continuous.continuousOn
    apply MemLp.of_le_mul (Lp.memLp u.val.2)
      (((Lp.memLp u.val.2).aestronglyMeasurable.mul
        hk'.continuous.aestronglyMeasurable).mul (weight_meas Ω i).aestronglyMeasurable) (c := M)
    filter_upwards [wall_ae Ω,weight_bound hΩ i] with x hx hw'
    change ‖u.val.2 x * k x * weight Ω i x‖ ≤ _
    rw [norm_mul,norm_mul,mul_comm M]
    exact (mul_le_of_le_one_right (by positivity) hw').trans
      (mul_le_mul_of_nonneg_left (hM x hx.1) (norm_nonneg _))
  have hh := dual_estimate hΩ hk hj (hf.restrict K) (D :=
    C * (‖u.val.1‖^2 / t + t * ‖u.val.1 none‖^2)) (by positivity) (h u t ht)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),← integral_mul_const]
  refine le_trans ?_ hh
  refine le_trans (b := ∫ x in U, ‖f x‖ ^ 2 ∂area Ω) ?_
    (integral_mono_measure (Measure.restrict_mono hu le_rfl)
      (Eventually.of_forall fun _ => sq_nonneg _) hf.norm.integrable_sq.restrict)
  refine integral_mono_ae ((Lp.memLp u.val.2).norm.integrable_sq.restrict.mul_const _)
    hf.norm.integrable_sq.restrict ?_
  filter_upwards [ae_restrict_mem hm] with x hx
  dsimp only [f]
  rw [hk1 x hx.2,mul_one,norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le (hw x (hu hx)) 2) (sq_nonneg _)

/-- Multiplicative trace estimate on the weak graph, uniform over the
boundary scale. The bulk graph norm includes the zeroth order term. -/
theorem trace_bound {Ω : Set (V d)} (hΩ : Domain Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : traceGraph Ω, ∀ t : ℝ, 1 ≤ t →
      ‖u.val.2‖^2 ≤ C * (‖u.val.1‖^2 / t + t * ‖u.val.1 none‖^2) := by
  have hc := hΩ.2.2.2.1.isCompact_closure.of_isClosed_subset isClosed_frontier
    frontier_subset_closure
  have hd : Controlled Ω (frontier Ω) := by
    refine hc.induction_on (p := Controlled Ω) ?_
      (fun _ _ h g => g.mono h) (fun _ _ h g => h.union g) ?_
    · refine ⟨1,one_pos,fun u t ht => ?_⟩
      rw [setIntegral_empty]; positivity
    · cases d with
      | zero => have := hΩ.1; omega
      | succ n => exact fun _ hy => local_control hΩ hy
  obtain ⟨C,hC,h⟩ := hd
  refine ⟨C,hC,fun u t ht => ?_⟩
  have he : (area Ω).restrict (frontier Ω) = area Ω := by
    rw [area,Measure.restrict_smul,Measure.restrict_restrict_of_subset Subset.rfl]
  specialize h u t ht
  rw [he,L2_sq] at h
  exact h

theorem multiplicative_trace {Ω : Set (V d)} (hΩ : Domain Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : traceGraph Ω,
      ‖u.val.2‖^2 ≤ C * ‖u.val.1‖ * ‖u.val.1 none‖ := by
  obtain ⟨C,hC,h⟩ := trace_bound hΩ
  refine ⟨2*C,by positivity,fun u => ?_⟩
  by_cases hu : u.val.1 none = 0
  · simp [hu,zero_trace hΩ hu]
  have hp := norm_pos_iff.mpr hu
  have he := PiLp.norm_apply_le u.val.1 none
  specialize h u (‖u.val.1‖ / ‖u.val.1 none‖) ((one_le_div hp).mpr he)
  have hn := hp.trans_le he
  exact h.trans_eq (by field_simp; ring)

end Weyl.Boundary
