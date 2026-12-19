module

public import TwoTermWeylLawLean.Upgrade58.StripPair
public import TwoTermWeylLawLean.TraceDual

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Boundary
open Dirichlet

variable {d n : ℕ}


def Patch (Ω U : Set (V d)) : Prop :=
  ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ t : ℝ, 1 ≤ t → ∃ S : Set (V d),
    MeasurableSet S ∧ (dx Ω).real S ≤ B/t ∧ ∀ u : traceGraph Ω,
      (∫ x in U, ‖u.val.2 x‖^2 ∂area Ω) ≤ C * (‖u.val.1‖^2 / t + t * ‖piece S (u.val.1 none)‖^2)

theorem local_patch {Ω : Set (V (n+1))} (hΩ : Domain Ω)
    {y : V (n+1)} (hy : y ∈ frontier Ω) :
    ∃ U ∈ 𝓝[frontier Ω] y, Patch Ω U := by
  obtain ⟨i,K,a,ρ,hk,hs,ha,hρ,hj,hw,he,hp⟩ := chart hΩ hy
  obtain ⟨k,C,hk',hk1,hC,h⟩ := strip_test hΩ hk hj hs hρ he hp
  let U := frontier Ω ∩ closedBall y (ρ/2)
  have hu : U ⊆ K := fun _ hx =>
    he ⟨hx.1,closedBall_subset_closedBall (half_le_self hρ.le) hx.2⟩
  have hm : MeasurableSet U := isClosed_frontier.measurableSet.inter measurableSet_closedBall
  refine ⟨U,inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
    (closedBall_mem_nhds y (half_pos hρ))),C,C/a^2,hC,by positivity,fun t ht => ?_⟩
  obtain ⟨S,hS,hb,hp'⟩ := h t ht
  refine ⟨S,hS,hb,fun u => ?_⟩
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
    C * (‖u.val.1‖^2 / t + t * ‖piece S (u.val.1 none)‖^2)) (by positivity) (hp' u)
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

end Weyl.Boundary
