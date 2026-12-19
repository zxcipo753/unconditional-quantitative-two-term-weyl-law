module
public import TwoTermWeylLawLean.StrainComponent

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Strain
open Dirichlet Boundary Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω U : Set (V d)} {u : VectorField d}

theorem global_control (hΩ : Domain Ω) : Controls Ω (closure Ω) := by
  refine hΩ.2.2.2.1.isCompact_closure.induction_on (p := Controls Ω) ?_ ?_ ?_ ?_
  · refine ⟨1,one_pos,Eventually.of_forall fun t w v A B _ _ _ j => ?_⟩
    rw [setIntegral_empty]; positivity
  · rintro S T hs ⟨C,hC,h⟩
    refine ⟨C,hC,?_⟩
    filter_upwards [h] with t ht
    intro w v A B ha hb hv j
    exact (integral_mono_measure (Measure.restrict_mono hs le_rfl)
      (Eventually.of_forall fun _ => sq_nonneg _)
      (Lp.memLp (inc Ω (w j))).norm.integrable_sq.restrict).trans (ht w v A B ha hb hv j)
  · rintro S T ⟨C,hC,h⟩ ⟨K,hK,h'⟩
    refine ⟨C+K,by positivity,?_⟩
    filter_upwards [h,h'] with t ht ht'
    intro w v A B ha hb hv j
    have hi := (Lp.memLp (inc Ω (w j))).norm.integrable_sq
    rw [add_mul]
    refine le_trans ?_ (add_le_add (ht w v A B ha hb hv j) (ht' w v A B ha hb hv j))
    rw [← integral_add_measure hi.restrict hi.restrict]
    exact integral_mono_measure (Measure.restrict_union_le _ _)
      (Eventually.of_forall fun _ => sq_nonneg _) (hi.restrict.add_measure hi.restrict)
  · intro y hy
    obtain ⟨W,hw,h⟩ := local_control hΩ hy
    exact ⟨W,mem_nhdsWithin_of_mem_nhds hw,h⟩

def lift (hΩ : Domain Ω) (hu : ∀ i, H1 Ω (u.entry i)) (i : Fin d) : bulk Ω :=
  ⟨liftData (hu i),⟨⟨_,mem_traceGraph hΩ (hu i)⟩,rfl⟩⟩

theorem symm_sq (hΩ : Domain Ω) (hu : ∀ i, H1 Ω (u.entry i)) (i j : Fin d) :
    ‖symm (lift hΩ hu) i j‖^2 =
    4 * mass Ω (fun x => ((u.entry i).g j x + (u.entry j).g i x)/2) := by
  rw [← L2_sq,mass,← integral_const_mul]
  apply integral_congr_ae
  let g := fun i j => (lift hΩ hu i).val (some j)
  have he (k l) : ⇑(g k l) =ᵐ[dx Ω] (u.entry k).g l := ((hu k).2.2 l).1.coeFn_toLp
  filter_upwards [Lp.coeFn_add (g i j) (g j i),he i j,he j i] with x hx hi hj
  change ‖(g i j + g j i) x‖^2 = _
  rw [hx,Pi.add_apply,hi,hj,norm_div,Complex.norm_ofNat]
  ring

theorem symm_le (hΩ : Domain Ω) (hu : ∀ i, H1 Ω (u.entry i)) (i j : Fin d) :
    ‖symm (lift hΩ hu) i j‖^2 ≤ 4 * strain Ω u := by
  rw [symm_sq,strain]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine le_trans ?_ (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ =>
    integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ i))
  apply Finset.single_le_sum _ (Finset.mem_univ j)
  exact fun _ _ => integral_nonneg fun _ => sq_nonneg _

theorem strain_nonneg (Ω : Set (V d)) (u : VectorField d) : 0 ≤ strain Ω u :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

theorem velocity_nonneg (Ω : Set (V d)) (u : VectorField d) : 0 ≤ velocityMass Ω u :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

end Weyl.Strain
