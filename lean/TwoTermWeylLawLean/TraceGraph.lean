module

public import TwoTermWeylLawLean.WallArea
public import TwoTermWeylLawLean.DirichletGraph
public import TwoTermWeylLawLean.BorelGraph

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal ComplexConjugate ComplexInnerProductSpace

namespace Weyl.Boundary

open Dirichlet

variable {d : ℕ} {Ω : Set (V d)}

abbrev SpaceY (Ω : Set (V d)) := Lp ℂ 2 (area Ω)

theorem wall_ae (Ω : Set (V d)) : ∀ᵐ y ∂area Ω, y ∈ frontier Ω :=
  Measure.ae_smul_measure (ae_restrict_mem isClosed_frontier.measurableSet) _

def weight (Ω : Set (V d)) (i : Fin d) (y : V d) : ℂ := normal Ω y i

theorem weight_meas (Ω : Set (V d)) (i : Fin d) : Measurable (weight Ω i) :=
  Complex.continuous_ofReal.measurable.comp
    ((PiLp.continuous_apply 2 _ i).measurable.comp (BorelFlight.measurable_normal Ω))

theorem weight_bound (hΩ : Domain Ω) (i : Fin d) :
    ∀ᵐ y ∂area Ω, ‖weight Ω i y‖ ≤ 1 := by
  filter_upwards [wall_ae Ω] with y hy
  rw [weight,Complex.norm_real]
  exact (PiLp.norm_apply_le _ _).trans_eq (normal_norm hΩ hy)

theorem test_mem (hΩ : Domain Ω) (i : Fin d) {φ : Func d} (hφ : Continuous φ) :
    MemLp (fun y => φ y * weight Ω i y) 2 (area Ω) := by
  have := area_finite hΩ
  obtain ⟨C,hC⟩ := hΩ.2.2.2.1.isCompact_closure.exists_bound_of_continuousOn hφ.continuousOn
  apply MemLp.of_bound (hφ.measurable.mul (weight_meas Ω i)).aestronglyMeasurable C
  filter_upwards [wall_ae Ω,weight_bound hΩ i] with y hy hw
  rw [Pi.mul_apply,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hw).trans (hC _ hy.1)

def wallTest (Ω : Set (V d)) (i : Fin d) (φ : Func d) : SpaceY Ω := by
  classical
  exact if h : MemLp (fun y => φ y * weight Ω i y) 2 (area Ω) then h.star.toLp _ else 0

theorem wallTest_eq (hΩ : Domain Ω) (i : Fin d) {φ : Func d} (hφ : Continuous φ)
    (v : SpaceY Ω) :
    ⟪wallTest Ω i φ,v⟫ = ∫ y, v y * φ y * weight Ω i y ∂area Ω := by
  have h := test_mem hΩ i hφ
  rw [wallTest,dite_eq_left h,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.star.coeFn_toLp] with y hy
  rw [hy]
  simp [mul_assoc]

/-- The weak derivative and full boundary trace are included in the graph. -/
def traceGraph (Ω : Set (V d)) : Submodule ℂ (Data Ω × SpaceY Ω) where
  carrier := {u | ∀ i : Fin d, ∀ φ : Func d, ContDiff ℝ ∞ φ →
    ⟪test Ω φ,u.1 (some i)⟫ + ⟪test Ω (partialAt i φ),u.1 none⟫ = ⟪wallTest Ω i φ,u.2⟫}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv i φ hφ
    simp only [Prod.fst_add,Prod.snd_add,PiLp.add_apply,inner_add_right,
      add_add_add_comm _ _ ⟪test Ω (partialAt i φ),u.1 none⟫,hu i φ hφ,hv i φ hφ]
  smul_mem' := by
    intro c u hu i φ hφ
    simp only [Prod.smul_fst,Prod.smul_snd,PiLp.smul_apply,inner_smul_right,
      ← mul_add,hu i φ hφ]

theorem traceGraph_closed (Ω : Set (V d)) :
    IsClosed (traceGraph Ω : Set (Data Ω × SpaceY Ω)) := by
  change IsClosed {u : Data Ω × SpaceY Ω | ∀ i : Fin d, ∀ φ : Func d, ContDiff ℝ ∞ φ →
    ⟪test Ω φ,u.1 (some i)⟫ + ⟪test Ω (partialAt i φ),u.1 none⟫ = ⟪wallTest Ω i φ,u.2⟫}
  simp only [ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_eq (by fun_prop) (by fun_prop)

theorem graph_eq (hΩ : Domain Ω) (u : traceGraph Ω) (i : Fin d)
    {φ : Func d} (hφ : ContDiff ℝ ∞ φ) :
    (∫ x, u.val.1 (some i) x * φ x ∂dx Ω) +
      (∫ x, u.val.1 none x * partialAt i φ x ∂dx Ω) =
    ∫ y, u.val.2 y * φ y * weight Ω i y ∂area Ω := by
  rw [← wallTest_eq hΩ i hφ.continuous,← test_eq
    (bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 hφ.continuous),← test_eq
    (bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 (smooth_partial hφ i).continuous)]
  exact u.property i φ hφ

theorem mem_traceGraph (hΩ : Domain Ω) {v : Field d} (hv : H1 Ω v) :
    (liftData hv,hv.2.1.toLp v.tr) ∈ traceGraph Ω := by
  intro i φ hφ
  have h := (hv.2.2 i).2 φ hφ
  have h1 := bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 hφ.continuous
  have h2 := bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 (smooth_partial hφ i).continuous
  have hi : Integrable (fun x => v.g i x * φ x) (dx Ω) := (hv.2.2 i).1.integrable_mul h1
  have hj : Integrable (fun x => v.f x * fderiv ℝ φ x (axis i)) (dx Ω) :=
    hv.1.integrable_mul h2
  rw [integral_add hi hj] at h
  rw [test_eq h1,test_eq h2,wallTest_eq hΩ i hφ.continuous]
  refine Eq.trans (congrArg₂ (· + ·) ?_ ?_) (h.trans ?_)
  · exact integral_congr_ae ((hv.2.2 i).1.coeFn_toLp.mul EventuallyEq.rfl)
  · exact integral_congr_ae (hv.1.coeFn_toLp.mul EventuallyEq.rfl)
  · exact integral_congr_ae ((hv.2.1.coeFn_toLp.symm.mul EventuallyEq.rfl).mul EventuallyEq.rfl)

end Weyl.Boundary
