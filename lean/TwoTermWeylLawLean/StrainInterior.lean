module
public import TwoTermWeylLawLean.ClampedDimensions
public import TwoTermWeylLawLean.StrainGlobal

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Strain
open Dirichlet Boundary Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω U : Set (V d)} {u : VectorField d}

variable {k : V d → ℝ}

theorem cut_essential (hΩ : Domain Ω) (hu : ∀ i, H1 Ω (u.entry i))
    (hk : ContDiff ℝ ∞ k) (hz : ∀ y ∈ frontier Ω, k y = 0) (i : Fin d) :
    Essential Ω (frontier Ω) (scaleField k (u.entry i)) := by
  have h : Essential Ω ∅ (u.entry i) := ⟨hu i,by simp⟩
  refine ⟨(scaled hΩ hk h).1,?_⟩
  filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with y hy
  simp [scaleField,hz y hy]

def cut (hΩ : Domain Ω) (hu : ∀ i, H1 Ω (u.entry i))
    (hk : ContDiff ℝ ∞ k) (hz : ∀ y ∈ frontier Ω, k y = 0) (i : Fin d) :=
  liftField hΩ.2.2.1 hΩ.2.2.2.1 (cut_essential hΩ hu hk hz i)

theorem cut_eq (hΩ : Domain Ω) (hu : ∀ i, H1 Ω (u.entry i))
    (hk : ContDiff ℝ ∞ k) (hz : ∀ y ∈ frontier Ω, k y = 0) (i : Fin d) :
    ⇑(incl Ω (cut hΩ hu hk hz i)) =ᵐ[dx Ω] (scaleField k (u.entry i)).f :=
  incl_lift _ _ (cut_essential hΩ hu hk hz i)

def size (v : Fin d → graph Ω) := ∑ i, ‖incl Ω (v i)‖^2

theorem interior (hΩ : Domain Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0,
    ∀ {u : VectorField d} (hu : ∀ i, H1 Ω (u.entry i)) {k : V d → ℝ}
      (hk : ContDiff ℝ ∞ k) (hz : ∀ y ∈ frontier Ω, k y = 0),
      (∀ x ∈ Ω, t ≤ sd Ω x → k x = 1) →
      velocityMass Ω u ≤ C * (size (cut hΩ hu hk hz) + t^2 * (4 * strain Ω u)) := by
  obtain ⟨C,hC,h⟩ := global_control hΩ
  have hd : 0 < d := by have := hΩ.1; omega
  refine ⟨d*C,by positivity,?_⟩
  filter_upwards [h] with t ht
  intro u hu k hk hz he
  let v := cut hΩ hu hk hz
  have hv : 0 ≤ size v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hw : 0 ≤ 4 * strain Ω u := mul_nonneg (by norm_num) (strain_nonneg Ω u)
  have ha (i) : ‖incl Ω (v i)‖ ≤ Real.sqrt (size v) := by
    apply Real.le_sqrt_of_sq_le
    unfold size
    apply Finset.single_le_sum _ (Finset.mem_univ i)
    exact fun _ _ => sq_nonneg _
  have hb (i j) : ‖symm (lift hΩ hu) i j‖ ≤ Real.sqrt (4*strain Ω u) :=
    Real.le_sqrt_of_sq_le (symm_le hΩ hu i j)
  have hf (i) : ⇑(inc Ω (lift hΩ hu i)) =ᵐ[dx Ω] (u.entry i).f := (hu i).1.coeFn_toLp
  have hc := ht (lift hΩ hu) (fun i => incl Ω (v i)) _ _ ha hb (by
    intro i
    filter_upwards [cut_eq hΩ hu hk hz i,hf i,ae_restrict_mem hΩ.2.2.1.measurableSet]
      with x hx hx' hin ht'
    rw [hx,hx']
    simp [scaleField,he x hin ht'])
  have hr : (dx Ω).restrict (closure Ω) = dx Ω := by
    unfold dx
    rw [Measure.restrict_restrict' hΩ.2.2.1.measurableSet,inter_eq_right.mpr subset_closure]
  simp only [hr,L2_sq,Real.sq_sqrt hv,Real.sq_sqrt hw] at hc
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hc i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc] at hh
  refine le_trans ?_ hh
  unfold velocityMass
  refine Finset.sum_le_sum fun i _ => ?_
  exact (Clamped.mass_eq (hf i)).symm.le

end Weyl.Strain
