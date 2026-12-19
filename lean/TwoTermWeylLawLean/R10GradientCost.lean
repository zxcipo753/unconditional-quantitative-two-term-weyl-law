module
public import TwoTermWeylLawLean.R10Window

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Fringe
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Packets
variable {d : ℕ} {Ω D : Set (V d)} {S : Spectrum d} {φ : Func d}


open Riesz
variable {w : V d → ℝ}

theorem sup_slope (hΩ : Domain Ω) (hw : ContDiff ℝ ∞ w) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ i, ∀ x ∈ closure Ω,
      |Upgrade58.NonlocalRobinTraceNorm.slope w i x| ≤ A := by
  obtain ⟨B,hB⟩ := hΩ.2.2.2.1.isCompact_closure.exists_bound_of_continuousOn
    (hw.continuous_fderiv (by simp)).continuousOn
  refine ⟨|B|,abs_nonneg _,fun i x hx => ?_⟩
  unfold Upgrade58.NonlocalRobinTraceNorm.slope
  rw [← Real.norm_eq_abs]
  refine ((fderiv ℝ w x).le_opNorm (axis i)).trans ?_
  simpa [axis] using (hB x hx).trans (le_abs_self _)

theorem multiplier_cost (hΩ : Domain Ω) (hw : ContDiff ℝ ∞ w)
    {A : ℝ} (ha : ∀ i, ∀ x ∈ closure Ω, |Upgrade58.NonlocalRobinTraceNorm.slope w i x| ≤ A)
    {f : Func d} (hf : MemLp f 2 (dx Ω)) :
    ∑ i, mass Ω (fun x => (Upgrade58.NonlocalRobinTraceNorm.slope w i x:ℂ)*f x) ≤
      d*A^2*mass Ω f := by
  refine le_trans (b:=∑ _ : Fin d, A^2*mass Ω f) (Finset.sum_le_sum fun i _ => ?_)
    (le_of_eq (by simp [mul_assoc]))
  have hd : ∀ᵐ x ∂dx Ω, x ∈ closure Ω :=
    (ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun _ hx => subset_closure hx
  unfold mass
  rw [← integral_const_mul]
  refine integral_mono_ae (scale_mem hf (slope_cont hw i) hΩ hd).norm.integrable_sq
    (hf.norm.integrable_sq.const_mul _) ?_
  filter_upwards [hd] with x hx
  simp only [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (ha i x hx) 2)
    (sq_nonneg _)

theorem derivative_cost (hΩ : Domain Ω) (hw : ContDiff ℝ ∞ w)
    {A : ℝ} (ha : ∀ i, ∀ x ∈ closure Ω, |Upgrade58.NonlocalRobinTraceNorm.slope w i x| ≤ A) :
    (∑ i, mass Ω (partialAt i (realCut w))) ≤ d*A^2*vol Ω := by
  have := finite_dx hΩ.2.2.2.1
  have he (i : Fin d) : partialAt i (realCut w) =
      fun x => (Upgrade58.NonlocalRobinTraceNorm.slope w i x:ℂ) := by
    ext x
    unfold partialAt realCut
    rw [fderiv_comp x Complex.ofRealCLM.differentiableAt (hw.differentiable (by simp) _),
      Complex.ofRealCLM.fderiv]
    rfl
  simp_rw [he]
  simpa [mass,dx,vol,Measure.real] using multiplier_cost hΩ hw ha (memLp_const (μ:=dx Ω) (1:ℂ))


end Weyl.Fringe
