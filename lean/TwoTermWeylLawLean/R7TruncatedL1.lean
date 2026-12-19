module
public import TwoTermWeylLawLean.R6Variance

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ ψ : Func d}

/-- Uniform local square bounds upgrade almost everywhere convergence
to absolute integral convergence, for the full frequency filter. -/
theorem truncation {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : ℝ → X → ℝ} {C : ℝ}
    (hi : ∀ t, Integrable (fun x => (f t x)^2) μ)
    (hf : ∀ t, Integrable (f t) μ)
    (hb : ∀ᶠ t in atTop, (∫ x, (f t x)^2 ∂μ) ≤ C)
    (ha : ∀ᵐ x ∂μ, Tendsto (fun t => f t x) atTop (𝓝 0)) :
    Tendsto (fun t => ∫ x, |f t x| ∂μ) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro b h
    exact Eventually.of_forall fun t => h.trans_le (integral_nonneg fun _ => abs_nonneg _)
  intro b h
  let M := 1 + 2*|C|/b
  have hm : 0 < M := by unfold M; positivity
  have he : C/M < b/2 := by
    rw [div_lt_iff₀ hm]
    unfold M
    field_simp
    nlinarith [le_abs_self C,mul_le_mul_of_nonneg_left (le_abs_self C) h.le]
  let g := fun t x => min |f t x| M
  have hg (t) : AEStronglyMeasurable (g t) μ :=
    (show Continuous (fun y : ℝ => min y M) by fun_prop).comp_aestronglyMeasurable
      (hf t).abs.aestronglyMeasurable
  have hu (t) : ∀ᵐ x ∂μ, ‖g t x‖ ≤ M :=
    Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (show 0 ≤ g t x from le_min (abs_nonneg _) hm.le)]
      exact min_le_right _ _
  have ht : Tendsto (fun t => ∫ x, g t x ∂μ) atTop (𝓝 (∫ _x, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => M)
      (Eventually.of_forall hg) (Eventually.of_forall hu) (integrable_const _) ?_
    filter_upwards [ha] with x hx
    simpa only [abs_zero,min_eq_left hm.le] using hx.abs.min (tendsto_const_nhds (x:=M))
  rw [integral_zero] at ht
  filter_upwards [hb,ht.eventually (gt_mem_nhds (half_pos h))] with t h₂ h₁
  have hk := (integrable_const M (μ:=μ)).mono' (hg t) (hu t)
  have hj := (hi t).div_const M
  refine lt_of_le_of_lt (integral_mono (hf t).abs (hk.add hj) ?_) ?_
  · intro x
    change |f t x| ≤ min |f t x| M + (f t x)^2 / M
    rcases le_total |f t x| M with hl|hl
    · rw [min_eq_left hl]; exact le_add_of_nonneg_right (by positivity)
    rw [min_eq_right hl]
    exact le_add_of_nonneg_of_le hm.le ((le_div_iff₀ hm).mpr
      ((mul_le_mul_of_nonneg_left hl (abs_nonneg _)).trans_eq (by rw [← sq,sq_abs])))
  simp only [Pi.add_apply]
  rw [integral_add hk hj,integral_div]
  linarith [(div_le_div_of_nonneg_right h₂ hm.le).trans_lt he]

end Weyl.Packets
