module
public import TwoTermWeylLawLean.Upgrade58.HeatDifference
public import TwoTermWeylLawLean.ClosedLocal
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet Real Asymptotics

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

/-- Trace convergence for arbitrary perturbations, using counting data
only for the single zero-coefficient problem on this partition. -/
theorem UnitWindow.trace_transfer (hΩ : Domain Ω) (hD : MeasurableSet D)
    {hS : Realization Ω D (constantOp Ω 0) S} (hw : UnitWindow hS)
    (hs : mixedRemainder Ω D S .closed =o[atTop] (fun t : ℝ => t^(d-1)))
    (ht : U.IsSymmetric) (hR : Realization Ω D U R) (c : Cut)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop,
      let K := joint hS hR c r
      let h₀ : range (lowVectors hS c r) ⊆ K := fun _ h => Submodule.subset_span (Or.inl h)
      let h₁ : range (lowVectors hR c r) ⊆ K := fun _ h => Submodule.subset_span (Or.inr h)
      traceNorm (projector (inside h₁) - projector (inside h₀)) ≤ ε * r^(d-1) ∧
        ∀ ψ : Func d, MemLp ψ ⊤ (dx Ω) →
          ‖(∫ y, ψ y * (diagonal R c r y : ℂ) ∂dx Ω) -
            (∫ y, ψ y * (diagonal S c r y : ℂ) ∂dx Ω)‖ ≤
              lpNorm ψ ⊤ (dx Ω) * (ε * r^(d-1)) := by
  obtain ⟨M,hm⟩ := realization hΩ D (constantOp_symm Ω (-(‖U‖+1)))
  obtain ⟨P,hp⟩ := realization hΩ D (constantOp_symm Ω ‖U‖)
  obtain ⟨A,B,F,hA,hB,hF,hwin⟩ := windows_of_natural hΩ hs hS hw hm hp
  obtain ⟨C,hC⟩ := scalar_transfer hΩ hD ht hR hS
    ((constantOp_iff hD _).mp hm) ((constantOp_iff hD _).mp hp) hA hB hF 1 1
  let η := ε / (|C|+1)
  have hη : 0 < η := by unfold η; positivity
  have he : C*η ≤ ε := by
    refine (mul_le_mul_of_nonneg_right (show C ≤ |C|+1 by linarith [le_abs_self C]) hη.le).trans_eq ?_
    exact mul_div_cancel₀ _ (by positivity)
  have hu : Tendsto (fun r => 1 / log r) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp tendsto_log_atTop
  have hg := count_increment (u := fun _ => 0) tendsto_const_nhds hΩ.1
    (hw.count_law hΩ hs (constantOp_symm _ _) hp c)
    (hw.count_law hΩ hs (constantOp_symm _ _) hm c)
  have hb := count_increment hu hΩ.1 (hw.count_law hΩ hs (constantOp_symm _ _) hS c) hs
  filter_upwards [hwin,eventually_ge_atTop (exp 1),hu.eventually (gt_mem_nhds hη),
    hg.eventually (gt_mem_nhds hη),hb.eventually (gt_mem_nhds hη)] with r hr hr₁ hv hg' hb'
  have hr₀ : 0 < r := (exp_pos 1).trans_le hr₁
  have h₁ := (div_le_iff₀ (show 0 < r^(d-1) by positivity)).mp hg'.le
  have h₂ := (div_le_iff₀ (show 0 < r^(d-1) by positivity)).mp hb'.le
  simp only [add_zero] at h₁
  obtain ⟨hl,hmul⟩ := hC c hr₁ hv.le hr.1 (by rw [one_mul,mul_comm]; exact h₁)
    (by rw [one_mul,mul_comm]; exact h₂) hr.2
  have hh : C*r^(d-1)*η ≤ ε*r^(d-1) := by
    rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right he (by positivity)
  exact ⟨hl.trans hh,fun ψ hψ => (hmul ψ hψ).trans
    (mul_le_mul_of_nonneg_left hh lpNorm_nonneg)⟩

end Weyl.Upgrade58.NonlocalRobinTraceNorm
