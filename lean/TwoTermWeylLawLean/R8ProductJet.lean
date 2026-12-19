module
public import TwoTermWeylLawLean.R8CutGradient

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Windows Module

variable {d n : ℕ} {Ω : Set (V d)} {S : Spectrum d} {f g k : Func d}

theorem sum_first (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i) :
    partialAt i (f+g) = partialAt i f + partialAt i g := by
  funext x
  simp only [partialAt,fderiv_add (hf.differentiable (by simp) x)
    (hg.differentiable (by simp) x),Pi.add_apply]
  rfl

theorem product_first (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin d) :
    partialAt i (f*g) = f * partialAt i g + g * partialAt i f := by
  funext x
  rw [partialAt,((hf.differentiable (by simp) x).hasFDerivAt.mul
    (hg.differentiable (by simp) x).hasFDerivAt).fderiv]
  rfl

theorem second_entry (hf : ContDiff ℝ ∞ f) (x : V d) (I : Fin 2 → Fin d) :
    coordJet f x 2 I = partialAt (I 0) (partialAt (I 1) f) x := by
  change Clamped.deriv f I x = _
  rw [Clamped.deriv_succ (m:=1) hf,Clamped.deriv,coordJet,iteratedFDeriv_one_apply]
  rfl

theorem product_error (hf : ContDiff ℝ ∞ f) (hk : ContDiff ℝ ∞ k)
    (x : V d) (I : Fin 2 → Fin d) :
    coordJet (k*f) x 2 I - k x * coordJet f x 2 I =
      f x * partialAt (I 0) (partialAt (I 1) k) x +
      partialAt (I 0) k x * partialAt (I 1) f x +
      partialAt (I 1) k x * partialAt (I 0) f x := by
  rw [second_entry (f:=k*f) (hk.mul hf),second_entry hf,product_first hk hf,
    sum_first (f:=k*partialAt (I 1) f) (g:=f*partialAt (I 1) k)
      (hk.mul (smooth_partial hf _)) (hf.mul (smooth_partial hk _)),
    product_first hk (smooth_partial hf _),product_first hf (smooth_partial hk _)]
  simp only [Pi.add_apply,Pi.mul_apply]
  ring

theorem second_bound (hΩ : Domain Ω) (hk : ContDiff ℝ ∞ k) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ Ω, (∀ i, ‖partialAt i k x‖ ≤ B) ∧
      (∀ i j, ‖partialAt i (partialAt j k) x‖ ≤ B) := by
  obtain ⟨A,ha,h⟩ := partial_bound hΩ hk
  choose C hc hC using fun j => partial_bound hΩ (smooth_partial hk j)
  refine ⟨A + ∑ j, C j,add_nonneg ha (Finset.sum_nonneg (fun j _ => hc j)),fun x hx =>
    ⟨fun i => (h i x hx).trans (le_add_of_nonneg_right
      (Finset.sum_nonneg (fun j _ => hc j))),fun i j => ?_⟩⟩
  exact (hC j i x hx).trans ((Finset.single_le_sum (f:=C) (fun a _ => hc a)
    (Finset.mem_univ j)).trans (le_add_of_nonneg_left ha))

end Weyl.Packets
