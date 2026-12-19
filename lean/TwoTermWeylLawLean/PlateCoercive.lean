module

public import TwoTermWeylLawLean.ClampedDimensions

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Plate
open Dirichlet

variable {d : ℕ} {Ω U : Set (V d)} {f : Func d}

theorem hessian (hΩ : Domain Ω) (hf : ContDiff ℝ ∞ f) :
    energy Ω 2 f = ∑ i, energy Ω 1 (partialAt i f) := by
  let e := Fin.snocEquiv (fun _ : Fin (1+1) => Fin d)
  have he (x : V d) :
      (∑ I : Fin 2 → Fin d, ‖coordJet f x 2 I‖ ^ 2) =
      ∑ i, ∑ I : Fin 1 → Fin d, ‖coordJet (partialAt i f) x 1 I‖^2 := by
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv e.symm _ _ fun I => ?_
    exact congrArg (fun g : Func d => ‖g x‖^2) (Clamped.deriv_succ hf I)
  simp_rw [energy,he]
  rw [integral_finsetSum]
  intro i _
  exact integrable_finsetSum _ fun I _ =>
    (bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1
      (Clamped.smooth (smooth_partial hf i) I).continuous).norm.integrable_sq

theorem lap_bound (hΩ : Domain Ω) (hf : ContDiff ℝ ∞ f) :
    mass Ω (lap f) ≤ d * energy Ω 2 f := by
  unfold mass energy
  rw [← integral_const_mul]
  have hi : Integrable (fun x => ∑ I : Fin 2 → Fin d, ‖coordJet f x 2 I‖^2) (dx Ω) :=
    integrable_finsetSum _ fun I _ =>
      (bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 (Clamped.smooth hf I).continuous).norm.integrable_sq
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    (hi.const_mul _) (Eventually.of_forall fun x => ?_)
  let g := fun i : Fin d => coordJet f x 2 (fun _ => i)
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1:ℝ)) (fun i => ‖g i‖)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ g) 2).trans
    (h.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
  let e := fun i : Fin d => fun _ : Fin 2 => i
  have he : Function.Injective e := fun _ _ h => congrFun h 0
  have hh := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (Finset.univ.image e))
    (f := fun I => ‖coordJet f x 2 I‖^2) (fun _ _ _ => sq_nonneg _)
  rw [Finset.sum_image he.injOn] at hh
  exact hh

theorem coercive (hΩ : Domain Ω) {α : ℝ} (ha : -1 / ((d : ℝ) - 1) < α) (hb : α < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : Func d, ContDiff ℝ ∞ f → c * energy Ω 2 f ≤ plateEnergy Ω α f := by
  rcases le_total 0 α with h|h
  · refine ⟨1-α,by linarith,fun f _ => le_add_of_nonneg_right (mul_nonneg h ?_)⟩
    exact integral_nonneg fun _ => sq_nonneg _
  have hd : (2:ℝ) ≤ d := by exact_mod_cast hΩ.1
  rw [div_lt_iff₀ (by linarith)] at ha
  refine ⟨1 + α * (d-1),by linarith,fun f hf => ?_⟩
  unfold plateEnergy
  linarith [mul_le_mul_of_nonpos_left (lap_bound hΩ hf) h]

end Weyl.Plate
