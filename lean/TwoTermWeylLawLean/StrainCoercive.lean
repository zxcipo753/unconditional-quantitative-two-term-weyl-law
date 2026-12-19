module
public import TwoTermWeylLawLean.StrainGlobal

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Strain
open Dirichlet Boundary Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω U : Set (V d)} {u : VectorField d}

theorem div_bound (hu : ∀ i, H1 Ω (u.entry i)) :
    mass Ω (div u) ≤ d * strain Ω u := by
  let g := fun i => (u.entry i).g i
  have hi (i) : Integrable (fun x => ‖g i x‖^2) (dx Ω) :=
    ((hu i).2.2 i).1.norm.integrable_sq
  have hb : (∑ i, mass Ω (g i)) ≤ strain Ω u := by
    refine Finset.sum_le_sum fun i _ => ?_
    have he : g i = fun x => ((u.entry i).g i x + (u.entry i).g i x)/2 := by
      funext x
      unfold g
      ring
    rw [he]
    apply Finset.single_le_sum (f := fun j => mass Ω fun x => ((u.entry i).g j x + (u.entry j).g i x)/2) _ (Finset.mem_univ i)
    exact fun _ _ => integral_nonneg fun _ => sq_nonneg _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))
  unfold mass
  rw [← integral_finsetSum _ (fun i _ => hi i),← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    ((integrable_finsetSum _ (fun i _ => hi i)).const_mul _) (Eventually.of_forall fun x => ?_)
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1:ℝ)) (fun i => ‖g i x‖)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ (fun i => g i x)) 2).trans h

theorem coercive {l : ℝ} (hu : ∀ i, H1 Ω (u.entry i)) :
    min 2 (d*l+2) * strain Ω u ≤ 2 * strain Ω u + l * mass Ω (div u) := by
  rcases le_total 0 l with h|h
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (strain_nonneg Ω u)).trans
      (le_add_of_nonneg_right (mul_nonneg h (integral_nonneg fun _ => sq_nonneg _)))
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (strain_nonneg Ω u)).trans ?_
  linarith [mul_le_mul_of_nonpos_left (div_bound hu) h]

end Weyl.Strain
