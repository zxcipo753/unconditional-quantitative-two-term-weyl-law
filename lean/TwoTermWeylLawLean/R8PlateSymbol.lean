module
public import TwoTermWeylLawLean.R6Plate

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Windows Module

variable {d n : ℕ} {Ω : Set (V d)} {S : Spectrum d} {f g k : Func d}

abbrev Hess (d : ℕ) := (Fin 2 → Fin d) → ℂ

def trH (u : Hess d) := ∑ i : Fin d, u (fun _ => i)
def sqH (u : Hess d) := ∑ I, ‖u I‖^2
def plateQ (α : ℝ) (u : Hess d) := (1-α)*sqH u + α*‖trH u‖^2

theorem trH_bound (u : Hess d) : ‖trH u‖^2 ≤ d * sqH u := by
  let g := fun i : Fin d => u (fun _ => i)
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1:ℝ)) (fun i => ‖g i‖)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ g) 2).trans
    (h.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
  let e := fun i : Fin d => fun _ : Fin 2 => i
  have he : Function.Injective e := fun _ _ h => congrFun h 0
  have hh := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (Finset.univ.image e))
    (f := fun I => ‖u I‖^2) (fun _ _ _ => sq_nonneg _)
  rw [Finset.sum_image he.injOn] at hh
  exact hh

variable {α : ℝ}

theorem plateQ_nonneg (hd : 2 ≤ d) (ha : -1 / ((d:ℝ)-1) < α) (hb : α < 1)
    (u : Hess d) : 0 ≤ plateQ α u := by
  have hs : 0 ≤ sqH u := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold plateQ
  rcases le_total 0 α with h|h
  · exact add_nonneg (mul_nonneg (by linarith) hs) (by positivity)
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  rw [div_lt_iff₀ (by linarith)] at ha
  linarith only [mul_le_mul_of_nonpos_left (trH_bound u) h,
    mul_le_mul_of_nonneg_right ha.le hs]

theorem plateQ_upper (α : ℝ) (u : Hess d) :
    plateQ α u ≤ (|1-α|+|α| * d) * sqH u := by
  have hs : 0 ≤ sqH u := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [plateQ,add_mul,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) hs)
    ((mul_le_mul_of_nonneg_right (le_abs_self α) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (trH_bound u) (abs_nonneg _)))

theorem plateQ_scale (α : ℝ) (z : ℂ) (u : Hess d) :
    plateQ α (z • u) = ‖z‖^2 * plateQ α u := by
  simp only [plateQ,sqH,trH,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,norm_mul,mul_pow]
  ring

end Weyl.Packets
