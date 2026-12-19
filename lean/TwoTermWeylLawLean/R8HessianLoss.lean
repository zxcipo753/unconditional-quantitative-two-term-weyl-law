module
public import TwoTermWeylLawLean.R8ProductJet
public import TwoTermWeylLawLean.R8PlateYoung

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Windows Module

variable {d n : ℕ} {Ω : Set (V d)} {S : Spectrum d} {f g k : Func d}

def gradSq (f : Func d) (x : V d) := ∑ i, ‖partialAt i f x‖^2

theorem three_products {x y z a b c : ℂ} {B : ℝ} (ha : ‖a‖ ≤ B)
    (hb : ‖b‖ ≤ B) (hc : ‖c‖ ≤ B) :
    ‖x*a+b*y+c*z‖^2 ≤ 3*B^2*(‖x‖^2+‖y‖^2+‖z‖^2) := by
  have h : ‖x*a+b*y+c*z‖ ≤ B*(‖x‖+‖y‖+‖z‖) := by
    refine (norm_add_le _ _).trans (le_trans
      (add_le_add (norm_add_le _ _) le_rfl) ?_)
    rw [norm_mul,norm_mul,norm_mul,mul_add,mul_add,mul_comm ‖x‖]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _)))
      (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  rw [mul_pow]
  have ht : (‖x‖+‖y‖+‖z‖)^2 ≤ 3*(‖x‖^2+‖y‖^2+‖z‖^2) := by
    linarith only [sq_nonneg (‖x‖-‖y‖),sq_nonneg (‖y‖-‖z‖),sq_nonneg (‖z‖-‖x‖)]
  linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg B)]

theorem hessian_loss (hΩ : Domain Ω) (hk : ContDiff ℝ ∞ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Func d, ContDiff ℝ ∞ f → ∀ x ∈ Ω,
      sqH (coordJet (k*f) x 2 - k x • coordJet f x 2) ≤
        C*(‖f x‖^2+2*gradSq f x) := by
  obtain ⟨B,hB,h⟩ := second_bound hΩ hk
  refine ⟨Fintype.card (Fin 2 → Fin d) * (3*B^2),by positivity,fun f hf x hx => ?_⟩
  rw [mul_assoc,← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro I _
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,product_error hf hk]
  have hm (i : Fin d) : ‖partialAt i f x‖^2 ≤ gradSq f x :=
    Finset.single_le_sum (f := fun j => ‖partialAt j f x‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  refine (three_products ((h x hx).2 _ _) ((h x hx).1 _) ((h x hx).1 _)).trans ?_
  exact mul_le_mul_of_nonneg_left (by linarith only [hm (I 1),hm (I 0)]) (by positivity)

end Weyl.Packets
