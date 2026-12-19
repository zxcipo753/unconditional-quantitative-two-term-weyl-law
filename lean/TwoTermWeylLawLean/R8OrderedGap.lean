module
public import TwoTermWeylLawLean.R8Primitive

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Riesz
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

theorem ordered_gap (hΩ : Domain Ω) (ht : T.IsSymmetric) (hu : U.IsSymmetric)
    (hS : Realization Ω D T S) (hR : Realization Ω D U R)
    {k : ℝ} (h : ∀ x, 0 ≤ ⟪x,(U-T) x⟫.re ∧ ⟪x,(U-T) x⟫.re ≤ k*‖x‖^2)
    (c : Cut) {s t : ℝ} (hst : s^2 ≤ t^2) :
    (∀ x, counting R c x ≤ counting S c x) ∧
    (∫ x in Ioc (s^2) (t^2), counting S c x - counting R c x) ≤
      k * bandMass hS (lowSet hS .closed t) := by
  have ho (x) : ⟪x,T x⟫.re ≤ ⟪x,U x⟫.re := by
    have hx := (h x).1
    rw [show (U-T) x = U x - T x from rfl,inner_sub_right,Complex.sub_re] at hx
    exact sub_nonneg.mp hx
  refine ⟨fun x => count_antitone hΩ ht hS hR ho c (√x),?_⟩
  obtain ⟨hi,he⟩ := primitive hS c hst
  obtain ⟨hj,hf⟩ := primitive hR c hst
  rw [integral_sub hi hj,he,hf]
  have ha := total_ordered_cost hΩ ht hS hR (k:=0) (by
    intro x
    rw [show (T-U) x = T x - U x from rfl,inner_sub_right,Complex.sub_re,zero_mul]
    exact sub_nonpos.mpr (ho x)) s
  rw [zero_mul] at ha
  linarith [total_ordered_cost hΩ hu hR hS (fun x => (h x).2) t]

def upper (T U : Operator Ω) := T + constantOp Ω ‖T-U‖

theorem symm_upper (ht : T.IsSymmetric) (U : Operator Ω) : (upper T U).IsSymmetric := by
  intro x y
  change ⟪T x + constantOp Ω ‖T-U‖ x,y⟫ = ⟪x,T y + constantOp Ω ‖T-U‖ y⟫
  rw [inner_add_left,
    inner_add_right]
  exact congrArg₂ (· + ·) (ht x y) (constantOp_symm Ω ‖T-U‖ x y)

theorem upper_cost (T U : Operator Ω) (x : SpaceY Ω) :
    (0 ≤ ⟪x,(upper T U - T) x⟫.re ∧ ⟪x,(upper T U - T) x⟫.re ≤ ‖T-U‖*‖x‖^2) ∧
    (0 ≤ ⟪x,(upper T U - U) x⟫.re ∧ ⟪x,(upper T U - U) x⟫.re ≤ 2*‖T-U‖*‖x‖^2) := by
  have hb : |⟪x,(T-U) x⟫.re| ≤ ‖T-U‖*‖x‖^2 := by
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [sq,mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((T-U).le_opNorm _) (norm_nonneg _)
  rw [upper,add_sub_cancel_left,constantOp_diag,add_sub_right_comm,
    show (T-U + constantOp Ω ‖T-U‖) x = (T-U) x + constantOp Ω ‖T-U‖ x from rfl,inner_add_right,Complex.add_re,constantOp_diag]
  exact ⟨⟨by positivity,le_rfl⟩,by linarith [(abs_le.mp hb).1],by linarith [(abs_le.mp hb).2]⟩

end Weyl.Riesz
