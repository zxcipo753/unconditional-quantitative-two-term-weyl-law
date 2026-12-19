module
public import TwoTermWeylLawLean.R9Ivrii.TriJacobi
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-! ## The Jacobi equation reduces to a three-term vector sum -/

public section
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace
namespace Ivrii

variable {d : ℕ}

variable {a b c X Y Z : E d}

theorem tri_vector_sum {α β γ : ℝ} (hs : a+b+c = 0) (ht : α+β+γ = 0)
    (he : (Y-X - ((β-α)/2) • (b-a)) - (Z-Y - ((γ-β)/2) • (c-b)) =
      (3 : ℝ) • Y - (9*β/4) • (c-a) + (3*(γ-α)/4) • b) :
    (X - α • (b-c)) + (Y - β • (c-a)) + (Z - γ • (a-b)) = 0 := by
  have hc := eq_neg_of_add_eq_zero_right hs
  have hg := eq_neg_of_add_eq_zero_right ht
  rw [hc,hg] at he ⊢
  apply add_left_cancel (a := (Y-X - ((β-α)/2) • (b-a)) -
    (Z-Y - ((-(α+β)-β)/2) • (-(a+b)-b)))
  rw [add_zero]
  conv_rhs => rw [he]
  module

theorem Equi.recurrence (h : Equi a b c) (hx : ⟪a,X⟫ = 0) (hy : ⟪b,Y⟫ = 0)
    (hz : ⟪c,Z⟫ = 0) {s : ℝ}
    (he : triChord a b c X Y - triChord b c a Y Z =
      (3 : ℝ) • Y - (9*triCoord c a Y/4) • (c-a) + s • b) :
    triParts b c X + triParts c a Y + triParts a b Z = 0 := by
  obtain ⟨hx₁,_⟩ := h.coords hx
  obtain ⟨_,hy₂⟩ := h.rotate.coords hy
  obtain ⟨hz₁,hz₂⟩ := h.rotate.rotate.coords hz
  have ha := congrArg (fun w => ⟪a,w⟫) he
  have hb := congrArg (fun w => ⟪b,w⟫) he
  have hba : ⟪b,a⟫ = -(1/2) := by rw [real_inner_comm,h.ab]
  have hac : ⟪a,c⟫ = -(1/2) := by rw [real_inner_comm,h.ca]
  simp only [triChord,inner_add_right,inner_sub_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,h.na,h.nb,h.ab,h.bc,hba,hac,hx,hy,hx₁,hy₂,hz₁,hz₂] at ha hb
  have hs : s = 3*(triCoord a b Z-triCoord b c X)/4 := by linarith
  have ht : triCoord b c X + triCoord c a Y + triCoord a b Z = 0 := by linarith
  rw [hs] at he
  exact Prod.ext ht (tri_vector_sum h.total ht he)

end Ivrii
