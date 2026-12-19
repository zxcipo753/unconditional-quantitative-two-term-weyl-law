module
public import TwoTermWeylLawLean.R9Ivrii.TripleCubic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-! ## A periodic triangle on the perturbed sphere -/

@[expose] public section
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace
namespace Ivrii

variable {d : ℕ}

def triLength : ℝ := Real.sqrt 3

theorem tri_pos : 0 < triLength := by unfold triLength; positivity

theorem tri_sq : triLength ^ 2 = 3 := Real.sq_sqrt (by norm_num)

def triEdge (a b : E d) := triLength⁻¹ • (b-a)
def triState (a b : E d) := state a (triEdge a b)

variable {a b c : E d}

theorem edge_length (a b : E d) : triLength • triEdge a b = b-a :=
  smul_inv_smul₀ tri_pos.ne' _

theorem Equi.edge_unit (h : Equi a b c) : ‖triEdge a b‖ = 1 := by
  have he := congrArg norm (edge_length a b)
  rw [norm_smul,Real.norm_of_nonneg tri_pos.le] at he
  apply mul_left_cancel₀ tri_pos.ne'
  rw [he,mul_one,norm_sub_rev]
  apply (sq_eq_sq₀ (norm_nonneg _) tri_pos.le).mp
  rw [norm_sub_sq_real,h.na,h.nb,h.ab,tri_sq]
  norm_num

theorem Equi.edge_pair (h : Equi a b c) :
    ⟪a,triEdge a b⟫ = -triLength/2 ∧ ⟪b,triEdge a b⟫ = triLength/2 := by
  constructor
  · apply mul_left_cancel₀ tri_pos.ne'
    rw [← real_inner_smul_right,edge_length,inner_sub_right,real_inner_self_eq_norm_sq,
      h.ab,h.na]
    nlinarith [tri_sq]
  · apply mul_left_cancel₀ tri_pos.ne'
    rw [← real_inner_smul_right,edge_length,inner_sub_right,real_inner_self_eq_norm_sq,
      real_inner_comm a b,h.ab,h.nb]
    nlinarith [tri_sq]

theorem Equi.edge_reflect (h : Equi a b c) :
    triEdge a b - triLength • b = triEdge b c := by
  apply smul_right_injective _ tri_pos.ne'
  dsimp only
  rw [smul_sub,edge_length,edge_length,smul_smul,← pow_two,tri_sq]
  have hc := eq_neg_of_add_eq_zero_right h.total
  rw [hc]
  module

theorem Equi.chord (h : Equi a b c) {s : ℝ} (hs : s ∈ Ioo 0 triLength) :
    ‖ray (triState a b) s‖ < 1 := by
  have he : Ball.incidence (triState a b) = triLength/2 := by
    change -⟪a,triEdge a b⟫ = _
    rw [h.edge_pair.1]
    ring
  have hm : triState a b ∈ sectionSpace (Ball.table d) :=
    Ball.section_iff.mpr ⟨h.na,h.edge_unit,he.symm ▸ half_pos tri_pos⟩
  have hsq := Ball.ray_sq hm s
  rw [he] at hsq
  nlinarith [mul_neg_of_pos_of_neg hs.1 (sub_neg.mpr hs.2),sq_nonneg (‖ray (triState a b) s‖-1)]

end Ivrii
