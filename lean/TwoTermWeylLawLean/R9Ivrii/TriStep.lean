module
public import TwoTermWeylLawLean.R9Ivrii.TriEdges
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-! ## The actual first collisions, normals and periodic state -/

@[expose] public section
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace
namespace Ivrii

variable {d : ℕ}

structure TriOn (g : E d → ℝ) (a b c : E d) : Prop where
  frame : Equi a b c
  cubic : g = triCubic a b c

variable {g : E d → ℝ} {a b c : E d}

theorem TriOn.rotate (h : TriOn g a b c) : TriOn g b c a :=
  ⟨h.frame.rotate,h.cubic.trans (triCubic_rotate a b c).symm⟩

theorem TriOn.smooth (h : TriOn g a b c) : SmoothCubic g :=
  h.cubic.symm ▸ triCubic_smooth a b c

theorem TriOn.contact (h : TriOn g a b c) : a ∈ frontier (bentBall g) ∧
    gradient (bentHeight g) a = -a ∧ normal (bentBall g) a = -a :=
  bent_at_zero h.smooth h.frame.na (by rw [h.cubic]; exact h.frame.cubic_at.1)

theorem TriOn.hessian (h : TriOn g a b c) (w : E d) :
    fderiv ℝ (gradient (bentHeight g)) a w = -w + (⟪b-c,w⟫ / 4) • (b-c) := by
  rw [h.cubic,bent_hessian (triCubic_smooth a b c) h.frame.na h.frame.cubic_at.1,
    h.frame.cubic_at.2]

theorem TriOn.section_mem (h : TriOn g a b c) : triState a b ∈ sectionSpace (bentBall g) := by
  refine ⟨h.contact.1,h.frame.edge_unit,?_⟩
  change 0 < ⟪normal (bentBall g) a,triEdge a b⟫
  rw [h.contact.2.2,inner_neg_left,h.frame.edge_pair.1]
  linarith [tri_pos]

theorem TriOn.step (h : TriOn g a b c) :
    Transverse (bentBall g) (triState a b) ∧ flight (bentBall g) (triState a b) = triLength ∧
    B (bentBall g) (triState a b) = triState b c := by
  have he : ray (triState a b) triLength = b := by
    change a + triLength • triEdge a b = b
    rw [edge_length,add_sub_cancel]
  have hf : ray (triState a b) triLength ∈ frontier (bentBall g) := he.symm ▸ h.rotate.contact.1
  have hd := h.smooth.bent_domain
  obtain ⟨ht,hf'⟩ := first_of_no_hit hd h.section_mem tri_pos hf (fun s hs hu =>
    (show ray (triState a b) s ∉ bentBall g from by rw [hd.1.frontier_eq] at hu; exact hu.2)
      (bent_inner g (h.frame.chord hs)))
  have hi : impact (bentBall g) (triState a b) = b := by rw [impact,ht,he]
  have hn := h.rotate.contact.2.2
  refine ⟨⟨hf',?_⟩,ht,?_⟩
  · rw [hi,hn,inner_neg_left,triState,vel_state,h.frame.edge_pair.2]
    linarith [tri_pos]
  · rw [B,hi,hn,reflect,inner_neg_left,triState,vel_state,h.frame.edge_pair.2,
      show 2 * -(triLength / 2) = -triLength by ring,neg_smul_neg,h.frame.edge_reflect]
    rfl

theorem TriOn.periodic (h : TriOn g a b c) : triState a b ∈ fixed (bentBall g) 3 := by
  have h₁ := h.step
  have h₂ := h.rotate.step
  have h₃ := h.rotate.rotate.step
  refine ⟨⟨h.section_mem,?_⟩,?_⟩
  · intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
    · exact h₁.1
    · rw [Function.iterate_one,h₁.2.2]
      exact h₂.1
    · rw [Function.iterate_succ_apply',Function.iterate_one,h₁.2.2,h₂.2.2]
      exact h₃.1
  · rw [Function.iterate_succ_apply',Function.iterate_succ_apply',Function.iterate_one,
      h₁.2.2,h₂.2.2,h₃.2.2]

end Ivrii
