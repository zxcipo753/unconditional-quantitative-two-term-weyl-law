module
public import TwoTermWeylLawLean.R9Ivrii.BentContact
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-! ## An ordered equilateral frame of circumradius one -/

@[expose] public section
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace
namespace Ivrii

variable {d : ℕ}

structure Equi (a b c : E d) : Prop where
  na : ‖a‖ = 1
  nb : ‖b‖ = 1
  nc : ‖c‖ = 1
  ab : ⟪a,b⟫ = -(1/2)
  bc : ⟪b,c⟫ = -(1/2)
  ca : ⟪c,a⟫ = -(1/2)
  total : a+b+c = 0

variable {a b c : E d}

theorem Equi.rotate (h : Equi a b c) : Equi b c a :=
  ⟨h.nb,h.nc,h.na,h.bc,h.ca,h.ab,by rw [add_comm _ a,← add_assoc,h.total]⟩

theorem equi_exists (hd : 2 ≤ d) : ∃ a b c : E d, Equi a b c := by
  obtain ⟨z,hz,hi⟩ := Ball.frame_exists hd
  let a := pos z
  let b := pos (B (Ball.table d) z)
  let c := -(a+b)
  have ha : ‖a‖ = 1 := (Ball.section_iff.mp hz).1
  have hb : ‖b‖ = 1 := (Ball.section_iff.mp (Ball.next_mem hz)).1
  have hab : ⟪a,b⟫ = -(1/2) := by
    have he : ⟪pos z,vel z⟫ = -Ball.altitude := by rw [← hi,Ball.incidence,neg_neg]
    dsimp only [a,b]
    rw [Ball.chord hz,inner_add_right,real_inner_smul_right,hi,he,real_inner_self_eq_norm_sq,
      (Ball.section_iff.mp hz).1]
    nlinarith [Ball.altitude_sq]
  refine ⟨a,b,c,ha,hb,?_,hab,?_,?_,add_neg_cancel _⟩
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [show c = -(a+b) from rfl,norm_neg,norm_add_sq_real,ha,hb,hab]
    norm_num
  · rw [show c = -(a+b) from rfl,inner_neg_right,inner_add_right,real_inner_comm a b,
      hab,real_inner_self_eq_norm_sq,hb]
    norm_num
  · rw [show c = -(a+b) from rfl,inner_neg_left,inner_add_left,real_inner_comm a b,
      hab,real_inner_self_eq_norm_sq,ha]
    norm_num

theorem Equi.tangent_sq (h : Equi a b c) : ⟪b-c,b-c⟫ = 3 := by
  rw [real_inner_self_eq_norm_sq,norm_sub_sq_real,h.nb,h.nc,h.bc]
  norm_num

theorem Equi.orthogonal (h : Equi a b c) : ⟪a,b-c⟫ = 0 := by
  rw [inner_sub_right,h.ab,real_inner_comm c a,h.ca,sub_self]

end Ivrii
