module
public import TwoTermWeylLawLean.R9Ivrii.TriStep
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-! ## Tangent coordinates and the linearized chord equation -/

@[expose] public section
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace
namespace Ivrii

variable {d : ℕ}

def triCoord (b c X : E d) : ℝ := ⟪b-c,X⟫ / 3

def triParts (b c X : E d) : ℝ × E d :=
  (triCoord b c X, X - triCoord b c X • (b-c))

def triChord (a b c X Y : E d) :=
  Y-X - ((triCoord c a Y - triCoord b c X)/2) • (b-a)

variable {a b c X Y Z U V : E d}

theorem triParts_injective (b c : E d) : Function.Injective (triParts b c) := by
  intro x y he
  have ha : triCoord b c x = triCoord b c y := congrArg Prod.fst he
  have hb : x - triCoord b c x • (b-c) = y - triCoord b c y • (b-c) := congrArg Prod.snd he
  rw [ha] at hb
  simpa using congrArg (· + triCoord b c y • (b-c)) hb

theorem Equi.coords (h : Equi a b c) (hx : ⟪a,X⟫ = 0) :
    ⟪b,X⟫ = 3 * triCoord b c X / 2 ∧ ⟪c,X⟫ = -(3 * triCoord b c X / 2) := by
  have he := congrArg (fun v => ⟪v,X⟫) h.total
  simp only [inner_add_left,hx,inner_zero_left] at he
  rw [triCoord,inner_sub_left]
  constructor <;> linarith

theorem Equi.linear_chord (h : Equi a b c) (hx : ⟪a,X⟫ = 0) (hy : ⟪b,Y⟫ = 0)
    (hu : ⟪triEdge a b,U⟫ = 0) {t : ℝ}
    (he : Y = X + (triLength • U + t • triEdge a b)) :
    triLength • U = triChord a b c X Y := by
  have ht := congrArg (fun w => ⟪b-a,w⟫) he
  have hu' : ⟪b-a,U⟫ = 0 := by
    rw [← edge_length,real_inner_smul_left,hu,mul_zero]
  have hv : ⟪b-a,triEdge a b⟫ = triLength := by
    rw [inner_sub_left,h.edge_pair.1,h.edge_pair.2]
    ring
  simp only [inner_add_right,real_inner_smul_right,hu',hv] at ht
  rw [inner_sub_left,inner_sub_left,hx,hy,(h.coords hx).1,(h.rotate.coords hy).2] at ht
  have hs : t = (triCoord c a Y - triCoord b c X)/2 * triLength := by
    apply mul_right_cancel₀ tri_pos.ne'
    linear_combination -ht - (triCoord c a Y - triCoord b c X)/2 * tri_sq
  rw [triChord,← edge_length a b,← mul_smul,← hs,he]
  abel

end Ivrii
