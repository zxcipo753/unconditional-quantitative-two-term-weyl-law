module
public import TwoTermWeylLawLean.R9Ivrii.MiddleKernel
import Mathlib.Tactic.Ring

/-! ## A real quadric transported by the final Euclidean isometry -/

@[expose] public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n : ℕ} (g : Motion n) (Q : Quadric n) (e a : Axes n)

def Motion.pullEntry (i j : Coord n) : ℝ := g.O (a j) (e i)

theorem Motion.pull_grad (w : Coord n → ℝ) (hw : w ≠ 0) :
    (fun j => ∑ i, w i * g.pullEntry e a i j) ≠ 0 := by
  let v : Axis n → ℝ := w ∘ e.symm
  intro hh
  have he : g.O.mulVec v = 0 := by
    funext r
    obtain ⟨j,rfl⟩ := a.surjective r
    change (∑ i, g.O (a j) i * v i) = 0
    rw [← Equiv.sum_comp e]
    simpa only [pullEntry,v,Function.comp_apply,Equiv.symm_apply_apply,Pi.zero_apply,
      mul_comm] using congrFun hh j
  have hv := congrArg g.O.transpose.mulVec he
  rw [Matrix.mulVec_mulVec,g.orthogonal,Matrix.one_mulVec,Matrix.mulVec_zero] at hv
  apply hw
  funext i
  simpa only [v,Function.comp_apply,Equiv.symm_apply_apply,Pi.zero_apply] using congrFun hv (e i)

def Quadric.moved : Quadric n where
  point j := (∑ i, Q.point i * g.pullEntry e a i j) + g.t (a j)
  grad j := ∑ i, Q.grad i * g.pullEntry e a i j
  reg := g.pull_grad e a _ Q.reg
  coeff j k := ∑ i, ∑ l, Q.coeff i l * g.pullEntry e a i j * g.pullEntry e a l k

theorem Motion.rotate_entry (v : V n) (j : Coord n) :
    g.rotate v (a j) = ∑ i, v (e i) * C (g.pullEntry e a i j) := by
  change (∑ i, C (g.O (a j) i) * v i) = _
  rw [← Equiv.sum_comp e]
  simp only [pullEntry,mul_comm]

theorem Motion.pull_rotate (v : V n) (i : Coord n) :
    ∑ j, C (g.pullEntry e a i j) * g.rotate v (a j) = v (e i) := by
  have he := g.rotate_dot (Pi.single (e i) 1) v
  rw [single_one_dotProduct,dotProduct,← Equiv.sum_comp a] at he
  have hh (j : Coord n) : g.rotate (Pi.single (e i) 1) (a j) = C (g.pullEntry e a i j) := by
    change (g.O.map C) (a j) ⬝ᵥ Pi.single (e i) 1 = _
    rw [dotProduct_single_one]
    rfl
  simpa only [hh] using he

theorem Quadric.moved_rel (p : V n) (i : Coord n) :
    ∑ j, C (g.pullEntry e a i j) *
      (Q.moved g e a).rel a (g.rotate p + g.shift) j = Q.rel e p i := by
  let w : V n := fun j => C (Q.point (e.symm j))
  have he (j : Coord n) :
      (Q.moved g e a).rel a (g.rotate p + g.shift) j = g.rotate (p-w) (a j) := by
    rw [rel,Pi.add_apply,← c_eq_algebraMap]
    simp only [moved,Motion.shift,map_add,map_sum,map_mul,add_sub_add_right_eq_sub,
      g.rotate_entry e a,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,w,Equiv.symm_apply_apply]
  simp only [he,g.pull_rotate e a]
  simp only [rel,Pi.sub_apply,w,Equiv.symm_apply_apply,← c_eq_algebraMap]

end Ivrii.Formal
