module
public import TwoTermWeylLawLean.R9Ivrii.PairRoot
import Mathlib.Tactic.Abel

/-! ## Reversing a signed identity with its final Euclidean motion -/

@[expose] public section
noncomputable section
open MvPowerSeries Finset
namespace Ivrii.Formal

variable {n q : ℕ} {P : Path n} {g : Motion n}

def Motion.inverse (g : Motion n) : Motion n where
  O := g.O.transpose
  orthogonal := by rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.mp g.orthogonal
  t := -g.O.transpose.mulVec g.t

theorem Motion.undo (g : Motion n) (v : V n) : g.inverse.rotate (g.rotate v) = v := by
  change (g.O.transpose.map C).mulVec ((g.O.map C).mulVec v) = v
  rw [Matrix.mulVec_mulVec,← Matrix.map_mul,g.orthogonal,Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.one_mulVec]

theorem Motion.inverse_shift (g : Motion n) : g.inverse.shift = -g.inverse.rotate g.shift := by
  funext i
  change C (-(g.O.transpose.mulVec g.t i)) = -((g.O.transpose.map C).mulVec (C ∘ g.t) i)
  rw [map_neg,RingHom.map_mulVec]

theorem reverse_sum (P : Path n) (q : ℕ) :
    ∑ i ∈ range q, ((P.back q).u i - (P.back q).u (i+1)) ⬝ᵥ (P.back q).p (i+1) =
      -∑ i ∈ range q, (P.u i - P.u (i+1)) ⬝ᵥ P.p (i+1) := by
  rw [← sum_range_reflect (fun i => (P.u i - P.u (i+1)) ⬝ᵥ P.p (i+1)) q,← sum_neg_distrib]
  apply sum_congr rfl
  intro i hi
  have h := mem_range.mp hi
  rw [P.back_contact h]
  change (P.u (q-i) - P.u (q-(i+1))) ⬝ᵥ P.p (q-(i+1)+1) = _
  rw [show q-i = q-1-i+1 by omega,show q-(i+1) = q-1-i by omega,← neg_sub,neg_dotProduct]

theorem reverse_action (h : IdentityOnLines q P g) :
    action q (P.back q) g.inverse = -action q P g := by
  have hv : g.inverse.rotate ((P.back q).u q) = P.u q := by
    simp only [Path.back,Nat.sub_self,← h.1,g.undo]
  have he : P.u q ⬝ᵥ g.inverse.rotate g.shift = g.rotate (P.u q) ⬝ᵥ g.shift := by
    rw [← g.inverse.rotate_dot (g.rotate (P.u q)) g.shift,g.undo]
  rw [action,reverse_sum,hv,g.inverse_shift,dotProduct_neg,he,action]
  abel

theorem reverse_identity (h : Valid (q+1) P) (hi : IdentityOnLines (q+1) P g) :
    IdentityOnLines (q+1) (P.back (q+1)) g.inverse := by
  obtain ⟨s,hs⟩ := hi.2
  have hv : g.inverse.rotate (P.u 0) = P.u (q+1) := by rw [← hi.1,g.undo]
  refine ⟨?_, -(s + P.travel 0),?_⟩
  · simpa only [Path.back,Nat.sub_self,Nat.sub_zero] using hv
  simp only [Path.back,Nat.zero_sub,Nat.sub_zero,Nat.add_sub_cancel,
    show q+1-q = 1 by omega]
  rw [h.line 0 (Nat.succ_pos q),hs,g.inverse_shift,g.inverse.rotate_add,
    g.inverse.rotate_add,g.inverse.rotate_add,g.undo,g.inverse.rotate_smul,
    g.inverse.rotate_smul,hv,neg_smul,add_smul]
  abel

end Ivrii.Formal
