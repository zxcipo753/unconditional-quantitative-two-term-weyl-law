module
public import TwoTermWeylLawLean.R9Ivrii.Pencil
import Mathlib.Tactic.Module

/-! ## The formal path theorem for zero and one reflection

Both cases allow an arbitrary final Euclidean isometry. We use only
a pencil of incoming directions and the already proved constancy. -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal
variable {n q : ℕ} {P : Path n} {g : Motion n}

theorem vary_action (h : Valid q P) (hi : IdentityOnLines q P g) (w : Weights n) :
    vary w (action q P g) = 0 := by
  rw [action_constant h hi, vary_const]

theorem Motion.rotate_smul (g : Motion n) (r : R n) (v : V n) :
    g.rotate (r • v) = r • g.rotate v :=
  Matrix.mulVec_smul _ _ _

theorem Motion.rotate_add (g : Motion n) (v w : V n) :
    g.rotate (v + w) = g.rotate v + g.rotate w :=
  Matrix.mulVec_add _ _ _

theorem Motion.rotate_zero (g : Motion n) : g.rotate 0 = 0 :=
  Matrix.mulVec_zero _

theorem formal_empty (hn : 1 ≤ n) (h : Valid 0 P) (hi : IdentityOnLines 0 P g) :
    action 0 P g = 0 := by
  obtain ⟨w, hw, a, b, ha, hp⟩ := h.full.pencil hn
  have he : g.rotate (variation w (P.p 0)) = variation w (P.p 0) := by
    apply smul_right_injective (V n) ha
    dsimp only
    rw [← g.rotate_smul, hp, g.rotate_smul, hi.1]
  obtain ⟨s, hs⟩ := hi.2
  have hact : action 0 P g = s := by simpa using signed_action h hi.1 hs
  rw [← hact] at hs
  have hd := congrArg (variation w) hs
  rw [variation_add, variation_add, variation_rotate, variation_shift, he,
    variation_smul, vary_action h hi, zero_smul, add_zero, add_zero] at hd
  exact (smul_eq_zero.mp (add_eq_left.mp hd.symm)).resolve_right hw

theorem formal_one (hn : 1 ≤ n) (h : Valid 1 P) (hi : IdentityOnLines 1 P g) :
    action 1 P g = 0 := by
  obtain ⟨w, hw, hp⟩ := first_pencil hn h Nat.one_pos
  obtain ⟨s, hs⟩ := hi.2
  have hact : action 1 P g = P.travel 0 + s := by simpa using signed_action h hi.1 hs
  have he : P.p 1 = g.rotate (P.p 1) + g.shift + action 1 P g • P.u 0 := by
    calc
      _ = P.p 0 + P.travel 0 • P.u 0 := h.line 0 Nat.one_pos
      _ = _ := by rw [hs, hact, add_smul, add_assoc, add_comm (s • P.u 0)]
  have hd := congrArg (variation w) he
  rw [variation_add, variation_add, variation_rotate, variation_shift, hp,
    g.rotate_zero, variation_smul, vary_action h hi, zero_smul, add_zero, add_zero, zero_add] at hd
  exact (smul_eq_zero.mp hd.symm).resolve_right hw

theorem formal_upto_one (hn : 1 ≤ n) (hq : q ≤ 1) (h : Valid q P)
    (hi : IdentityOnLines q P g) : action q P g = 0 := by
  rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl
  · exact formal_empty hn h hi
  · exact formal_one hn h hi

end Ivrii.Formal
