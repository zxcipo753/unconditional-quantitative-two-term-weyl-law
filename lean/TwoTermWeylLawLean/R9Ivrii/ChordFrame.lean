module
public import TwoTermWeylLawLean.R9Ivrii.ContactImages
import Mathlib.Tactic.Ring

/-! ## The two derivatives with respect to actual line coordinates -/

@[expose] public section
noncomputable section
open PowerSeries
namespace Ivrii.Formal.RayPlane.SecantMotion
open Transport

variable {L K M : Type} [Field L] [Field K] [CharZero K] [Field M]
    {R : RayPlane L} {E : Subfield L} {h : R.Ground E} {y : L}
    {A B : Derivation ℤ E E} {f : L →+* K} {φ : E →+* K}
    {D : Derivation ℤ K K} {a b : PowerSeries K} {j : E →+* PowerSeries K}
    (s : SecantMotion h y A B f φ D a b j) (J : SeriesChart D M)

include s

theorem left_line :
    J.minus f (R.G y) (R.x y) = J.ι b + J.minus f (R.G y) y * J.ι a := by
  rw [J.minus_apply,s.chord.left,map_add,map_mul,J.minus_apply]

theorem right_line :
    J.plus f (R.G y) (R.x y) = J.ι b + J.plus f (R.G y) y * J.ι a := by
  rw [J.plus_apply,s.chord.right,map_add,map_mul,J.plus_apply]

theorem frame [CharZero M] (hb : R.B y ≠ 0) (hc : R.G y (R.slope y) ≠ 0) :
    EndpointFrame J.rise J.fall (J.ι a) (J.ι b) (J.minus f (R.G y) y) (J.plus f (R.G y) y) := by
  have hu := J.slope_units s.chord.evenA (by
    rw [s.chord.slope,s.curve.graph]
    exact fun ht => hc (f.injective (ht.trans (map_zero _).symm)))
  refine ⟨J.rise_fall,?_,hu.1,hu.2,?_,?_⟩
  · rw [J.width (G_height hb)]
    exact mul_ne_zero two_ne_zero J.t_ne
  · have he := (J.minus_motion s.curve.graph (R.x y)).1
    rw [s.left_line J,map_add,Derivation.leibniz,(J.minus_motion s.curve.graph y).1,
      smul_zero,add_zero,smul_eq_mul] at he
    rw [neg_mul]
    exact eq_neg_of_add_eq_zero_left he
  · have he := (J.plus_motion s.curve.graph (R.x y)).2
    rw [s.right_line J,map_add,Derivation.leibniz,(J.plus_motion s.curve.graph y).2,
      smul_zero,add_zero,smul_eq_mul] at he
    rw [neg_mul]
    exact eq_neg_of_add_eq_zero_left he

theorem background
    (W : EndpointFrame J.rise J.fall (J.ι a) (J.ι b)
      (J.minus f (R.G y) y) (J.plus f (R.G y) y)) (v : E) :
    W.plane.A (J.ι (j v)) = J.ι (j (A v)) ∧ W.plane.B (J.ι (j v)) = J.ι (j (B v)) := by
  apply W.chain
  · simp only [J.rise_apply,J.hd,J.vd,s.param,s.height,map_add,map_mul]
    ring
  · simp only [J.fall_apply,J.hd,J.vd,s.param,s.height,map_add,map_mul]
    ring

theorem symmetry (v : E) : J.swap (J.ι (j v)) = J.ι (j v) := by
  rw [J.flip,s.even]

end Ivrii.Formal.RayPlane.SecantMotion
