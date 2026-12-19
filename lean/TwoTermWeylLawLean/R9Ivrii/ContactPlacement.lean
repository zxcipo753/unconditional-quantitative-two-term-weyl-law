module
public import TwoTermWeylLawLean.R9Ivrii.PositionMap
import Mathlib.Tactic.Ring

/-! ## An embedding of the incidence field at the first endpoint -/

public section
noncomputable section
open PowerSeries
namespace Ivrii.Formal.RayPlane.SecantMotion

variable {L K M : Type} [Field L] [Field K] [CharZero K] [Field M]
    {R : RayPlane L} {E : Subfield L} {h : R.Ground E} {y : L}
    {A B : Derivation ℤ E E} {f : L →+* K} {φ : E →+* K}
    {D : Derivation ℤ K K} {a b : PowerSeries K} {j : E →+* PowerSeries K}
    (s : SecantMotion h y A B f φ D a b j) (J : SeriesChart D M)
    (W : EndpointFrame J.rise J.fall (J.ι a) (J.ι b)
      (J.minus f (R.G y) y) (J.plus f (R.G y) y))

include s

theorem placement (hb : R.B y ≠ 0) :
    Placement h W.plane y (J.ι.comp j) (J.minus f (R.G y)) := by
  refine ⟨congrArg J.ι s.coordA,congrArg J.ι s.coordB,?_,?_,s.constants J,s.left_line J,?_,?_⟩
  · intro v
    rw [← s.curve.ground.left v]
    exact ⟨(A v).2,(s.background J W v).1.symm⟩
  · intro v
    rw [← s.curve.ground.right v]
    exact ⟨(B v).2,(s.background J W v).2.symm⟩
  · intro v
    rw [W.left_pencil,(J.minus_motion s.curve.graph v).1,mul_zero]
  · intro v
    let g := J.minus f (R.G y)
    have he : J.fall (g v) = g (R.G y v) * J.fall (g y) := by
      unfold g
      rw [(J.minus_motion s.curve.graph v).2,(J.minus_motion s.curve.graph y).2,
        G_height hb,map_one,mul_one,mul_comm]
    have hz : J.rise (g v) = g (R.G y v) * J.rise (g y) := by
      unfold g
      rw [(J.minus_motion s.curve.graph v).1,(J.minus_motion s.curve.graph y).1,mul_zero]
    exact (W.transport hz he (J.minus_motion s.curve.graph y).1 rfl).2

end Ivrii.Formal.RayPlane.SecantMotion
