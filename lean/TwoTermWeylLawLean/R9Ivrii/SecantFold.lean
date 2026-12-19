module
public import TwoTermWeylLawLean.R9Ivrii.ExchangeRates

/-! ## The formal secant realizes all hypotheses of diagonal symmetry -/

public section
noncomputable section
open PowerSeries
namespace Ivrii.Formal.RayPlane.SecantMotion
open Transport

variable {L K M : Type} [Field L] [Field K] [CharZero K] [Field M]
    {R : RayPlane L} {E : Subfield L} {h : R.Ground E} {y : L}
    {A B : Derivation ℤ E E} {f : L →+* K} {φ : E →+* K}
    {D : Derivation ℤ K K} {a b : PowerSeries K} {j : E →+* PowerSeries K}
    (s : SecantMotion h y A B f φ D a b j) (J : SeriesChart D M)
    (W : EndpointFrame J.rise J.fall (J.ι a) (J.ι b)
      (J.minus f (R.G y) y) (J.plus f (R.G y) y))

include s

theorem fold (hb : R.B y ≠ 0) (hc : R.G y (R.slope y) ≠ 0) :
    J.Fold W.plane (J.minus f (R.G y) y) (J.plus f (R.G y) y)
      (f y) (D (constantCoeff a))⁻¹ := by
  have h0 : D (constantCoeff a) ≠ 0 := by
    rw [s.chord.slope,s.curve.graph]
    exact fun hh => hc (f.injective (hh.trans (map_zero _).symm))
  obtain ⟨hl,hr⟩ := J.rates W s.chord.evenA h0
  have hx := J.exchange W s.chord.evenA s.chord.evenB
  refine ⟨⟨_,rfl,(rev_zero _).trans (flow_initial _ _ _)⟩,⟨_,rfl,flow_initial _ _ _⟩,?_,
    inv_ne_zero h0,(s.placement J W hb).pencil _,?_,hl,hr,J.switch _,
    fun z => (hx z).1,fun z => (hx z).2⟩
  · intro n he
    have hd := s.curve.graph y
    rw [he,D.map_natCast,G_height hb,map_one] at hd
    exact zero_ne_one hd
  · rw [W.right_pencil,(J.plus_motion s.curve.graph y).2,mul_zero]

end Ivrii.Formal.RayPlane.SecantMotion
