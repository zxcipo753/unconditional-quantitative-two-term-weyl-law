module
public import TwoTermWeylLawLean.R9Ivrii.TangentCurve

/-! ## Background field along the secant, with both parameter derivatives -/

@[expose] public section
noncomputable section
open PowerSeries Set
namespace Ivrii.Formal.RayPlane
open Transport

variable {L K : Type} [Field L] [Field K] [CharZero K] {R : RayPlane L}
    {E : Subfield L} {h : R.Ground E} {y : L} {A B : Derivation ℤ E E}
    {f : L →+* K} {φ : E →+* K} {D : Derivation ℤ K K} {a b : PowerSeries K}

structure SecantMotion (h : R.Ground E) (y : L) (A B : Derivation ℤ E E)
    (f : L →+* K) (φ : E →+* K) (D : Derivation ℤ K K) (a b : PowerSeries K)
    (j : E →+* PowerSeries K) : Prop where
  curve : TangentCurve h y A B f φ D
  chord : Secant f R y a b
  initial : ∀ v, constantCoeff (j v) = φ v
  even : ∀ v, rev (j v) = j v
  coordA : j h.a = a
  coordB : j h.b = b
  fixed : ∀ r, j (h.incl r) = flow f (R.G y) (r : L)
  height : ∀ v, d⁄dX (j v) = d⁄dX a * j (A v) + d⁄dX b * j (B v)
  param : ∀ v, horizontal D (j v) = horizontal D a * j (A v) + horizontal D b * j (B v)

theorem TangentCurve.chord (H : TangentCurve h y A B f φ D)
    (hb : R.B y ≠ 0) (s : Secant f R y a b) :
    ∃ j, SecantMotion h y A B f φ D a b j := by
  let j := Transport.lift φ A B (d⁄dX a) (d⁄dX b)
  have H' := H.ground
  have h1 : φ h.a = constantCoeff a := H.slope.trans s.slope.symm
  have h2 : φ h.b = constantCoeff b := H.offset.trans s.offset.symm
  have he := transport_coords H'.Aa H'.Bb H'.Ab H'.Ba h1 h2
  refine ⟨j,H,s,lift_initial _ _ _ _ _,lift_even φ A B a b s.evenA s.evenB,he.1,he.2,?_,
    lift_equation _ _ _ _ _,parameter_rule H'.commute a b ?_⟩
  · intro r
    have hj : j (h.incl r) = C (φ (h.incl r)) :=
      solve_constant φ A B _ _ _ (H'.consts r).1 (H'.consts r).2
    rw [hj,H.fixed,flow_constant f _ ((common_G hb (R.C_fixed y r.2)).mpr r.2)]
  · intro v
    rw [← h1,← h2,H.line]

theorem TangentCurve.motion (H : TangentCurve h y A B f φ D)
    (hb : R.B y ≠ 0) : ∃ a b j, SecantMotion h y A B f φ D a b j := by
  obtain ⟨a,b,s⟩ := secant_exists f hb
  exact ⟨a,b,H.chord hb s⟩

end Ivrii.Formal.RayPlane
