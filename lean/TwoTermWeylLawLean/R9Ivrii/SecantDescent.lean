module
public import TwoTermWeylLawLean.R9Ivrii.IncidentIntersection

/-! ## The part fixed by endpoint exchange is exactly the original background -/

public section
noncomputable section
open Set PowerSeries
namespace Ivrii.Formal.RayPlane.SecantMotion

variable {L K M : Type} [Field L] [Field K] [CharZero K] [Field M]
    {R : RayPlane L} {E : Subfield L} {h : R.Ground E} {y : L}
    {A B : Derivation ℤ E E} {f : L →+* K} {φ : E →+* K}
    {D : Derivation ℤ K K} {a b : PowerSeries K} {j : E →+* PowerSeries K}
    (s : SecantMotion h y A B f φ D a b j) (J : SeriesChart D M)
    (W : EndpointFrame J.rise J.fall (J.ι a) (J.ι b)
      (J.minus f (R.G y) y) (J.plus f (R.G y) y))
    {i : R.incident E y →+* M}

include s

theorem opposite (q : OnIncident R y (J.ι.comp j) (J.minus f (R.G y)) i) :
    OnIncident R y (J.ι.comp j) (J.plus f (R.G y)) (J.swap.comp i) := by
  constructor
  · intro r
    have he := (q.base r).post J.swap
    rw [show J.swap ((J.ι.comp j) r) = (J.ι.comp j) r from s.symmetry J r] at he
    exact he
  · intro x hx
    have he := (q.fixed x hx).post J.swap
    rw [J.switch'] at he
    exact he

include W in
theorem descent [CharZero L] [CharZero M] (hy : R.D y y = 0)
    (hb : R.B y ≠ 0) (ht : Transcendental E y)
    (q : OnIncident R y (J.ι.comp j) (J.minus f (R.G y)) i) (v : R.incident E y) :
    J.swap (i v) = i v ↔ (v : L) ∈ E := by
  let P := W.plane
  let e := J.ι.comp j
  let p := J.plus f (R.G y)
  constructor
  · intro he
    have hp : ∀ r, P.D (p y) (p r) = 0 := by
      intro r
      rw [show P.D (p y) (p r) = _ from W.right_pencil _,(J.plus_motion s.curve.graph r).2,
        mul_zero]
    obtain ⟨hf,ha,hb',hc⟩ := q.ray_base (s.placement J W hb) hy hb
    have ht' : Transcendental i.fieldRange (p y) := fun hh =>
      (s.independent J ht hy hb).2 (algebraic_mono q.range_le hh)
    have hle : i.fieldRange ⊓ P.incident e.fieldRange (p y) ≤ e.fieldRange :=
      hf.free_intersection q.base_le ha hb' hc ht' (hp y)
    have hr : p.fieldRange ≤ P.fixedField (p y) := by
      intro z hz
      obtain ⟨r,rfl⟩ := RingHom.mem_fieldRange.mp hz
      exact fun _ => hp _
    apply q.base_of_range v
    apply hle
    refine ⟨RingHom.mem_fieldRange.mpr ⟨_,rfl⟩,?_⟩
    have ho : (J.swap.comp i).fieldRange ≤ P.incident e.fieldRange (p y) :=
      (s.opposite J q).range_le.trans (generated_le (le_generated _ _)
        (fun _ hz => generated_mem _ (hr hz)))
    exact ho (RingHom.mem_fieldRange.mpr ⟨v,he⟩)
  · intro hv
    have he : i v = e ⟨v,hv⟩ := (q.base ⟨v,hv⟩).eval v.2
    rw [he]
    exact s.symmetry J _

end Ivrii.Formal.RayPlane.SecantMotion
