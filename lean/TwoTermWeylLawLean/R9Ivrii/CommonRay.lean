module
public import TwoTermWeylLawLean.R9Ivrii.MinimalTransfer

/-! ## The common-ray theorem for a free height in a two-coordinate slice

At a generic tangent the two formal endpoint embeddings are exchanged
by reversal of the transverse parameter. Their intersection and the
Darboux equation force the minimal polynomial of a different contact
to descend to the background field. -/

public section
noncomputable section
open Polynomial
namespace Ivrii.Formal.RayPlane

variable {L : Type} [Field L] [CharZero L] {E : Subfield L} {R : RayPlane L} {y z : L}

theorem Ground.common_ray (h : R.Ground E) (hy : R.D y y = 0)
    (hb : R.B y ≠ 0) (ht : Transcendental E y)
    (hz : R.D z z = 0) (hne : z ≠ y) (ht' : Transcendental E z) :
    Transcendental (R.incident E y) z := by
  intro hm
  obtain ⟨K,hK,hK',A,B,f,φ,D,hc⟩ := h.tangentCurve hy hb ht
  obtain ⟨a,b,e,s⟩ := hc.motion hb
  obtain ⟨M,hM,hM',⟨J⟩⟩ := SeriesChart.exists_chart D
  have h0 := curvature_ne hy hb (h.point ht)
  have W := s.frame J hb h0
  have w := s.fold J W hb h0
  have p := s.placement J W hb
  obtain ⟨hl,hr⟩ := s.independent J ht hy hb
  obtain ⟨j,q⟩ := p.join hy ht hl
  obtain ⟨h1,h2⟩ := q.motion p hy hb
  obtain ⟨k,hk⟩ := minimal_transfer (R := R) (T := W.plane) h1 h2 hz hm
  let v : R.incident E y := ⟨y,generated_mem _ ((R.fixed_iff y y).mpr hy)⟩
  have hv : j v = J.minus f (R.G y) y := (q.fixed _ (fun _ => hy)).eval v.2
  have hp := minimal_nonzero (j := j) hm v hne
  rw [hv] at hp
  have hr' : Transcendental j.fieldRange (J.plus f (R.G y) y) :=
    fun he => hr (algebraic_mono q.range_le he)
  have hs := w.symmetric hk hp (minimal_free hm hr') (minimal_scalar hm ht')
  apply ht'
  apply minimal_descend hm
  intro n
  apply (s.descent J W hy hb ht q _).mp
  have he := congrArg (fun P : M[X] => P.coeff n) hs
  simp only [coeff_map] at he
  exact he.symm

end Ivrii.Formal.RayPlane
