module
public import TwoTermWeylLawLean.R9Ivrii.AdditionalParameters
import Mathlib.Tactic.Ring

/-! ## Freeness of the second endpoint over the entire first copy -/

public section
noncomputable section
open PowerSeries Set
namespace Ivrii.Formal.RayPlane.SecantMotion
open Transport

variable {L K M : Type} [Field L] [Field K] [CharZero K] [Field M]
    {R : RayPlane L} {E : Subfield L} {h : R.Ground E} {y : L}
    {A B : Derivation ℤ E E} {f : L →+* K} {φ : E →+* K}
    {D : Derivation ℤ K K} {a b : PowerSeries K} {j : E →+* PowerSeries K}
    (s : SecantMotion h y A B f φ D a b j) (J : SeriesChart D M)

include s

theorem constants (r : R.consts) :
    J.ι (j (h.incl r)) = J.minus f (R.G y) (r : L) := by
  rw [← s.symmetry J (h.incl r),s.fixed,J.flip,J.minus_apply]

theorem ambient :
    ∃ (T : Subfield M) (S : Set E), h.Spans S ∧
      (J.minus f (R.G y)).fieldRange ≤ T ∧ (J.plus f (R.G y)).fieldRange ≤ T ∧
      AlgebraicIndependent T (fun i : S => J.ι (j i.val)) := by
  obtain ⟨S,hs,hi⟩ := s.curve.free
  let v := fun i : S => j i.val
  have hi' : AlgebraicIndependent f.fieldRange (constantCoeff ∘ v) := by
    simpa only [Function.comp_def,v,s.initial] using hi
  obtain ⟨T,hp,hm,hu⟩ := independent_over_flows f (R.G y) hi' J.ι J.inj
  refine ⟨T,S,hs,?_,?_,hu⟩
  · intro z hz
    obtain ⟨v,rfl⟩ := RingHom.mem_fieldRange.mp hz
    exact hm v
  · intro z hz
    obtain ⟨v,rfl⟩ := RingHom.mem_fieldRange.mp hz
    exact hp v

theorem independent [CharZero L] [CharZero M] (ht : Transcendental E y)
    (hy : R.D y y = 0) (hb : R.B y ≠ 0) :
    Transcendental (J.ι.comp j).fieldRange (J.minus f (R.G y) y) ∧
      Transcendental (generated (J.ι.comp j).fieldRange
        ((J.minus f (R.G y)).fieldRange : Set M)) (J.plus f (R.G y) y) := by
  let g := J.minus f (R.G y)
  let p := J.plus f (R.G y)
  let e := J.ι.comp j
  let H := g.fieldRange
  let C := R.consts.map g
  have ch : C ≤ H := by
    rintro _ ⟨x,_,rfl⟩
    exact RingHom.mem_fieldRange.mpr ⟨_,rfl⟩
  have mem (z : L) : g z ∈ H := RingHom.mem_fieldRange.mpr ⟨_,rfl⟩
  have st : ∀ x ∈ H, J.rise x = 0 := by
    intro x hx
    obtain ⟨z,rfl⟩ := RingHom.mem_fieldRange.mp hx
    exact (J.minus_motion s.curve.graph z).1
  have hr := h.separate ht hy hb (g := p) (fun z => (J.plus_motion s.curve.graph z).1) st
  have hx := image_transcendental g (h.point ht)
  rw [map_root] at hx
  obtain ⟨hl,hp,hb'⟩ := join_coordinates ch (s.left_line J) (s.right_line J)
    (image_transcendental g (R.height_free hb)) hx hr.1 hr.2 (mem _) (mem _)
  obtain ⟨T,S,hS,hg,hp',hu⟩ := s.ambient J
  have mt (z : L) : p z ∈ T := hp' (RingHom.mem_fieldRange.mpr ⟨_,rfl⟩)
  have ma : J.ι a ∈ T := by
    have hn : p y - g y ≠ 0 := by
      rw [show p y - g y = 2 * J.t from J.width (G_height hb)]
      exact mul_ne_zero two_ne_zero J.t_ne
    have hq : J.ι a = (p (R.x y) - g (R.x y)) / (p y - g y) := by
      apply (eq_div_iff hn).mpr
      unfold p g
      rw [s.left_line J,s.right_line J]
      ring
    rw [hq]
    exact T.div_mem (T.sub_mem (mt _) (hg (mem _))) (T.sub_mem (mt _) (hg (mem _)))
  have ht' : insertRoot H (J.ι a) ≤ T := insertRoot_le hg ma
  have hk (r) : e (h.incl r) ∈ C :=
    Subfield.mem_map.mpr ⟨_,r.2,(s.constants J r).symm⟩
  have hA : e h.a = J.ι a := congrArg J.ι s.coordA
  have hB : e h.b = J.ι b := congrArg J.ι s.coordB
  let F := insertRoot (insertRoot C (J.ι a)) (J.ι b)
  have hf : F ≤ T := insertRoot_le (insertRoot_le (ch.trans hg) ma) (ht' hb')
  have hl' := hS.preserves (j := e)
    (fun r => le_insertRoot _ _ (le_insertRoot _ _ (hk r)))
    (hA.symm ▸ le_insertRoot _ _ (root_mem C (J.ι a)) : e h.a ∈ F)
    (hB.symm ▸ root_mem _ _ : e h.b ∈ F) hf hl (hg (mem _)) hu
  have hr' := hS.preserves (j := e)
    (fun r => le_insertRoot H (J.ι a) (ch (hk r)))
    (hA.symm ▸ root_mem H (J.ι a)) (hB.symm ▸ hb') ht' hp (mt _) hu
  exact ⟨fun he => hl' (algebraic_mono (fun _ hz => generated_mem _ hz) he),
    fun he => hr' (algebraic_mono (generated_le (fun _ hz => generated_mem _ hz)
      (fun _ hz => le_generated _ _ (le_insertRoot _ _ hz))) he)⟩

end Ivrii.Formal.RayPlane.SecantMotion
