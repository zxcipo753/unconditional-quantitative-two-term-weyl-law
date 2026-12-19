module
public import TwoTermWeylLawLean.R9Ivrii.SixInterval

/-! # A five-light-contact criterion for six reflections -/
public section
noncomputable section
namespace Ivrii.Formal
open NullArc
variable {n q : ℕ} {P : Path n} {g : Motion n} {e a f k : Axes n} {b c d t : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)
local notation "ι" => algebraMap (R n) (PhaseFrac n)

theorem Valid.different_left (h : Valid 2 P) (ht : P.travel 1 ≠ 0)
    (ha : ¬ PlaneOrNonalgebraic (P.graph 1) (P.p 2))
    (hl : NonquadricMirror (P.graph 0)) : DifferentMarks P := by
  intro e b a c hs hu he
  have hv := h.suffix (by decide : 1+1 ≤ 2)
  obtain ⟨f,d,hf,hd,hj⟩ := hv.full_at 1 (by decide)
  have hs' : Start ((P.suffix 1).suffix 1) f d := ⟨hf,hd,hj⟩
  have hr : Start (P.back 2) f d := ⟨hf,hd,hj⟩
  have hr' : Start ((P.back 2).suffix 1) a c :=
    ⟨hu.first,incident_shift_coordinates (q := 0) hv hu.chart,hu.jac⟩
  apply h.back.different_right (show -P.travel 1 ≠ 0 from neg_ne_zero.mpr ht) ha hl _ _ _ _ hr hr'
  rw [singleField_flip (Q := P.back 2) hv hu hs' rfl rfl,
    singleField_flip (Q := (P.back 2).suffix 1) (h.prefix (by decide : 1 ≤ 2)) hs hu rfl rfl]
  exact he.symm

theorem Six.force_four (h : Six P g) (hn : 1 ≤ n)
    (hA : LightMark (P.p 1)) (hD : LightMark (P.p 4)) (hE : LightMark (P.p 5))
    (hBC : DifferentMarks (P.suffix 1)) (hCD : DifferentMarks ((P.suffix 1).suffix 1)) :
    Recovers ((P.suffix 1).suffix 1) 4 := by
  by_contra ht
  obtain ⟨a,c,hs,hx⟩ := h.five_suffix hn
  let Q := P.suffix 1
  have hv : Valid 5 Q := h.valid.suffix (by decide : 1+5 ≤ 6)
  have ha : ∀ i < 5, ¬ PlaneOrNonalgebraic (Q.graph i) (Q.p (i+1)) :=
    fun i hi => h.algebraic hn (1+i) (by omega)
  have hg := third_grows_of_tail hv hs hx ha hCD ht
  have hb := hv.prefix (by decide : 2 ≤ 5)
  have hp := fun i (hi : i < 2) => ha i (by omega)
  have H := hs.algebraic_pair hn hb hp (hBC.grows hb hs hp)
  have hk : Q.u 2 (a none) ≠ 0 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hu⟩ := H
    exact fun hz => hu.1 (by rw [Function.comp_apply,hz,map_zero])
  have h3 := hv.prefix (by decide : 3 ≤ 5)
  have H' := H.step hn h3 hs ((LightMark.passable_or_equal (P := Q) (q := 2)
    (L := PhaseFrac n) hD h3 hs hk).resolve_right hg)
  obtain ⟨e,b,he,hb',hj⟩ := h.valid.full
  have hs' : Start P e b := ⟨he,hb',hj⟩
  have h5 := h.valid.prefix (by decide : 5 ≤ 6)
  exact (H'.prepend hn (h5.prefix (by decide)) hs hs' hA).exclude_light hn h5 hs' hE
    (scale_at_earlier_cut (PhaseFrac n) hs' h5 (by decide : 1 ≤ 5)
      (orientation_at_cut (q := 5) (PhaseFrac n) hn h.valid h.closes h.nonzero hs') a)

theorem formal_six_distinct (hn : 1 ≤ n) (hv : Valid 6 P) (hi : IdentityOnLines 6 P g)
    (hA : LightMark (P.p 1)) (hC : LightMark (P.p 3)) (hD : LightMark (P.p 4))
    (hE : LightMark (P.p 5)) (hF : LightMark (P.p 6))
    (hBC : DifferentMarks (P.suffix 1)) (hCD : DifferentMarks ((P.suffix 1).suffix 1))
    (hDE : DifferentMarks (((P.suffix 1).suffix 1).suffix 1)) :
    action 6 P g = 0 := by
  by_contra he
  have H : Six P g := ⟨hv,hi,he⟩
  have ht := (hv.suffix (by decide : 1+5 ≤ 6)).suffix (by decide : 1+4 ≤ 5)
  exact four_light_ends hn ht (fun i hij => H.algebraic hn (1+(1+i)) (by omega))
    hC hF hDE (H.force_four hn hA hD hE hBC hCD)

theorem formal_six_cubic_pair (hn : 1 ≤ n) (hv : Valid 6 P) (hi : IdentityOnLines 6 P g)
    (hA : LightMark (P.p 1)) (hC : LightMark (P.p 3)) (hD : LightMark (P.p 4))
    (hE : LightMark (P.p 5)) (hF : LightMark (P.p 6))
    (hc : NonquadricMirror (P.graph 2)) (hd : NonquadricMirror (P.graph 3)) :
    action 6 P g = 0 := by
  by_contra he
  have H : Six P g := ⟨hv,hi,he⟩
  have h5 := hv.suffix (by decide : 1+5 ≤ 6)
  have h4 := h5.suffix (by decide : 1+4 ≤ 5)
  have h3 := h4.suffix (by decide : 1+3 ≤ 4)
  apply he
  apply formal_six_distinct hn hv hi hA hC hD hE hF
  · exact (h5.prefix (by decide : 2 ≤ 5)).different_right
      (H.travel hn (by decide : 1+1 < 6)) (H.algebraic hn 1 (by decide)) hc
  · exact (h4.prefix (by decide : 2 ≤ 4)).different_right
      (H.travel hn (by decide : 2+1 < 6)) (H.algebraic hn 2 (by decide)) hd
  · exact (h3.prefix (by decide : 2 ≤ 3)).different_left
      (H.travel hn (by decide : 3+1 < 6)) (H.algebraic hn 4 (by decide)) hd

end Ivrii.Formal
