module
public import TwoTermWeylLawLean.R9Ivrii.FourWord

/-! # The direction is irrational after any three nonlinear algebraic marks -/

public section
noncomputable section
namespace Ivrii.Formal
open NullArc

variable {n q : ℕ} {P : Path n} {g : Motion n} {e : Axes n} {b : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)
local notation "ι" => algebraMap (R n) (PhaseFrac n)

theorem Valid.high_or_light (h : Valid 1 P)
    (ha : ¬ PlaneOrNonalgebraic (P.graph 0) (P.p 1)) :
    HighMirror (P.graph 0) ∨ LightMark (P.p 1) := by
  obtain ⟨F,hf,hir,_,hp,hg⟩ := h.contact_equation ha
  by_cases hd : 4 ≤ F.totalDegree
  · exact .inl ⟨F,hf,hir,hd⟩
  · exact .inr (.inr ⟨F,hp,hg,.inr (by omega)⟩)

theorem three_algebraic_exclude (hn : 1 ≤ n) (h : Valid 3 P) (hs : Start P e b)
    (ha : ∀ i < 3, ¬ PlaneOrNonalgebraic (P.graph i) (P.p (i+1))) :
    scale ι (P.u 0) e ∉ cut (PhaseFrac n) b P 3 := by
  intro hx
  rcases (h.prefix (by decide : 1 ≤ 3)).high_or_light (ha 0 (by decide)) with hl|hl
  · rcases (h.suffix (by decide : 2+1 ≤ 3)).high_or_light (ha 2 (by decide)) with hr|hr
    · obtain ⟨G,hz,hir,hd,_⟩ := (h.suffix (by decide : 1+1 ≤ 3)).contact_equation
        (ha 1 (by decide))
      obtain ⟨a,c,he,hc,hj⟩ := h.full_at 1 (by decide)
      have ht : Start (P.suffix 1) a c := ⟨he,hc,hj⟩
      apply three_outer_exclude hn h hs ht hl ⟨G,hz,hir,hd⟩ hr
      have hy := scale_at_earlier_cut (PhaseFrac n) hs h (by decide : 1 ≤ 3) hx a
      have hm := imaginaryBase_mem (fracToAlg n) (phaseI n) hy
      rw [scale,map_inv₀] at hm
      rw [pathField_complex_eq]
      exact hm
    · exact three_exclude_last hn h hs (fun i hi => ha i (by omega)) hr hx
  · obtain ⟨a,c,hc,hd,hj⟩ := h.full_at 3 le_rfl
    have ht : Start (P.back 3) a c := ⟨hc,hd,hj⟩
    have hr := (reversed_field (PhaseFrac n) h hs.first hs.chart hc hd).2.mp hx
    refine three_exclude_last hn h.back ht ?_ hl hr
    intro i hi
    rw [P.back_contact (by omega : i < 3)]
    exact ha _ (by omega)

/-- Three consecutive nonlinear algebraic contacts followed by an
arbitrarily long sequence of planar or nonalgebraic marks. -/
theorem formal_three_then_free (hn : 1 ≤ n) (h : Valid (q+1) P)
    (hi : IdentityOnLines (q+1) P g) (hq : 3 ≤ q)
    (ha : ∀ i < 3, ¬ PlaneOrNonalgebraic (P.graph i) (P.p (i+1)))
    (hf : ∀ i, 3 ≤ i → i < q → PlaneOrNonalgebraic (P.graph i) (P.p (i+1))) :
    action (q+1) P g = 0 := by
  obtain ⟨a,c,he,hc,hj⟩ := h.full
  have hs : Start P a c := ⟨he,hc,hj⟩
  by_contra hne
  have hv := h.prefix (Nat.le_succ q)
  exact three_algebraic_exclude hn (hv.prefix hq) hs ha
    (strip_nonalgebraic_orientation (PhaseFrac n) hv he hc hj hq hf
      (orientation_at_cut (PhaseFrac n) hn h hi hne hs))

end Ivrii.Formal
