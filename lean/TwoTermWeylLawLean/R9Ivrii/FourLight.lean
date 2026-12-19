module
public import TwoTermWeylLawLean.R9Ivrii.SecondPassable
public import TwoTermWeylLawLean.R9Ivrii.LowDegreeFour

/-! # A four-reflection identity with one light contact -/

public section
noncomputable section
namespace Ivrii.Formal

open NullArc

variable {n : ℕ} {P : Path n} {g : Motion n} {e : Axes n} {b : Vars n → R n}
local notation "ι" => algebraMap (R n) (PhaseFrac n)

theorem NullArc.Start.algebraic_pair (hs : Start P e b) (hn : 1 ≤ n) (h : Valid 2 P)
    (hp : ∀ i < 2, ¬ PlaneOrNonalgebraic (P.graph i) (P.p (i+1)))
    (hg : cut (PhaseFrac n) b P 2 ≠ cut (PhaseFrac n) b P 1) :
    BothEnds b P 2 e (scale ι (P.u 0) e) := by
  have H := hs.arbitrary (PhaseFrac n) hn (h.prefix (by decide : 1 ≤ 2))
  have hk : P.u 1 (e none) ≠ 0 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,ha⟩ := H
    exact fun h0 => ha.1 (by rw [Function.comp_apply,h0,map_zero])
  exact H.step hn h hs (h.second_passable hs hp hg hk)

theorem three_exclude_last (hn : 1 ≤ n) (h : Valid 3 P) (hs : Start P e b)
    (hp : ∀ i < 2, ¬ PlaneOrNonalgebraic (P.graph i) (P.p (i+1)))
    (hm : LightMark (P.p 3)) :
    scale ι (P.u 0) e ∉ cut (PhaseFrac n) b P 3 := by
  intro hx
  have H := hs.algebraic_pair hn (h.prefix (by decide)) hp (three_grows hn h hs hp hx)
  exact H.last.exclude_light hn h hs hm hx

theorem formal_four_third (hn : 1 ≤ n) (h : Valid 4 P) (hi : IdentityOnLines 4 P g)
    (hm : LightMark (P.p 3)) : action 4 P g = 0 := by
  obtain ⟨e,b,he,hl,hj⟩ := h.full
  have hs : Start P e b := ⟨he,hl,hj⟩
  by_contra hne
  exact three_exclude_last hn (h.prefix (by decide)) hs
    (fun i h' => four_algebraic hn h hi hne i (by omega)) hm
    (orientation_at_cut (q := 3) (PhaseFrac n) hn h hi hne hs)

theorem formal_four_last (hn : 1 ≤ n) (h : Valid 4 P) (hi : IdentityOnLines 4 P g)
    (hm : LightMark (P.p 4)) : action 4 P g = 0 := by
  obtain ⟨s,hp⟩ := hi.2
  rw [← cycle_action (q := 3) h hi.1 hp]
  exact formal_four_third hn (h.cycle hi.1 hp) (cycle_identity _ _ _ _) hm

/-- Only one of the four positions needs a noncircular equation, an
equation of degree at most three, or algebraically independent coordinates. -/
theorem formal_four_light (hn : 1 ≤ n) (h : Valid 4 P) (hi : IdentityOnLines 4 P g)
    {i : ℕ} (hi' : i < 4) (hm : LightMark (P.p (i+1))) : action 4 P g = 0 := by
  interval_cases i
  · have hz := formal_four_last hn h.back (reverse_identity (q := 3) h hi) hm
    rw [reverse_action hi] at hz
    exact neg_eq_zero.mp hz
  · have hz := formal_four_third hn h.back (reverse_identity (q := 3) h hi) hm
    rw [reverse_action hi] at hz
    exact neg_eq_zero.mp hz
  · exact formal_four_third hn h hi hm
  · exact formal_four_last hn h hi hm

theorem four_circular (hn : 1 ≤ n) (h : Valid 4 P) (hi : IdentityOnLines 4 P g)
    (hne : action 4 P g ≠ 0) (i : ℕ) (hi' : i < 4) :
    ∃ G : MvPolynomial (Axis n) ℝ, MvPolynomial.aeval (P.graph i).plot G = 0 ∧
      Irreducible (complexifyPoly (Axis n) G) ∧ 4 ≤ G.totalDegree ∧
      radial (n+1) ∣ topForm G ∧ gradient G (P.p (i+1)) ≠ 0 := by
  obtain ⟨G,hz,hir,_,hp,hd⟩ := (h.suffix (by omega : i+1 ≤ 4)).contact_equation
    (four_algebraic hn h hi hne i hi')
  have hn' : ¬ (NonCircular G ∨ G.totalDegree ≤ 3) :=
    fun ht => hne (formal_four_light hn h hi hi' (.inr ⟨G,hp,hd,ht⟩))
  exact ⟨G,hz,hir,lt_of_not_ge (fun ht => hn' (.inr ht)),
    Classical.byContradiction fun ht => hn' (.inl ht),hd⟩

end Ivrii.Formal
