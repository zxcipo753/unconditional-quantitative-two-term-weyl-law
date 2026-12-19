module

public import TwoTermWeylLawLean.R9Ivrii.HeadFree
public import TwoTermWeylLawLean.R9Ivrii.SectionDescent

/-! # Extending a null line across the ends of a marked interval -/

@[expose] public section
noncomputable section
namespace Ivrii.Formal.NullArc

variable {n q : ℕ} {P : Path n} {e a : Axes n} {c : Vars n → R n}
  {L : Type} [Field L] [CharZero L] [Algebra (R n) L] [IsFractionRing (R n) L]
  [Algebra ℝ L] [IsScalarTower ℝ (R n) L] {x : L}
local notation "ι" => algebraMap (R n) L

/-- A contact where degree at least two suffices for a finite branch.
The nonalgebraic case uses freeness or redundancy. -/
def LightMark (p : V n) : Prop :=
  AlgebraicIndependent ℝ p ∨ ∃ F : MvPolynomial (Axis n) ℝ,
    MvPolynomial.aeval p F = 0 ∧ gradient F p ≠ 0 ∧ (NonCircular F ∨ F.totalDegree ≤ 3)

theorem LightMark.of_regular {p : V n} (h : RegularMark p) : LightMark p := by
  obtain ⟨F, hf, hz, hg⟩ := h
  exact .inr ⟨F, hz, hg, .inl hf⟩

theorem LightMark.passable_or_equal (hm : LightMark (P.p (q+1))) (h : Valid (q+1) P)
    (hs : Start P e c) {k : Axis n} (hk : P.u q k ≠ 0) :
    Passable L c P q k ∨ cut L c P (q+1) = cut L c P q := by
  let E := cut L c P q
  let y := ι (P.p (q+1) k)
  by_cases ha : IsAlgebraic E y
  · by_cases hy : y ∈ E
    · exact .inr (step_eq_of_height_mem L h hs.first hs.chart hs.jac hk hy)
    have hd : 2 ≤ heightDegree L c P q k :=
      (minpoly.two_le_natDegree_iff ha.isIntegral).mpr (by
        rintro ⟨z, he⟩
        exact hy (he ▸ z.2))
    rcases hm with hn | ⟨F, hz, hg, hf⟩
    · exact .inr (nonalgebraic_dependent_step L h hs.first hs.chart hs.jac hn hk ha)
    refine .inl (.inr ⟨F,hz,hg,?_⟩)
    exact hf.imp_right fun _ => by omega
  · exact .inl (.inl ⟨k,ha⟩)

theorem AtCut.light (H : AtCut c P q a x) (hn : 1 ≤ n) (h : Valid (q+1) P)
    (hs : Start P e c) (hm : LightMark (P.p (q+1))) :
    AtCut c P (q+1) a x ∨ cut L c P (q+1) = cut L c P q := by
  have hk : P.u q (a none) ≠ 0 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,ha⟩ := H
    exact fun he => ha.1 (by rw [Function.comp_apply, he, map_zero])
  exact (hm.passable_or_equal h hs hk).imp_left (H.step hn h hs)

theorem AtCut.exclude_light (H : AtCut c P q a x) (hn : 1 ≤ n) (h : Valid (q+1) P)
    (hs : Start P e c) (hm : LightMark (P.p (q+1))) : x ∉ cut L c P (q+1) := by
  rcases H.light hn h hs hm with H'|he
  · exact H'.exclude
  · rw [he]
    exact H.exclude

theorem AtCut.exclude_two (H : AtCut c P q a x) (hn : 1 ≤ n) (h : Valid (q+2) P)
    (hs : Start P e c) (hm : LightMark (P.p (q+1))) (hm' : LightMark (P.p (q+2)))
    (he : cut L c P (q+1) ≠ cut L c P q) : x ∉ cut L c P (q+2) :=
  ((H.light hn (h.prefix (Nat.le_succ _)) hs hm).resolve_right he).exclude_light hn h hs hm'

/-- Any two markings have a compatible null arc if the second is light
and genuinely enlarges the first marked field. -/
theorem Start.pair_light (hs : Start P e c) (hn : 1 ≤ n) (h : Valid 2 P)
    (hm : LightMark (P.p 2)) (he : cut L c P 2 ≠ cut L c P 1) :
    BothEnds c P 2 e (scale ι (P.u 0) e) := by
  have H := hs.arbitrary L hn (h.prefix (by decide : 1 ≤ 2))
  have hk : P.u 1 (e none) ≠ 0 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,ha⟩ := H
    exact fun h0 => ha.1 (by rw [Function.comp_apply,h0,map_zero])
  exact H.step hn h hs ((hm.passable_or_equal h hs hk).resolve_right he)

end Ivrii.Formal.NullArc
