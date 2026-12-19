module
public import TwoTermWeylLawLean.R9Ivrii.FiveGrowth

/-! # Two low-degree marks anywhere in a signed five-reflection path -/

public section
noncomputable section
namespace Ivrii.Formal

variable {n : ℕ} {P : Path n} {g : Motion n}

theorem formal_five_low_pair (hn : 1 ≤ n) (h : Valid 5 P) (hi : IdentityOnLines 5 P g)
    {i j : ℕ} (hij : i < j) (hj : j < 5)
    (ha : LowDegree (P.p (i+1))) (hb : LowDegree (P.p (j+1))) : action 5 P g = 0 := by
  have tail {Q : Path n} {b : Motion n} (hv : Valid 5 Q) (hc : IdentityOnLines 5 Q b)
      (hx : LowDegree (Q.p 4)) (hy : LowDegree (Q.p 5)) : action 5 Q b = 0 := by
    obtain ⟨s,hs⟩ := hc.2
    rw [← cycle_action (q := 4) hv hc.1 hs]
    exact formal_five_rear hn (hv.cycle hc.1 hs) (cycle_identity _ _ _ _) hx.light hy.light
  have gap {Q : Path n} {b : Motion n} (hv : Valid 5 Q) (hc : IdentityOnLines 5 Q b)
      (hx : LowDegree (Q.p 2)) (hy : LowDegree (Q.p 5)) : action 5 Q b = 0 := by
    obtain ⟨s,hs⟩ := hc.2
    rw [← cycle_action (q := 4) hv hc.1 hs]
    exact formal_five_ends hn (hv.cycle hc.1 hs) (cycle_identity _ _ _ _) hx.light hy.light
  have front {Q : Path n} {b : Motion n} (hv : Valid 5 Q) (hc : IdentityOnLines 5 Q b)
      (hx : LowDegree (Q.p 1)) (hy : LowDegree (Q.p 3)) : action 5 Q b = 0 := by
    obtain ⟨s,hs⟩ := hc.2
    rw [← cycle_action (q := 4) hv hc.1 hs]
    exact gap (hv.cycle hc.1 hs) (cycle_identity _ _ _ _) hy (hx.inverse b)
  obtain ⟨s,hs⟩ := hi.2
  have hv : Valid 5 (P.cycle 4 g s) := h.cycle hi.1 hs
  have hc := cycle_identity P 4 g s
  have he := cycle_action (q := 4) h hi.1 hs
  have hr := reverse_identity (q := 4) h hi
  have hf : i = 0 ∧ j = 1 ∨ i = 0 ∧ j = 2 ∨ i = 0 ∧ j = 3 ∨ i = 0 ∧ j = 4 ∨
      i = 1 ∧ j = 2 ∨ i = 1 ∧ j = 3 ∨ i = 1 ∧ j = 4 ∨ i = 2 ∧ j = 3 ∨
      i = 2 ∧ j = 4 ∨ i = 3 ∧ j = 4 := by omega
  rcases hf with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact neg_eq_zero.mp ((reverse_action hi).symm.trans (tail h.back hr hb ha))
  · exact front h hi ha hb
  · exact formal_five_ends hn h hi ha.light hb.light
  · exact he.symm.trans (tail hv hc hb (ha.inverse g))
  · exact neg_eq_zero.mp ((reverse_action hi).symm.trans
      (formal_five_rear hn h.back hr hb.light ha.light))
  · exact he.symm.trans (front hv hc ha hb)
  · exact gap h hi ha hb
  · exact formal_five_rear hn h hi ha.light hb.light
  · exact neg_eq_zero.mp ((reverse_action hi).symm.trans (front h.back hr hb ha))
  · exact tail h hi ha hb

theorem five_high_except_one (hn : 1 ≤ n) (h : Valid 5 P) (hi : IdentityOnLines 5 P g)
    (hne : action 5 P g ≠ 0) : ∃ i < 5, ∀ j < 5, j ≠ i → HighMirror (P.graph j) := by
  have high (i : ℕ) (hi' : i < 5) (hnl : ¬ LowDegree (P.p (i+1))) : HighMirror (P.graph i) := by
    obtain ⟨F,hz,hir,_,hp,_⟩ := (h.suffix (show i+1 ≤ 5 from hi')).contact_equation
      (five_algebraic hn h hi hne i hi')
    have hF : F ≠ 0 := fun he => hir.ne_zero (by rw [he,map_zero])
    exact ⟨F,hz,hir,lt_of_not_ge (fun hd => hnl ⟨F,hF,hp,hd⟩)⟩
  by_cases he : ∃ i < 5, LowDegree (P.p (i+1))
  · obtain ⟨i,hi',hl⟩ := he
    refine ⟨i,hi',fun j hj hj' => high j hj ?_⟩
    intro hl'
    rcases lt_or_gt_of_ne hj' with hlt|hlt
    · exact hne (formal_five_low_pair hn h hi hlt hi' hl' hl)
    · exact hne (formal_five_low_pair hn h hi hlt hj hl hl')
  exact ⟨0,by decide,fun j hj _ => high j hj (fun hl => he ⟨j,hj,hl⟩)⟩

end Ivrii.Formal
