module
public import TwoTermWeylLawLean.R9Ivrii.SheetCompositum
public import TwoTermWeylLawLean.R9Ivrii.SymSplitPairDescent

/-! # Two high-degree contacts on a common line -/

@[expose] public section
noncomputable section
namespace Ivrii.Formal
open Polynomial NullArc

variable {M : Type} [Field M] [CharZero M] [Algebra ℂ M] [Algebra ℝ M]
  [IsScalarTower ℝ ℂ M] [IsAlgClosed M] {n : ℕ} {e : Axes n} {c : Vars n → M}
  {H L : Subfield M}

def HighSheet (e : Axes n) (c : Vars n → M) (H : Subfield M) : Prop :=
  ∃ (F : MvPolynomial (Axis n) ℝ) (y : M) (i : Fin n),
    Nonempty (TangentSlice c y i) ∧ Irreducible (complexifyPoly (Axis n) F) ∧
    4 ≤ F.totalDegree ∧ (lineSectionPolyC e c (complexifyPoly (Axis n) F)).eval y = 0 ∧
    H = insertRoot (sectionBase c).toSubfield y

def AlgebraicSheet (e : Axes n) (c : Vars n → M) (H : Subfield M) : Prop :=
  ∃ (F : MvPolynomial (Axis n) ℝ) (y : M) (i : Fin n),
    Nonempty (TangentSlice c y i) ∧ Irreducible (complexifyPoly (Axis n) F) ∧
    2 ≤ F.totalDegree ∧ (lineSectionPolyC e c (complexifyPoly (Axis n) F)).eval y = 0 ∧
    H = insertRoot (sectionBase c).toSubfield y

def SheetOver (K H : Subfield M) (z : M) : Prop :=
  K = H ∨ ∃ (N : Subfield M) (m : ℕ) (δ : M), 3 ≤ m ∧ SymSplit K H N m δ ∧ z ∉ N

omit [CharZero M] [Algebra ℂ M] [Algebra ℝ M] [IsScalarTower ℝ ℂ M] [IsAlgClosed M] in
theorem SheetOver.primitive {z : M} (h : SheetOver H L z) : H = L ∨ SimpleExtension H L := by
  rcases h with h|⟨_,_,_,_,hs,_⟩
  · exact Or.inl h
  · exact Or.inr hs.simple

theorem TangentSlice.no_direction {F : MvPolynomial (Axis n) ℝ} {y : M} {i : Fin n}
    (w : TangentSlice c y i) (hc : AlgebraicIndependent ℂ c)
    (hf : Irreducible (complexifyPoly (Axis n) F)) (hd : 2 ≤ F.totalDegree)
    (hy : (lineSectionPolyC e c (complexifyPoly (Axis n) F)).eval y = 0)
    {z : M} (hz : z^2 = 1 + ∑ k : Fin n, c (.inl k)^2) :
    z ∉ (sectionClosure e c (complexifyPoly (Axis n) F)).toSubfield := by
  intro hx
  have hn : 1 ≤ n := by have := i.isLt; omega
  obtain ⟨j,hj⟩ := w.specializes hc
  obtain ⟨s,hs⟩ := hj.direction hc hn
  have he : ((1 + ∑ k : Fin n, sectionCoords c (.inl k)^2 : sectionBase c) : M) = z^2 := by
    rw [hz]
    simp [sectionCoords]
  have hm : z^2 ∈ sectionBase c := hz.symm ▸ line_direction_mem ℂ c
  apply line_nonsquare hn hc _ hz
  exact hj.descend e hc hf hd hy hx hm
    (hs.trans (congrArg j (Subtype.ext he)))

/-- Adjoining an outer contact over its neighbour either adds nothing or
gives a symmetric sheet whose full normal closure omits the direction. -/
theorem HighSheet.over_algebraic (h : HighSheet e c H) (l : AlgebraicSheet e c L)
    (hc : AlgebraicIndependent ℂ c) {z : M} (hz : z^2 = 1 + ∑ k : Fin n, c (.inl k)^2) :
    SheetOver L (H ⊔ L) z := by
  obtain ⟨F,y,i,⟨w⟩,hf,hd,hy,rfl⟩ := h
  obtain ⟨G,t,k,⟨v⟩,hg,he,ht,rfl⟩ := l
  by_cases hyt : y = t
  · subst t
    left; simp
  right
  have hout := w.no_direction hc hf (by omega) hy hz
  by_cases hdv : complexifyPoly (Axis n) F ∣ complexifyPoly (Axis n) G
  · have hge : 4 ≤ G.totalDegree := by
      have hh := MvPolynomial.totalDegree_le_of_dvd_of_isDomain hdv hg.ne_zero
      rw [TangentSlice.complex_degree,TangentSlice.complex_degree] at hh
      exact hd.trans hh
    have hy' : (lineSectionPolyC e c (complexifyPoly (Axis n) G)).eval y = 0 := by
      obtain ⟨R,hr⟩ := hdv
      rw [hr]
      unfold lineSectionPolyC at *
      rw [map_mul,eval_mul,hy,zero_mul]
    obtain ⟨δ,s⟩ := v.split_pair e hc hg ht (by omega) hy' (Ne.symm hyt)
    exact ⟨_,G.totalDegree - 1,δ,by omega,s.symm.residual,v.no_direction hc hg (by omega) ht hz⟩
  obtain ⟨δ,s⟩ := w.split e hc hf hy (by omega)
  obtain ⟨ε,r⟩ := v.split e hc hg ht (by omega)
  have hdj := s.disjoint_or_sqEq r
  rcases hdj with hj | heq
  · refine ⟨_,F.totalDegree,δ,by omega,s.base_change r.hEH (fun a ha hb => hj a ha (r.hHN hb)),?_⟩
    intro hx
    have hr := r.base_change (s.hEH.trans s.hHN) (fun a ha hb => hj a hb ha)
    rw [sup_comm] at hx
    have h2 : z^2 ∈ (sectionBase c).toSubfield := hz.symm ▸ line_direction_mem ℂ c
    have hN := (s.hEH.trans s.hHN) h2
    by_cases h3 : 3 ≤ G.totalDegree
    · exact hout ((hr.preservesSquares h3).2 z hx hN)
    have hne : z ≠ 0 := fun he' => hout (he'.symm ▸ Subfield.zero_mem _)
    rw [show G.totalDegree = 2 by omega] at hr
    obtain ⟨j,hj'⟩ := w.specializes hc
    obtain ⟨d,hd'⟩ := hj'.direction hc (by have := i.isLt; omega)
    have hs : TangentSlice.LocalSquare j (z^2) := by
      refine ⟨h2,d,hd'.trans (congrArg j (Subtype.ext ?_))⟩
      simp [sectionCoords,hz]
    have hlocal (a : M) (ha : TangentSlice.LocalSquare j a)
        (hclass : SqEq (sectionClosure e c (complexifyPoly (Axis n) F)).toSubfield (z^2) a) :
        SqEq (sectionBase c).toSubfield (z^2) a := by
      obtain ⟨b,hb,hb0,hb'⟩ := hclass
      have ha0 : a ≠ 0 := right_ne_zero_of_mul (hb'.symm.trans_ne (pow_ne_zero 2 hne))
      have hl := hs.div ha
      rw [hb',mul_div_cancel_right₀ _ ha0] at hl
      obtain ⟨hb2,_,hsq⟩ := hl
      exact ⟨b,hj'.descend e hc hf (by omega) hy hb hb2 hsq,hb0,hb'⟩
    rcases hr.quadratic_eq_and_sq_cases.2.2 _ hN (pow_ne_zero 2 hne) ⟨z,hx,rfl⟩ with h1|hε
    · obtain ⟨b,hb,_,hb'⟩ := hlocal _ .one h1
      rw [mul_one] at hb'
      exact line_nonsquare (by have := i.isLt; omega) hc hb (hb'.symm.trans hz)
    · have hε' := hlocal _ (hj'.other_sign e hc hf (by omega) hy hg he hdv r) hε
      obtain ⟨j',hj''⟩ := v.specializes hc
      obtain ⟨d',hd''⟩ := hj''.direction hc (by have := i.isLt; omega)
      have hs' : TangentSlice.LocalSquare j' (z^2) := by
        refine ⟨h2,d',hd''.trans (congrArg j' (Subtype.ext ?_))⟩
        simp [sectionCoords,hz]
      exact hj''.sign e hc hg he ht r (hs'.of_sqEq (sqEq_symm hε'))
  · obtain ⟨j,hj⟩ := w.specializes hc
    exact (hj.sign e hc hf (by omega) hy s
      ((hj.other_sign e hc hf (by omega) hy hg (by omega) hdv r).of_sqEq heq)).elim

theorem HighSheet.over (h : HighSheet e c H) (l : HighSheet e c L)
    (hc : AlgebraicIndependent ℂ c) {z : M} (hz : z^2 = 1 + ∑ k : Fin n, c (.inl k)^2) :
    SheetOver L (H ⊔ L) z := by
  obtain ⟨G,t,k,w,hg,he,ht,hl⟩ := l
  exact h.over_algebraic ⟨G,t,k,w,hg,by omega,ht,hl⟩ hc hz

end Ivrii.Formal
