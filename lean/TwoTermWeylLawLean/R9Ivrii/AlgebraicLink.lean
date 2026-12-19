module
public import TwoTermWeylLawLean.R9Ivrii.CoincidentPair

/-! # Adjacent algebraic contacts of unrestricted degrees -/
public section
noncomputable section
namespace Ivrii.Formal
open NullArc Polynomial
variable {M : Type} [Field M] [CharZero M] [Algebra ℂ M] [Algebra ℝ M]
  [IsScalarTower ℝ ℂ M] [IsAlgClosed M] {n : ℕ} {a : Axes n} {c : Vars n → M}
  {H L : Subfield M}

theorem AlgebraicSheet.relative (h : AlgebraicSheet a c H) (l : AlgebraicSheet a c L)
    (hc : AlgebraicIndependent ℂ c) :
    L = H ⊔ L ∨ ∃ N m δ, SymSplit L (H ⊔ L) N m δ := by
  obtain ⟨F,y,i,⟨w⟩,hf,hd,hy,rfl⟩ := h
  obtain ⟨G,t,j,⟨v⟩,hg,he,ht,rfl⟩ := l
  obtain ⟨δ,s⟩ := w.split a hc hf hy hd
  obtain ⟨ε,r⟩ := v.split a hc hg ht he
  by_cases hyt : y = t
  · subst t
    exact .inl (by rw [sup_idem])
  by_cases hdv : complexifyPoly (Axis n) F ∣ complexifyPoly (Axis n) G
  · have hy' : (lineSectionPolyC a c (complexifyPoly (Axis n) G)).eval y = 0 := by
      obtain ⟨R,hr⟩ := hdv
      rw [hr]
      unfold lineSectionPolyC at *
      rw [map_mul,eval_mul,hy,zero_mul]
    by_cases h3 : 3 ≤ G.totalDegree
    · obtain ⟨η,p⟩ := v.split_pair a hc hg ht h3 hy' (Ne.symm hyt)
      exact .inr ⟨_,_,_,p.symm.residual⟩
    have hdeg := section_degree_pair a hc hg (by rw [TangentSlice.complex_degree]; exact he)
      hg (by rw [TangentSlice.complex_degree]; exact he) ht hy' (Ne.symm hyt)
    dsimp only at hdeg
    rw [ite_eq_left (dvd_refl _),TangentSlice.complex_degree,show G.totalDegree = 2 by omega] at hdeg
    let K := insertRoot (sectionBase c).toSubfield t
    have hi : IsIntegral K y := by
      by_contra hi
      rw [minpoly.eq_zero hi,natDegree_zero] at hdeg
      contradiction
    have hm : y ∈ K := by
      by_contra hyK
      have htwo := (minpoly.two_le_natDegree_iff hi).mpr (by
        rintro ⟨z,hz⟩
        exact hyK (hz ▸ z.2))
      change (minpoly K y).natDegree = 1 at hdeg
      omega
    exact .inl (sup_eq_right.mpr (insertRoot_le r.hEH hm)).symm
  rcases s.disjoint_or_sqEq r with hj|heq
  · exact .inr ⟨_,_,_,s.base_change r.hEH (fun z hz hz' => hj z hz (r.hHN hz'))⟩
  obtain ⟨u,hu⟩ := w.specializes hc
  exact (hu.sign a hc hf hd hy s ((hu.other_sign a hc hf hd hy hg he hdv r).of_sqEq heq)).elim

variable {P : Path n} {e : Axes n} {b d : Vars n → R n}

theorem Valid.adjacent_simple (h : Valid 2 P) (hs : Start P e b)
    (ht : Start (P.suffix 1) a d)
    (ha : ∀ i < 2, ¬ PlaneOrNonalgebraic (P.graph i) (P.p (i+1))) :
    let A := singleField P b
    let B := singleField (P.suffix 1) d
    B = A ⊔ B ∨ SimpleExtension B (A ⊔ B) := by
  have h₀ := h.prefix (by decide : 1 ≤ 2)
  have h₁ := h.suffix (by decide : 1+1 ≤ 2)
  obtain ⟨F,hz,hf,hd,_⟩ := h₀.contact_equation (ha 0 (by decide))
  obtain ⟨G,hy,hg,he,_⟩ := h₁.contact_equation (ha 1 (by decide))
  have hc : AlgebraicIndependent ℂ (phaseEmb n ∘ d) :=
    ((independent_of_jacobian ht.jac).map' (phaseEmb_injective n)).extendScalars ℂ
  rcases (h₀.algebraic_outgoing hs ht ⟨F,hz,hf,hd⟩).relative
    (h₁.algebraic_sheet ht ⟨G,hy,hg,he⟩) hc with hh|⟨_,_,_,s⟩
  · exact .inl hh
  · exact .inr s.simple

end Ivrii.Formal
