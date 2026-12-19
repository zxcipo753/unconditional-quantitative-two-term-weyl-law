module
public import TwoTermWeylLawLean.R9Ivrii.Dynamical.BoundedReduction

/-! # A common normal extension over both of the two marked fields -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open Equiv Polynomial NullArc IntermediateField
variable {M : Type} [Field M] [CharZero M] {E H N L : Subfield M} {m : ℕ} {Δ : M}

omit [CharZero M] in
theorem FiniteNormal.join (h : FiniteNormal E H) (l : FiniteNormal E L) :
    FiniteNormal E (H ⊔ L) := by
  let _ : Algebra E M := RingHom.toAlgebra E.subtype
  obtain ⟨hh,hf,hn⟩ := h
  obtain ⟨hl,lf,ln⟩ := l
  let A : IntermediateField E M := subfieldToIF hh
  let B : IntermediateField E M := subfieldToIF hl
  have _ : FiniteDimensional E A := hf
  have _ : FiniteDimensional E B := lf
  have _ : Normal E A := hn
  have _ : Normal E B := ln
  have he : H ⊔ L = (A ⊔ B).toSubfield := by
    apply le_antisymm
    · exact sup_le (show A ≤ A ⊔ B from le_sup_left) (show B ≤ A ⊔ B from le_sup_right)
    let S : IntermediateField E M := subfieldToIF (hh.trans (le_sup_left : H ≤ H ⊔ L))
    exact (show A ⊔ B ≤ S from sup_le (show H ≤ H ⊔ L from le_sup_left)
      (show L ≤ H ⊔ L from le_sup_right))
  rw [he]
  exact ⟨fun _ hx => (A ⊔ B).algebraMap_mem ⟨_,hx⟩,finiteDimensional_sup A B,
    (inferInstance : Normal E ↥(A ⊔ B))⟩

variable [Algebra ℂ M] [Algebra ℝ M] [IsScalarTower ℝ ℂ M] [IsAlgClosed M]
  {n : ℕ} {e : Axes n} {c : Vars n → M}

theorem SizedSheet.joint {k : ℕ} (h : SizedSheet k e c H) (l : HighSheet e c L)
    (hk : 2 ≤ k) (hc : AlgebraicIndependent ℂ c) {z : M} (hz : z^2 = 1 + ∑ j : Fin n, c (.inl j)^2) :
    ∃ T : Subfield M, z ∉ T ∧ H ⊔ L ≤ T ∧ FiniteNormal H T ∧ FiniteNormal L T ∧
      SheetInside (min k 3) L (H ⊔ L) T ∧ SheetInside 3 H (H ⊔ L) T := by
  obtain ⟨F,y,i,⟨w⟩,hf,hd,hy,hH⟩ := h
  have hd' := hd
  replace hd := hk.trans hd
  subst H
  obtain ⟨G,t,j,⟨v⟩,hg,he,ht,rfl⟩ := l
  have hout := w.no_direction hc hf hd hy hz
  obtain ⟨δ,s⟩ := w.split e hc hf hy hd
  by_cases hyt : y = t
  · subst t
    rw [sup_idem]
    exact ⟨_,hout,s.hHN,s.normal.raise s.hEH s.hHN,s.normal.raise s.hEH s.hHN,.inl rfl,.inl rfl⟩
  by_cases hdv : complexifyPoly (Axis n) F ∣ complexifyPoly (Axis n) G
  · have hy' : (lineSectionPolyC e c (complexifyPoly (Axis n) G)).eval y = 0 := by
      obtain ⟨R,hr⟩ := hdv
      rw [hr]
      unfold lineSectionPolyC at *
      rw [map_mul,eval_mul,hy,zero_mul]
    obtain ⟨ε,p⟩ := v.split_pair e hc hg ht (by omega) hy' (Ne.symm hyt)
    refine ⟨_,v.no_direction hc hg (by omega) ht hz,p.symm.residual.hHN,
      p.residual.normal,p.symm.residual.normal,
      .inr ⟨_,_,_,by exact le_trans (min_le_right _ 3) (show 3 ≤ G.totalDegree - 1 by omega),p.symm.residual,le_rfl⟩,?_⟩
    rw [sup_comm]
    exact .inr ⟨_,G.totalDegree - 1,ε,by omega,p.residual,le_rfl⟩
  obtain ⟨ε,r⟩ := v.split e hc hg ht (by omega)
  obtain ⟨a,ha⟩ := w.specializes hc
  have hε := ha.other_sign e hc hf hd hy hg (by omega) hdv r
  rcases s.disjoint_or_sqEq r with hj|heq
  · have hr := s.base_change (r.hEH.trans r.hHN) hj
    refine ⟨_,?_,sup_le_sup s.hHN r.hHN,
      (s.normal.join r.normal).raise s.hEH (s.hHN.trans le_sup_left),
      (s.normal.join r.normal).raise r.hEH (r.hHN.trans le_sup_right),
      .inr ⟨_,_,_,(min_le_left k 3).trans hd',s.base_change r.hEH (fun a ha hb => hj a ha (r.hHN hb)),
        sup_le_sup_left r.hHN _⟩,?_⟩
    · intro hx
      have hne : z ≠ 0 := fun he' => hout (he'.symm ▸ Subfield.zero_mem _)
      have h2 : z^2 ∈ (sectionBase c).toSubfield := hz.symm ▸ line_direction_mem ℂ c
      obtain ⟨b,hb⟩ := ha.direction hc (by have := i.isLt; omega)
      have hs : TangentSlice.LocalSquare a (z^2) := by
        refine ⟨h2,b,hb.trans (congrArg a (Subtype.ext ?_))⟩
        simp [sectionCoords,hz]
      have ht' := v.no_direction hc hg (by omega) ht hz
      rcases hr.closure_cases ((r.hEH.trans r.hHN) h2) (pow_ne_zero 2 hne) hx rfl with h1|hδ
      · obtain ⟨u,hu,_,hu'⟩ := h1
        rw [mul_one] at hu'
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu' with hu'|hu'
        · exact ht' (hu'.symm ▸ hu)
        · exact ht' (hu'.symm ▸ Subfield.neg_mem _ hu)
      obtain ⟨u,hu,hu0,hu'⟩ := hδ
      have hu2 : u^2 = z^2 / δ := by rw [hu',mul_div_cancel_right₀ _ s.hΔ0]
      have hdiv := (sectionBase c).div_mem h2 s.hΔE
      have hlocal : TangentSlice.LocalSquare a (u^2) := by
        rcases r.closure_cases hdiv (hu2 ▸ pow_ne_zero 2 hu0) hu hu2 with h1|hε'
        · rw [hu2]; exact TangentSlice.LocalSquare.one.of_sqEq h1
        · rw [hu2]; exact hε.of_sqEq hε'
      apply ha.sign e hc hf hd hy s
      have ht'' := hs.div hlocal
      rw [hu',mul_comm,mul_div_cancel_right₀ _ (pow_ne_zero 2 hu0)] at ht''
      exact ht''
    · rw [sup_comm]
      exact .inr ⟨_,G.totalDegree,ε,by omega,
        r.base_change s.hEH (fun a ha hb => hj a (s.hHN hb) ha),
        sup_le (le_sup_right) (s.hHN.trans le_sup_left)⟩
  · exact (ha.sign e hc hf hd hy s (hε.of_sqEq heq)).elim

end Ivrii.Formal
