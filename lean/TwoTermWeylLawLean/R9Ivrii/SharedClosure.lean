module
public import TwoTermWeylLawLean.R9Ivrii.NormalSheet

/-! # Both marked sheets inside a common direction-free field -/

@[expose] public section
noncomputable section
namespace Ivrii.Formal
open Equiv Polynomial NullArc

variable {M : Type} [Field M] [CharZero M] {E H N L : Subfield M} {m : ℕ} {Δ : M}

theorem SymSplit.closure_cases (s : SymSplit E H N m Δ) {y w : M}
    (hyE : y ∈ E) (hy0 : y ≠ 0) (hwH : w ∈ N) (hw2 : w^2 = y) :
    SqEq E y 1 ∨ SqEq E y Δ := by
  let _ : Algebra E M := RingHom.toAlgebra E.subtype
  let NE : IntermediateField (↥E) M := subfieldToIF (s.hEH.trans s.hHN)
  let _ : CharZero NE := ⟨fun _ _ he => by exact_mod_cast congrArg Subtype.val he⟩
  obtain ⟨hfin, hgal, eqG, _, d, _, _, hd0, hd2, hd_act, _⟩ := s.exists_galois
  let E_N : Subfield NE :=
    { carrier := {z : NE | (z : M) ∈ E}
      mul_mem' := fun ha hb => E.mul_mem ha hb
      one_mem' := E.one_mem
      add_mem' := fun ha hb => E.add_mem ha hb
      zero_mem' := E.zero_mem
      neg_mem' := fun ha => E.neg_mem ha
      inv_mem' := fun {a} ha => E.inv_mem ha }
  let ρ : Perm (Fin m) →* (NE ≃+* NE) :=
    { toFun := fun π => (eqG.symm π).toRingEquiv
      map_one' := RingEquiv.ext fun _ => by simp
      map_mul' := fun π₁ π₂ => RingEquiv.ext fun _ => by simp }
  have huniq := sym_quadratic_unique s.hm (E := E_N) ρ
    (fun z hz => by
      have hbot : z ∈ (⊥ : IntermediateField (↥E) NE) := by
        rw [← IsGalois.fixedField_top (F := ↥E) (E := NE), IntermediateField.mem_fixedField_iff]
        intro σ _; simpa [ρ] using hz (eqG σ)
      obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp hbot
      change (z : M) ∈ E
      rw [← congrArg Subtype.val hr]
      exact r.2)
    (fun z hz π => by
      change (eqG.symm π) z = z
      have hz_eq : z = algebraMap (↥E) NE ⟨(z : M), hz⟩ := rfl
      rw [hz_eq, (eqG.symm π).commutes])
    hd0
    (fun π => by
      change (eqG.symm π) d = (Perm.sign π : NE) * d
      rw [hd_act (eqG.symm π), eqG.apply_symm_apply])
    (y := ⟨w, hwH⟩) (by change w ^ 2 ∈ E; rwa [hw2])
  rcases huniq with hwE | ⟨c, hcE, hcd⟩
  · left
    exact (sqEq_one_iff hy0).mpr ⟨w, hwE, hw2⟩
  · right
    have hw_eq : w = (c : M) * (d : M) := congrArg Subtype.val hcd
    have hc0 : (c : M) ≠ 0 := fun h0 => hy0 (by rw [← hw2, hw_eq, h0]; ring)
    exact ⟨(c : M), hcE, hc0, by rw [← hw2, hw_eq, mul_pow, hd2]⟩

def SheetInside (k : ℕ) (K H T : Subfield M) : Prop :=
  K = H ∨ ∃ (N : Subfield M) (m : ℕ) (δ : M), k ≤ m ∧ SymSplit K H N m δ ∧ N ≤ T

variable [Algebra ℂ M] [Algebra ℝ M] [IsScalarTower ℝ ℂ M] [IsAlgClosed M]
  {n : ℕ} {e : Axes n} {c : Vars n → M}

def SizedSheet (k : ℕ) (e : Axes n) (c : Vars n → M) (H : Subfield M) : Prop :=
  ∃ (F : MvPolynomial (Axis n) ℝ) (y : M) (i : Fin n),
    Nonempty (TangentSlice c y i) ∧ Irreducible (complexifyPoly (Axis n) F) ∧
    k ≤ F.totalDegree ∧ (lineSectionPolyC e c (complexifyPoly (Axis n) F)).eval y = 0 ∧
    H = insertRoot (sectionBase c).toSubfield y

theorem SizedSheet.shared {k : ℕ} (h : SizedSheet k e c H) (l : HighSheet e c L)
    (hk : 2 ≤ k) (hc : AlgebraicIndependent ℂ c) {z : M} (hz : z^2 = 1 + ∑ j : Fin n, c (.inl j)^2) :
    ∃ T : Subfield M, z ∉ T ∧ H ⊔ L ≤ T ∧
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
    exact ⟨_,hout,s.hHN,.inl rfl,.inl rfl⟩
  by_cases hdv : complexifyPoly (Axis n) F ∣ complexifyPoly (Axis n) G
  · have hy' : (lineSectionPolyC e c (complexifyPoly (Axis n) G)).eval y = 0 := by
      obtain ⟨R,hr⟩ := hdv
      rw [hr]
      unfold lineSectionPolyC at *
      rw [map_mul,eval_mul,hy,zero_mul]
    obtain ⟨ε,p⟩ := v.split_pair e hc hg ht (by omega) hy' (Ne.symm hyt)
    refine ⟨_,v.no_direction hc hg (by omega) ht hz,p.symm.residual.hHN,
      .inr ⟨_,_,_,by exact le_trans (min_le_right _ 3) (show 3 ≤ G.totalDegree - 1 by omega),p.symm.residual,le_rfl⟩,?_⟩
    rw [sup_comm]
    exact .inr ⟨_,G.totalDegree - 1,ε,by omega,p.residual,le_rfl⟩
  obtain ⟨ε,r⟩ := v.split e hc hg ht (by omega)
  obtain ⟨a,ha⟩ := w.specializes hc
  have hε := ha.other_sign e hc hf hd hy hg (by omega) hdv r
  rcases s.disjoint_or_sqEq r with hj|heq
  · have hr := s.base_change (r.hEH.trans r.hHN) hj
    refine ⟨_,?_,sup_le_sup s.hHN r.hHN,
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
