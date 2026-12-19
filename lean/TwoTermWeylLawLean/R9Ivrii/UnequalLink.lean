module
public import TwoTermWeylLawLean.R9Ivrii.TriangleStable

/-! # Exact relative sheets at different degrees -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc Polynomial
variable {M : Type} [Field M] [CharZero M] {E H N L : Subfield M} {m : ℕ} {Δ : M}

variable [Algebra ℂ M] [Algebra ℝ M] [IsScalarTower ℝ ℂ M] [IsAlgClosed M]
  {n : ℕ} {e : Axes n} {c : Vars n → M}


def ExactSheet (k : ℕ) (e : Axes n) (c : Vars n → M) (H : Subfield M) : Prop :=
  ∃ (F : MvPolynomial (Axis n) ℝ) (y : M) (i : Fin n),
    Nonempty (TangentSlice c y i) ∧ Irreducible (complexifyPoly (Axis n) F) ∧
    F.totalDegree = k ∧ (lineSectionPolyC e c (complexifyPoly (Axis n) F)).eval y = 0 ∧
    H = insertRoot (sectionBase c).toSubfield y

theorem ExactSheet.unequal {k l : ℕ} (h : ExactSheet k e c H) (r : ExactSheet l e c L)
    (hk : 2 ≤ k) (hl : k < l) (hc : AlgebraicIndependent ℂ c) {z : M}
    (hz : z^2 = 1 + ∑ j : Fin n, c (.inl j)^2) :
    ∃ T : Subfield M, z ∉ T ∧ H ⊔ L ≤ T ∧ FiniteNormal H T ∧ FiniteNormal L T ∧
      (∃ N δ, SymSplit L (H ⊔ L) N k δ ∧ N ≤ T) ∧
      (∃ N δ, SymSplit H (H ⊔ L) N l δ ∧ N ≤ T) := by
  obtain ⟨F,y,i,⟨w⟩,hf,rfl,hy,rfl⟩ := h
  obtain ⟨G,t,j,⟨v⟩,hg,rfl,ht,rfl⟩ := r
  have hd := hk
  have hdv : ¬ complexifyPoly (Axis n) F ∣ complexifyPoly (Axis n) G := by
    intro hh
    have hle := MvPolynomial.totalDegree_le_of_dvd_of_isDomain
      (hf.dvd_symm hg hh) hf.ne_zero
    rw [TangentSlice.complex_degree,TangentSlice.complex_degree] at hle
    omega
  have hout := w.no_direction hc hf hd hy hz
  obtain ⟨δ,s⟩ := w.split e hc hf hy hd
  obtain ⟨ε,r⟩ := v.split e hc hg ht (by omega)
  obtain ⟨a,ha⟩ := w.specializes hc
  have hε := ha.other_sign e hc hf hd hy hg (by omega) hdv r
  rcases s.disjoint_or_sqEq r with hj|heq
  · have hr := s.base_change (r.hEH.trans r.hHN) hj
    refine ⟨_,?_,sup_le_sup s.hHN r.hHN,
      (s.normal.join r.normal).raise s.hEH (s.hHN.trans le_sup_left),
      (s.normal.join r.normal).raise r.hEH (r.hHN.trans le_sup_right),
      ⟨_,_,s.base_change r.hEH (fun a ha hb => hj a ha (r.hHN hb)),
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
      exact ⟨_,ε,
        r.base_change s.hEH (fun a ha hb => hj a (s.hHN hb) ha),
        sup_le (le_sup_right) (s.hHN.trans le_sup_left)⟩
  · exact (ha.sign e hc hf hd hy s (hε.of_sqEq heq)).elim

end Ivrii.Formal
