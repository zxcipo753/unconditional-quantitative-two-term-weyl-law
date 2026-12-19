module
public import TwoTermWeylLawLean.R9Ivrii.RankedMark

/-! # Extending the end sheets over a common central interval -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
variable {M : Type} [Field M] [CharZero M] {A B C D N T K H E : Subfield M}
  {m r : ℕ} {δ ε z : M}

def Wing (B A : Subfield M) (z : M) (m : ℕ) : Prop :=
  ∃ N δ, SymSplit B (A ⊔ B) N m δ ∧ z ∉ N

def SafeNormal (K H : Subfield M) (z : M) : Prop :=
  ∃ N, FiniteNormal K N ∧ H ≤ N ∧ z ∉ N

omit [CharZero M] in
theorem StableSquares.avoid (ha : StableSquares K H) (hd : SafeNormal K E z)
    (hz : z^2 ∈ K) : z ∉ H ⊔ E := by
  obtain ⟨N,hN,hle,ho⟩ := hd
  exact fun hx => ho (ha.2 _ hN z hz (sup_le_sup_left hle H hx))

theorem Wing.across_quad (h : Wing B A z m) (hm : 3 ≤ m)
    (hc : B = B ⊔ C ∨ Wing B C z 2) : StableSquares (B ⊔ C) (A ⊔ (B ⊔ C)) := by
  obtain ⟨N,δ,s,_⟩ := h
  rcases hc with he|⟨T,ε,t,_⟩
  · rw [← he]
    exact .sheet s hm
  have ht : B ⊔ C = C ⊔ B := sup_comm _ _
  rw [ht]
  have he : (A ⊔ B) ⊔ (C ⊔ B) = A ⊔ (C ⊔ B) := by
    rw [sup_assoc,sup_comm C B,sup_left_idem]
  rw [← he]
  rcases t.simple.disjoint_or_le (s.hEH.trans s.hHN) with hd|hle
  · exact .sheet (s.base_change t.hEH hd) hm
  apply s.stable_restriction hm t.hEH hle
  intro S hs hr
  obtain ⟨u,hu,_,hu2,heq⟩ := t.quadratic_eq_and_sq_cases.2.1
  have hus := hr u (hle hu) (hu2.symm ▸ hs t.hΔE)
  exact inf_le_right.trans (heq.le.trans (insertRoot_le hs hus))

theorem Wing.envelope (h : Wing B A z m) (hc : Wing B C z r) (hr : 3 ≤ r)
    (hz : z^2 ∈ B) : SafeNormal (B ⊔ C) (A ⊔ (B ⊔ C)) z := by
  obtain ⟨N,δ,s,ho⟩ := h
  obtain ⟨T,ε,t,ht⟩ := hc
  have hg := SheetInside.auxiliary (S := N) (A := A ⊔ B)
    (.inr ⟨N,m,δ,s.hm,s,le_rfl⟩) s.simple.1.ne ho
    (show SheetOver B (C ⊔ B) z from .inr ⟨T,r,ε,hr,t,ht⟩) hz
  rw [sup_comm C B,sup_assoc,sup_left_idem] at hg
  exact hg

theorem Wing.dichotomy (h : Wing B A z m) (hc : B = B ⊔ C ∨ Wing B C z r) :
    (∃ N δ, SymSplit (B ⊔ C) (A ⊔ (B ⊔ C)) N m δ) ∨
    SafeNormal (B ⊔ C) (A ⊔ (B ⊔ C)) z := by
  obtain ⟨N,δ,s,ho⟩ := h
  rcases hc with he|⟨T,ε,t,_⟩
  · rw [← he]
    exact .inl ⟨_,_,s⟩
  rw [sup_comm C B] at t
  rcases t.simple.disjoint_or_le (s.hEH.trans s.hHN) with hd|hle
  · have hs := s.base_change t.hEH hd
    rw [sup_assoc,sup_left_idem] at hs
    exact .inl ⟨_,_,hs⟩
  exact .inr ⟨_,s.normal.raise t.hEH hle,sup_le (le_sup_left.trans s.hHN) hle,ho⟩

theorem Wing.no_mix {q : ℕ} (ha : Wing B A z m) (hm : 3 ≤ m)
    (hd : Wing C D z r) (hr : 3 ≤ r)
    (hb : Wing C B z q) (hq : 4 ≤ q)
    (hc : Wing B C z 3)
    (ht : ∃ T, FiniteNormal B T ∧ z ∉ T ∧ B ⊔ C ≤ T ∧ SheetInside 4 C (B ⊔ C) T)
    (hz : z^2 ∈ B) : z ∉ A ⊔ (B ⊔ (C ⊔ D)) := by
  obtain ⟨T,hn,ho,hle,hb'⟩ := ht
  obtain ⟨N,δ,s,_⟩ := hd
  obtain ⟨U,ε,t,_⟩ := hb
  intro hx
  rcases t.simple.disjoint_or_le (s.hEH.trans s.hHN) with hj|hj
  · have hw := StableSquares.sheet (s.base_change t.hEH hj) hr
    apply hw.avoid (ha.envelope hc le_rfl hz) ((le_sup_left : B ≤ B ⊔ C) hz)
    have he : (D ⊔ C) ⊔ (B ⊔ C) ⊔ (A ⊔ (B ⊔ C)) = A ⊔ (B ⊔ (C ⊔ D)) := by
      rw [sup_comm B C,sup_assoc D C,sup_left_idem,sup_comm (D ⊔ _),sup_assoc A,
        sup_left_comm _ D,sup_idem,sup_comm D,sup_comm C B,sup_assoc B]
    rwa [he]
  have hu : U ≤ T := by
    rcases hb' with he|⟨V,i,η,_,v,hv⟩
    · exact (t.simple.1.ne he).elim
    exact (t.minimal_normal v.normal v.hHN).trans hv
  have he : q = r := (s.degree_of_le t hr (by omega) hj).resolve_right (by omega)
  subst q
  have hd' := le_sup_left.trans (s.hHN.trans ((s.equal_closure t hj).ge.trans hu))
  obtain ⟨_,_,a,_⟩ := ha
  exact ho (a.over_normal hm hn hz
    (sup_le (le_sup_left.trans le_sup_left) ((sup_le (sup_le_iff.mp hle).1
      (sup_le (sup_le_iff.mp hle).2 hd')).trans le_sup_right) hx))

end Ivrii.Formal
