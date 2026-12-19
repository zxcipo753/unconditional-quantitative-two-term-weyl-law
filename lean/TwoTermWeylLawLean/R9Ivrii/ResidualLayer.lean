module
public import TwoTermWeylLawLean.R9Ivrii.CommonSheet
public import TwoTermWeylLawLean.R9Ivrii.DegreeLayer

/-! # Loss of at most one residual root per additional contact -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open RegularWord
variable {M : Type} [Field M] [CharZero M] {K H E N T : Subfield M} {m r : ℕ} {δ ε : M}

def ResidualLayer (K H : Subfield M) (d k : ℕ) : Prop :=
  (d = 0 ∧ RegularOver K H) ∨ K = H ∨
    ∃ m N δ, k ≤ m ∧ m ≤ d ∧ SymSplit K H N m δ

variable {k d e : ℕ}

omit [CharZero M] in
theorem ResidualLayer.base (h : ExactLayer K H d) (hd : d = 0 ∨ k ≤ d) :
    ResidualLayer K H d k := by
  rcases h with ht|⟨hm,N,δ,s⟩
  · exact .inl ht
  exact .inr (.inr ⟨_,_,_,by omega,le_rfl,s⟩)

omit [CharZero M] in
theorem ResidualLayer.mono (h : ResidualLayer K H d (k+1)) : ResidualLayer K H d k := by
  rcases h with ht|he|⟨m,N,δ,hm,hd,s⟩
  · exact .inl ht
  · exact .inr (.inl he)
  exact .inr (.inr ⟨_,_,_,by omega,hd,s⟩)

theorem ResidualLayer.extend (h : ResidualLayer K H d (k+1)) (l : ResidualLayer K E e (k+1))
    (hk : 6 ≤ k) (hd : d ≠ 0) : ResidualLayer E (H ⊔ E) d k := by
  rcases h with ⟨he,_⟩|rfl|⟨m,N,δ,hm,hmd,s⟩
  · contradiction
  · have hle : K ≤ E := by
      rcases l with ⟨_,hr⟩|he|⟨_,_,_,_,_,t⟩
      · exact hr.1
      · exact he.le
      · exact t.hEH
    exact .inr (.inl (sup_eq_right.mpr hle).symm)
  rcases l with ⟨_,hr⟩|rfl|⟨r,T,ε,hr,_,t⟩
  · exact .inr (.inr ⟨m,_,δ,by omega,hmd,s.base_change hr.1
      (fun z hz he => hr.2 z he (isAlgebraic_of_symSplit s z hz))⟩)
  · rw [sup_eq_left.mpr s.hEH]
    exact .inr (.inr ⟨m,N,δ,by omega,hmd,s⟩)
  rcases t.simple.disjoint_or_le (s.hEH.trans s.hHN) with hj|hle
  · exact .inr (.inr ⟨m,_,δ,by omega,hmd,s.base_change t.hEH hj⟩)
  have he := s.degree_of_le t (by omega) (by omega) hle
  have her : r = m := by omega
  subst r
  obtain rfl := s.equal_closure t hle
  rcases s.common_pair t (by omega) with rfl|hp
  · exact .inr (.inl (by rw [sup_idem]))
  exact .inr (.inr ⟨m-1,_,δ,by omega,by omega,hp.residual⟩)

end Ivrii.Formal
