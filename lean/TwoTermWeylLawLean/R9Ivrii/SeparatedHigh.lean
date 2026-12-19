module
public import TwoTermWeylLawLean.R9Ivrii.CommonStable

/-! # Three high sheets separated by two regular extensions -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open RegularWord
variable {M : Type} [Field M] [CharZero M] {A B C D E K : Subfield M} {w z : M}

theorem separated_high
    (ha : ∃ m, 4 ≤ m ∧ Wing B A w m) (hc : ∃ m, 4 ≤ m ∧ Wing B C w m)
    (hc' : ∃ m, 4 ≤ m ∧ Wing D C z m) (he : ∃ m, 4 ≤ m ∧ Wing D E z m)
    (hz : z^2 ∈ D) (hl : RegularOver (B ⊔ C) K) (hr : RegularOver (C ⊔ D) K) :
    z ∉ A ⊔ (K ⊔ E) := by
  obtain ⟨m,hm,N,δ,s,_⟩ := ha
  obtain ⟨r,hr',T,ε,t,_⟩ := hc
  obtain ⟨k,hk,hc'⟩ := hc'
  obtain ⟨l,_,he⟩ := he
  have hb : B ≤ K := le_sup_left.trans hl.1
  rw [sup_comm B C] at hl
  have hs := s.high_stable t hm hr' hl
  rw [sup_assoc,sup_eq_right.mpr hb] at hs
  have hd : z^2 ∈ C ⊔ D := (le_sup_right : D ≤ C ⊔ D) hz
  have hn := he.envelope hc' (by omega) hz
  rw [sup_comm D C] at hn
  have hn' := hn.regular hr hd
  rw [sup_assoc,sup_eq_right.mpr hr.1] at hn'
  have hx := hs.avoid hn' (hr.1 hd)
  rwa [sup_assoc A K,sup_comm E K,sup_left_idem] at hx

end Ivrii.Formal
