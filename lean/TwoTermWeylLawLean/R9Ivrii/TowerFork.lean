module
public import TwoTermWeylLawLean.R9Ivrii.NormalEnvelope
public import TwoTermWeylLawLean.R9Ivrii.TowerCut

/-! # Square classes or a strict chain of intersections -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
variable {M : Type} [Field M] [CharZero M] {K H N E : Subfield M} {m : ℕ} {δ z : M}

def TowerFork (K E N : Subfield M) (m : ℕ) (δ z : M) : Prop :=
  (m = 2 ∧ N ⊓ E = K ∧ SqEq E (z^2) δ ∧ ¬ SqEq K (z^2) δ) ∨
  (3 ≤ m ∧ K < N ⊓ E ∧ ∃ T, FiniteNormal K T ∧ N ≤ T ∧ z ∈ T ∧
    N ⊓ E < T ⊓ E ∧ ¬ FiniteNormal K (T ⊓ E) ∧
    ∀ L, FiniteNormal K L → T ⊓ E ≤ L → z ∈ L)

theorem SymSplit.recovery_fork [IsAlgClosed M] (s : SymSplit K H N m δ)
    (hk : K ≤ E) (hz : z^2 ∈ K) (ho : z ∉ N) (he : z ∉ E) (hx : z ∈ H ⊔ E) :
    TowerFork K E N m δ z := by
  have hk' : K ≤ N ⊓ E := le_inf (s.hEH.trans s.hHN) hk
  have h0 : z ≠ 0 := fun h => he (h.symm ▸ E.zero_mem)
  rcases Nat.eq_or_lt_of_le s.hm with h|hm
  · subst m
    have hs := s.quadratic_eq_and_sq_cases
    have hd (y : M) (hy : y ∈ N) (hy' : y ∈ E) : y ∈ K := by
      by_contra hn
      have hle := (s.simple.2 y (hs.1.symm ▸ hy) hn).trans (insertRoot_le hk hy')
      exact he (sup_le hle le_rfl hx)
    have hg := (s.base_change hk hd).quadratic_eq_and_sq_cases
    refine Or.inl ⟨rfl,le_antisymm (fun y hy => hd y hy.1 hy.2) hk',?_,?_⟩
    · rcases hg.2.2 _ (hk hz) (pow_ne_zero 2 h0) ⟨z,hx,rfl⟩ with ha|ha
      · obtain ⟨v,hv,hv'⟩ := (sqEq_one_iff (pow_ne_zero 2 h0)).mp ha
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv'.symm with h|h
        · exact (he (h.symm ▸ hv)).elim
        · exact (he (h.symm ▸ E.neg_mem hv)).elim
      · exact ha
    · rintro ⟨v,hv,_,hv'⟩
      obtain ⟨d,hd',_,hd2,_⟩ := hs.2.1
      have hh := N.mul_mem (s.hEH.trans s.hHN hv) (s.hHN hd')
      have hv2 : z^2 = (v*d)^2 := by rw [mul_pow,hd2]; exact hv'
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv2 with h|h
      · exact ho (h.symm ▸ hh)
      · exact ho (h.symm ▸ N.neg_mem hh)
  right
  refine ⟨hm,lt_of_le_not_ge hk' ?_,?_⟩
  · intro hle
    exact he (((s.base_change hk (fun y hy hy' => hle ⟨hy,hy'⟩)).preservesSquares hm).2
      z hx (hk hz))
  obtain ⟨T,ht,hn,hzt⟩ := s.normal.enlarge hz
  have hp := ht.cut hk (s.hHN.trans hn) hzt hx
  have hforce := fun (L : Subfield M) (hl : FiniteNormal K L) (hle : T ⊓ E ≤ L) =>
    s.cut hm hk hz hx ht hn hzt hl hle
  refine ⟨T,ht,hn,hzt,lt_of_le_not_ge (inf_le_inf hn le_rfl) ?_,?_,hforce⟩
  · exact fun hle => ho (sup_le s.hHN (hle.trans inf_le_left) hp)
  · exact fun hnormal => he (hforce _ hnormal le_rfl).2

end Ivrii.Formal
