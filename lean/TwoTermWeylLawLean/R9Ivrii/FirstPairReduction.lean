module
public import TwoTermWeylLawLean.R9Ivrii.ReverseIdentity

/-! ## Localization of a possible nonzero action in a formal identity -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n q : ℕ} {P : Path n} {g : Motion n} {e : Axes n} {c : Vars n → R n}

theorem late_even_or_pair (hn : 1 ≤ n) (hq : 0 < q)
    (h : Valid (q+1) P) (hi : IdentityOnLines (q+1) P g) (hne : action (q+1) P g ≠ 0)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    (hc : (Matrix.of fun i j => constantCoeff (pderiv j (c i))).det ≠ 0) :
    let ι := algebraMap (R n) (FractionRing (R n))
    (P.travel 1 ≠ 0 ∧ ¬AlgebraicIndependent ℝ (P.p 1) ∧ ¬AlgebraicIndependent ℝ (P.p 2)) ∨
      ∃ i, 1 < i ∧ i < q ∧ ∀ k, P.u i k ≠ 0 →
        let F := (pathField ℝ ι c i P).toSubfield
        let y := ι (P.p (i+1) k)
        IsAlgebraic F y ∧ Even (minpoly F y).natDegree := by
  intro ι
  let L := FractionRing (R n)
  let _ : CharZero L := charZero_of_injective_algebraMap (algebraMap ℝ L).injective
  obtain ⟨i,h0,hl,hx,hm,hs⟩ := interior_root L hn hq h hi hne he ha
  rcases Nat.eq_or_lt_of_le h0 with hi'|hi'
  · subst i
    exact Or.inl (pair_root L hn (h.prefix (by omega)) he ha hc hm)
  refine Or.inr ⟨i,hi',hl,fun k hk => ?_⟩
  intro F y
  have hp := h.prefix (Nat.succ_le_succ hl.le)
  have hy : IsAlgebraic F y := by
    by_contra ht
    apply hx
    apply transcendental_step L hp he ha hc ht _ hm
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    exact isAlgebraic_algebraMap (A := L) (⟨_,hs⟩ : F)
  refine ⟨hy,?_⟩
  by_contra hno
  have ho := odd_preserves hy (Nat.not_even_iff_odd.mp hno)
  have heq := (algebraic_step L hp he ha hc hk hy).1
  exact hx (ho.2 _ (heq ▸ (show scale ι (P.u 0) e ∈
    (pathField ℝ ι c (i+1) P).toSubfield from hm)) hs)

theorem triple_first_pair (hn : 1 ≤ n) (h : Valid 3 P)
    (hi : IdentityOnLines 3 P g) (hne : action 3 P g ≠ 0) :
    P.travel 1 ≠ 0 ∧ ¬AlgebraicIndependent ℝ (P.p 1) ∧ ¬AlgebraicIndependent ℝ (P.p 2) := by
  obtain ⟨e,c,he,ha,hc⟩ := h.full
  rcases late_even_or_pair (q := 2) hn (by decide) h hi hne he ha hc with hp|⟨i,h1,h2,_⟩
  · exact hp
  · omega

theorem triple_algebraic (hn : 1 ≤ n) (h : Valid 3 P)
    (hi : IdentityOnLines 3 P g) (hne : action 3 P g ≠ 0) :
    P.travel 1 ≠ 0 ∧ P.travel 2 ≠ 0 ∧ ∀ j < 3, ¬AlgebraicIndependent ℝ (P.p (j+1)) := by
  obtain ⟨h1,hp,hq⟩ := triple_first_pair hn h hi hne
  have hne' : action 3 (P.back 3) g.inverse ≠ 0 := by
    rw [reverse_action hi]; exact neg_ne_zero.mpr hne
  obtain ⟨ht,hr,_⟩ := triple_first_pair hn h.back (reverse_identity (q := 2) h hi) hne'
  have h2 : P.travel 2 ≠ 0 := by simpa [Path.back] using ht
  refine ⟨h1,h2,fun j hj => ?_⟩
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
  · exact hp
  · exact hq
  · exact hr

theorem formal_three_free (hn : 1 ≤ n) (h : Valid 3 P) (hi : IdentityOnLines 3 P g)
    (hp : ∃ i < 3, AlgebraicIndependent ℝ (P.p (i+1))) : action 3 P g = 0 := by
  by_contra hne
  obtain ⟨i,hi',hp⟩ := hp
  exact (triple_algebraic hn h hi hne).2.2 i hi' hp

end Ivrii.Formal
