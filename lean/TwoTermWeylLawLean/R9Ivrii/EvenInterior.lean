module
public import TwoTermWeylLawLean.R9Ivrii.TranscendentalStep

/-! ## A nonzero action forces an even algebraic interior step -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n q : ℕ} {P : Path n} {g : Motion n} {e : Axes n} {c : Vars n → R n}
    (L : Type) [Field L] [CharZero L] [Algebra (R n) L] [IsFractionRing (R n) L]
    [Algebra ℝ L] [IsScalarTower ℝ (R n) L]

theorem even_interior (hn : 1 ≤ n) (hq : 0 < q) (h : Valid (q+1) P)
    (hi : IdentityOnLines (q+1) P g) (hne : action (q+1) P g ≠ 0)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    (hc : (Matrix.of fun i j => constantCoeff (pderiv j (c i))).det ≠ 0) :
    let ι := algebraMap (R n) L
    ∃ i, 0 < i ∧ i < q ∧ ∀ k, P.u i k ≠ 0 →
      let F := (pathField ℝ ι c i P).toSubfield
      let y := ι (P.p (i+1) k)
      IsAlgebraic F y ∧ Even (minpoly F y).natDegree := by
  intro ι
  obtain ⟨i,hi',hl,h0,h1,hs⟩ := interior_root L hn hq h hi hne he ha
  refine ⟨i,hi',hl,fun k hk => ?_⟩
  intro F y
  by_cases halg : IsAlgebraic F y
  · refine ⟨halg,?_⟩
    by_contra hno
    have ho := odd_preserves halg (Nat.not_even_iff_odd.mp hno)
    have hm := (algebraic_step L (h.prefix (Nat.succ_le_succ hl.le)) he ha hc hk halg).1
    exact h0 (ho.2 _ (hm ▸ (show scale ι (P.u 0) e ∈
      (pathField ℝ ι c (i+1) P).toSubfield from h1)) hs)
  · exfalso
    apply h0
    apply transcendental_step L (h.prefix (Nat.succ_le_succ hl.le)) he ha hc halg _ h1
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    exact isAlgebraic_algebraMap (A := L) (⟨_,hs⟩ : F)

theorem formal_no_even_interior (hn : 1 ≤ n) (h : Valid (q+1) P)
    (hi : IdentityOnLines (q+1) P g)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    (hc : (Matrix.of fun i j => constantCoeff (pderiv j (c i))).det ≠ 0)
    (halg : let ι := algebraMap (R n) (FractionRing (R n))
      ∀ i, 0 < i → i < q → ∃ k, P.u i k ≠ 0 ∧
        let F := (pathField ℝ ι c i P).toSubfield
        let y := ι (P.p (i+1) k)
        (IsAlgebraic F y → Odd (minpoly F y).natDegree)) : action (q+1) P g = 0 := by
  rcases Nat.eq_zero_or_pos q with rfl|hq
  · exact formal_one hn h hi
  let L := FractionRing (R n)
  let _ : CharZero L := charZero_of_injective_algebraMap (algebraMap ℝ L).injective
  by_contra hne
  obtain ⟨i,hi',hl,hd⟩ := even_interior L hn hq h hi hne he ha hc
  obtain ⟨k,hk,ho⟩ := halg i hi' hl
  obtain ⟨hy,hev⟩ := hd k hk
  exact Nat.not_even_iff_odd.mpr (ho hy) hev

end Ivrii.Formal
