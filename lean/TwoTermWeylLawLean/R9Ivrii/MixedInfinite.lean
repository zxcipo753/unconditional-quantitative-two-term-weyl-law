module
public import TwoTermWeylLawLean.R9Ivrii.InteriorRank

/-! ## Actions with arbitrary endpoints and planar or infinite-rank interiors -/

public section
noncomputable section
open MvPowerSeries Set
namespace Ivrii.Formal

variable {n q : ℕ} {P : Path n} {g : Motion n}

theorem formal_infinite_interior (hn : 1 ≤ n) (h : Valid (q+1) P)
    (hi : IdentityOnLines (q+1) P g)
    (hm : ∀ i, 0 < i → i < q → InfiniteJets (P.graph i) (P.p (i+1)) ∨
      (∀ j, ∃ r : ℝ, (P.graph i).normal (P.p (i+1)) j = C r)) :
    action (q+1) P g = 0 := by
  rcases Nat.eq_zero_or_pos q with rfl|hq
  · exact formal_one hn h hi
  let L := FractionRing (R n)
  let _ : CharZero L := charZero_of_injective_algebraMap (algebraMap ℝ L).injective
  obtain ⟨e,c,he,ha,hc⟩ := h.full
  by_contra hne
  obtain ⟨i,h0,hl,hf,hp,_⟩ := finite_rank_interior L hn hq h hi hne he ha hc
  exact (hm i h0 hl).elim hf hp

theorem formal_mixed_interior (hn : 1 ≤ n) (h : Valid (q+1) P)
    (hi : IdentityOnLines (q+1) P g)
    {e : Axes n} {c : Vars n → R n}
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    (hc : (Matrix.of fun i j => constantCoeff (pderiv j (c i))).det ≠ 0)
    (hm : let ι := algebraMap (R n) (FractionRing (R n))
      ∀ i, 0 < i → i < q → InfiniteJets (P.graph i) (P.p (i+1)) ∨
        (∀ j, ∃ r : ℝ, (P.graph i).normal (P.p (i+1)) j = C r) ∨
        ∃ k, P.u i k ≠ 0 ∧
          let F := (pathField ℝ ι c i P).toSubfield
          let y := ι (P.p (i+1) k)
          (IsAlgebraic F y → Odd (minpoly F y).natDegree)) : action (q+1) P g = 0 := by
  rcases Nat.eq_zero_or_pos q with rfl|hq
  · exact formal_one hn h hi
  let L := FractionRing (R n)
  let _ : CharZero L := charZero_of_injective_algebraMap (algebraMap ℝ L).injective
  by_contra hne
  obtain ⟨i,h0,hl,hf,hp,hk⟩ := finite_rank_interior L hn hq h hi hne he ha hc
  rcases hm i h0 hl with ht|ht|⟨k,hu,ho⟩
  · exact hf ht
  · exact hp ht
  · obtain ⟨halg,hev⟩ := hk k hu
    exact (Nat.not_even_iff_odd.mpr (ho halg)) hev

end Ivrii.Formal
