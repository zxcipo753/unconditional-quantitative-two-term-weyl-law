module
public import TwoTermWeylLawLean.R9Ivrii.InteriorRoot

/-! ## A zero-action theorem allowing odd algebraic degrees at all interior contacts -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n q : ℕ} {P : Path n} {g : Motion n} {e : Axes n} {c : Vars n → R n}

theorem formal_odd_interior (hn : 1 ≤ n) (h : Valid (q+1) P)
    (hi : IdentityOnLines (q+1) P g)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    (hc : (Matrix.of fun i j => constantCoeff (pderiv j (c i))).det ≠ 0)
    (halg : let ι := algebraMap (R n) (FractionRing (R n))
      ∀ i, 0 < i → i < q → ∃ k, P.u i k ≠ 0 ∧
        let F := (pathField ℝ ι c i P).toSubfield
        let y := ι (P.p (i+1) k)
        IsAlgebraic F y ∧ Odd (minpoly F y).natDegree) : action (q+1) P g = 0 := by
  rcases Nat.eq_zero_or_pos q with rfl|hq
  · exact formal_one hn h hi
  let L := FractionRing (R n)
  let _ : CharZero L := charZero_of_injective_algebraMap (algebraMap ℝ L).injective
  by_contra hne
  obtain ⟨i,hi',hl,hd⟩ := interior_degree L hn hq h hi hne he ha hc
  obtain ⟨k,hk,hy,ho⟩ := halg i hi' hl
  rcases hd k hk with ht|⟨_,hev⟩
  · exact ht hy
  · exact (Nat.not_even_iff_odd.mpr ho) hev

end Ivrii.Formal
