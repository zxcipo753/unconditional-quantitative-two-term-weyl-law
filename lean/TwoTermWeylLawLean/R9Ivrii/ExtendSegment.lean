module
public import TwoTermWeylLawLean.R9Ivrii.ReverseSegment

/-! ## Adding a right endpoint to a field based on the last intervening line -/

public section
noncomputable section
open MvPowerSeries Set
namespace Ivrii.Formal

variable {n q s : ℕ} {P : Path n} {e a : Axes n} {c b : Vars n → R n}
    (L : Type) [Field L] [CharZero L] [Algebra (R n) L] [IsFractionRing (R n) L]
    [Algebra ℝ L] [IsScalarTower ℝ (R n) L]

omit [CharZero L] in
theorem segment_add_right (h : Valid (q+1) P) (hs : s ≤ q)
    (hb : constantCoeff (P.u q (a none)) ≠ 0)
    (hl : ∀ i, P.u q (a (some i)) = b (.inl i) * P.u q (a none) ∧
      P.p q (a (some i)) = b (.inr i) + b (.inl i) * P.p q (a none))
    (he : constantCoeff (P.u (q+1) (e none)) ≠ 0)
    (ha : ∀ i, P.u (q+1) (e (some i)) = c (.inl i) * P.u (q+1) (e none) ∧
      P.p (q+1) (e (some i)) = c (.inr i) + c (.inl i) * P.p (q+1) (e none)) :
    let ι := algebraMap (R n) L
    let E := (pathField ℝ ι b s (P.back q)).toSubfield
    (pathField ℝ ι c (s+1) (P.back (q+1))).toSubfield =
      ((P.graph q).markField ι E (P.p (q+1))).toSubfield := by
  intro ι E
  let j := q-s
  have hj : j+s=q := Nat.sub_add_cancel hs
  obtain ⟨f,d,hf,hd,_⟩ := h.full_at j (by omega)
  have hr := reverse_segment L (h.prefix (Nat.le_succ q)) hj hf hd hb hl
  have hr' := reverse_segment L h (by omega : j+(s+1) = q+1) hf hd he ha
  unfold E
  rw [← hr',← hr,path_succ]
  simp only [Path.suffix,hj,← Nat.add_assoc j s 1]
  rfl

theorem segment_finite_right (h : Valid (q+1) P) (hs : s ≤ q)
    (hb : constantCoeff (P.u q (a none)) ≠ 0)
    (hl : ∀ i, P.u q (a (some i)) = b (.inl i) * P.u q (a none) ∧
      P.p q (a (some i)) = b (.inr i) + b (.inl i) * P.p q (a none))
    {k : Axis n} (hk : P.u q k ≠ 0) :
    let ι := algebraMap (R n) L
    let E := (pathField ℝ ι b s (P.back q)).toSubfield
    IsAlgebraic E (ι (P.p (q+1) k)) →
      FiniteDimensional E ((P.graph q).markField ι E (P.p (q+1))) := by
  intro ι E hy
  let j := q-s
  have hj : j+s=q := Nat.sub_add_cancel hs
  obtain ⟨f,d,hf,hd,ht⟩ := h.full_at j (by omega)
  have hr := reverse_segment L (h.prefix (Nat.le_succ q)) hj hf hd hb hl
  have hv := h.suffix (i := j) (k := s+1) (by omega)
  have hks : (P.suffix j).u s k ≠ 0 := by simpa only [Path.suffix,hj] using hk
  have hh : (P.suffix j).p (s+1) = P.p (q+1) := congrArg P.p (by omega : j+(s+1) = q+1)
  have hg : (P.suffix j).graph s = P.graph q := congrArg P.graph hj
  have ha := (algebraic_step L hv hf hd ht hks)
  dsimp only at ha
  rw [hr,hh,hg] at ha
  exact (ha hy).2

end Ivrii.Formal
