module
public import TwoTermWeylLawLean.R9Ivrii.PlaneTwoMarks
public import TwoTermWeylLawLean.R9Ivrii.SpatialThreeWord
public import TwoTermWeylLawLean.R9Ivrii.DoubleFormal

/-! ## Two arbitrary markings and Theorem B through three reflections

The initial orientation is not rational in the full two-mark field, in
any ambient dimension. This includes contacts whose separation vanishes
to positive order and coincident contacts. -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n q : ℕ} {P : Path n} {g : Motion n} {e : Axes n} {c : Vars n → R n}

theorem two_marks_nonsquare (L : Type) [Field L] [CharZero L] [Algebra (R n) L]
    [IsFractionRing (R n) L] [Algebra ℝ L] [IsScalarTower ℝ (R n) L]
    (hn : 1 ≤ n) (h : Valid 2 P)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    (hc : (Matrix.of fun i j => constantCoeff (pderiv j (c i))).det ≠ 0) :
    let ι := algebraMap (R n) L
    scale ι (P.u 0) e ∉ pathField ℝ ι c 2 P := by
  intro ι hx
  obtain rfl : n = 1 := pair_root_plane L hn h he ha hc hx
  exact plane_two_marks L h he ha hc hx

theorem formal_three (hn : 1 ≤ n) (h : Valid 3 P) (hi : IdentityOnLines 3 P g) :
    action 3 P g = 0 := by
  let L := FractionRing (R n)
  let _ : CharZero L := charZero_of_injective_algebraMap (algebraMap ℝ L).injective
  obtain ⟨e,c,he,ha,hc⟩ := h.full
  by_contra hne
  obtain ⟨i,h0,hl,_,hx,_⟩ := interior_root (q := 2) L hn (by decide) h hi hne he ha
  obtain rfl : i = 1 := by omega
  exact two_marks_nonsquare L hn (h.prefix (by decide)) he ha hc hx

theorem formal_upto_three (hn : 1 ≤ n) (hq : q ≤ 3) (h : Valid q P)
    (hi : IdentityOnLines q P g) : action q P g = 0 := by
  rcases (show q ≤ 2 ∨ q = 3 by omega) with hq'|rfl
  · exact formal_upto_two hn hq' h hi
  · exact formal_three hn h hi

end Ivrii.Formal
