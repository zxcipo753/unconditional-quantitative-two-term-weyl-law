module
public import TwoTermWeylLawLean.R9Ivrii.PencilOperators

/-! ## The transcendental alternative, reduced to first integrals

All derivations, stability statements, contact and jet identities below
are constructed from the optical word. The conclusion is a necessary
condition for a new square root, not an assertion of disjointness. -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n q : ℕ} {P : Path n} {e a : Axes n} {c b : Vars n → R n}
    (L : Type) [Field L] [CharZero L] [Algebra (R n) L] [IsFractionRing (R n) L]
    [Algebra ℝ L] [IsScalarTower ℝ (R n) L]

theorem transcendental_mark_witness (h : Valid (q+1) P)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    (hc : (Matrix.of fun i j => constantCoeff (pderiv j (c i))).det ≠ 0)
    (hb : constantCoeff (P.u q (a none)) ≠ 0)
    (hl : ∀ i, P.u q (a (some i)) = b (.inl i) * P.u q (a none) ∧
      P.p (q+1) (a (some i)) = b (.inr i) + b (.inl i) * P.p (q+1) (a none))
    (hj : (Matrix.of fun i j => constantCoeff (pderiv j (b i))).det ≠ 0) :
    let ι := algebraMap (R n) L
    let F := (pathField ℝ ι c q P).toSubfield
    let y := ι (P.p (q+1) (a none))
    let H := insertRoot F y
    Transcendental F y → ∀ x ∈ pathField ℝ ι c (q+1) P, x ∉ F → x^2 ∈ F →
      (∀ j, ι (b j) ∈ F) ∧ ∃ W : Vars n → Weights n, ∃ D : Vars n → Derivation ℤ L L,
        TotalFrame W ∧ (∀ i f, D i (ι f) = ι (vary (W i) f)) ∧
        (∀ i j, D i (ι (b j)) = (Pi.single i 1 : Vars n → L) j) ∧
        DiffClosed D F ∧ DiffClosed (pencilOp D y) H ∧
        (∀ i, pencilOp D y i y = 0) ∧
        ∃ z ∈ insertRoot H x, z ∉ H ∧ ∀ i, pencilOp D y i z = 0 := by
  intro ι F y H hy x hm hx hs
  have inj : Function.Injective ι := IsFractionRing.injective _ _
  obtain ⟨hr,W,D,hW,hD,hd,hF⟩ := incoming_frame L h he ha hc hb hl hj
  have hq := Nat.lt_succ_self q
  obtain ⟨hp,hjet⟩ := pencilOp_fixes inj (h.incidence q hq) (h.transverse q hq) hb hl hD hd
  have hz : ∀ i, pencilOp D y i y = 0 := hp (a none)
  have hH := pencilOp_stable hF hz
  change x ∈ (pathField ℝ ι c (q+1) P).toSubfield at hm
  rw [path_succ] at hm
  exact ⟨hr,W,D,hW,hD,hd,hF,hH,hz,new_constant_of_mark hy hH hx hs hm hp hjet⟩

end Ivrii.Formal
