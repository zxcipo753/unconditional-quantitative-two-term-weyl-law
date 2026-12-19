module
public import TwoTermWeylLawLean.R9Ivrii.LateAlgebraic

/-! ## Theorem B with two adjacent unrestricted marks, an unrestricted last mirror and arbitrary plane or nonalgebraic contacts -/

@[expose] public section
noncomputable section
open MvPowerSeries Set
namespace Ivrii.Formal

variable {n q r : ℕ} {P : Path n} {e : Axes n} {c : Vars n → R n}
    (L : Type) [Field L] [CharZero L] [Algebra (R n) L] [IsFractionRing (R n) L]
    [Algebra ℝ L] [IsScalarTower ℝ (R n) L]

variable {j : ℕ} {g : Motion n}

theorem adjacent_nonsquare (hn : 1 ≤ n) (h : Valid q P)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    (hc : (Matrix.of fun i j => constantCoeff (pderiv j (c i))).det ≠ 0)
    (hj : j+1 < q)
    (hf : ∀ i < q, i ≠ j → i ≠ j+1 → PlaneOrNonalgebraic (P.graph i) (P.p (i+1))) :
    let ι := algebraMap (R n) L
    scale ι (P.u 0) e ∉ pathField ℝ ι c q P := by
  intro ι hx
  have hh := strip_nonalgebraic_orientation (r := j+2) L h he ha hc hj
    (fun i hi hi' => hf i hi' (by omega) (by omega)) hx
  have hv := h.prefix (show j+2 ≤ q from hj)
  obtain ⟨a,b,hb,hl,hd⟩ := h.full_at (j+2) hj
  have hr := (reversed_field L hv he ha hb hl).2.mp hh
  have hf' (i) (hi : 2 ≤ i) (hi' : i < j+2) :
      PlaneOrNonalgebraic ((P.back (j+2)).graph i) ((P.back (j+2)).p (i+1)) := by
    rw [P.back_contact hi']
    exact hf (j+2-(i+1)) (by omega) (by omega) (by omega)
  have hh' := strip_nonalgebraic_orientation L hv.back hb hl hd (show 2 ≤ j+2 by omega) hf' hr
  exact two_marks_nonsquare L hn (hv.back.prefix (show 2 ≤ j+2 by omega)) hb hl hd hh'

theorem formal_adjacent_prefix (hn : 1 ≤ n) (h : Valid (q+1) P)
    (hi : IdentityOnLines (q+1) P g) (hj : j+1 < q)
    (hf : ∀ i < q, i ≠ j → i ≠ j+1 → PlaneOrNonalgebraic (P.graph i) (P.p (i+1))) :
    action (q+1) P g = 0 := by
  let F := FractionRing (R n)
  let _ : CharZero F := charZero_of_injective_algebraMap (algebraMap ℝ F).injective
  let ι := algebraMap (R n) F
  obtain ⟨e,c,he,ha,hc⟩ := h.full
  have hv := h.prefix (Nat.le_succ q)
  have hno := adjacent_nonsquare F hn hv he ha hc hj hf
  by_contra hne
  obtain ⟨i,_,hl,_,hm,_⟩ := interior_root F hn (by omega) h hi hne he ha
  exact hno (path_mono ℝ ι c (show i+1 ≤ q from hl) hm)

end Ivrii.Formal
