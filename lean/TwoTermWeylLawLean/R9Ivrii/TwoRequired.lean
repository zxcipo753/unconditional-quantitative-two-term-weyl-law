module
public import TwoTermWeylLawLean.R9Ivrii.StripEnds

/-! ## A marked orientation requires two nonplanar finite-rank contacts -/

public section
noncomputable section
open MvPowerSeries Set
namespace Ivrii.Formal

variable {n q j : ℕ} {P : Path n} {g : Motion n} {e : Axes n} {c : Vars n → R n}
    (L : Type) [Field L] [CharZero L] [Algebra (R n) L] [IsFractionRing (R n) L]
    [Algebra ℝ L] [IsScalarTower ℝ (R n) L]

theorem no_orientation_except_one (hn : 1 ≤ n) (h : Valid q P)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    (hc : (Matrix.of fun i j => constantCoeff (pderiv j (c i))).det ≠ 0)
    (hj : j < q)
    (hf : ∀ i < q, i ≠ j → PlaneOrInfinite (P.graph i) (P.p (i+1))) :
    let ι := algebraMap (R n) L
    scale ι (P.u 0) e ∉ pathField ℝ ι c q P := by
  intro ι hx
  have hh := strip_orientation (r := j+1) L h he ha hc hj
    (fun i hi hi' => hf i hi' (by omega)) hx
  have hv := h.prefix (show j+1 ≤ q from hj)
  obtain ⟨a,b,hb,hl,hd⟩ := h.full_at (j+1) hj
  have hr := (reversed_field L hv he ha hb hl).2.mp hh
  have hf' (i) (hi : 1 ≤ i) (hi' : i < j+1) :
      PlaneOrInfinite ((P.back (j+1)).graph i) ((P.back (j+1)).p (i+1)) := by
    rw [P.back_contact hi']
    exact hf (j+1-(i+1)) (by omega) (by omega)
  have hh' := strip_orientation L hv.back hb hl hd (Nat.succ_pos j) hf' hr
  exact single_mark_nonsquare L hn (hv.back.prefix (Nat.succ_pos j)) hb hl hh'

theorem formal_mixed_prefix (hn : 1 ≤ n) (h : Valid (q+1) P)
    (hi : IdentityOnLines (q+1) P g) (hj : j < q)
    (hf : ∀ i < q, i ≠ j → PlaneOrInfinite (P.graph i) (P.p (i+1))) :
    action (q+1) P g = 0 := by
  let F := FractionRing (R n)
  let _ : CharZero F := charZero_of_injective_algebraMap (algebraMap ℝ F).injective
  let ι := algebraMap (R n) F
  obtain ⟨e,c,he,ha,hc⟩ := h.full
  have hv := h.prefix (Nat.le_succ q)
  have hno := no_orientation_except_one F hn hv he ha hc hj hf
  by_contra hne
  obtain ⟨i,_,hl,_,hm,_⟩ := interior_root F hn (by omega) h hi hne he ha
  exact hno (path_mono ℝ ι c (show i+1 ≤ q from hl) hm)

end Ivrii.Formal
