module
public import TwoTermWeylLawLean.R9Ivrii.ExtendSegment

/-! ## Dependence in the other order on an actual segment (§4.2) -/

public section
noncomputable section
open MvPowerSeries Set
namespace Ivrii.Formal

variable {n q s : ℕ} {P : Path n} {e a : Axes n} {c b : Vars n → R n}
    (L : Type) [Field L] [CharZero L] [Algebra (R n) L] [IsFractionRing (R n) L]
    [Algebra ℝ L] [IsScalarTower ℝ (R n) L]

theorem finite_opposite_end (h : Valid (q+1) P) (hs : s < q)
    (hb : constantCoeff (P.u q (a none)) ≠ 0)
    (hl : ∀ i, P.u q (a (some i)) = b (.inl i) * P.u q (a none) ∧
      P.p q (a (some i)) = b (.inr i) + b (.inl i) * P.p q (a none))
    (hj : (Matrix.of fun i j => constantCoeff (pderiv j (b i))).det ≠ 0)
    (k : Axis n) :
    let ι := algebraMap (R n) L
    let Rv := P.back q
    let E := (pathField ℝ ι b s Rv).toSubfield
    let EA := (pathField ℝ ι b (s+1) Rv).toSubfield
    let EB := ((P.graph q).markField ι E (P.p (q+1))).toSubfield
    let y := ι (P.p (q+1) k)
    Transcendental E y → IsAlgebraic EA y →
    FiniteDimensional EB ((Rv.graph s).markField ι EB (Rv.p (s+1))) := by
  intro ι Rv E EA EB y ht hd
  let W := P.back (q+1)
  have hr : Valid (s+1) Rv := (h.prefix (Nat.le_succ q)).back.prefix hs
  have hw : Valid (s+1+1) W := h.back.prefix (Nat.succ_le_succ hs)
  have hU : W.u (s+1) = Rv.u s := by simp [W,Rv,Path.back]
  have hP : W.p (s+1+1) = Rv.p (s+1) := by simp [W,Rv,Path.back]
  have hG : W.graph (s+1) = Rv.graph s := by simp [W,Rv,Path.back]
  obtain ⟨e,c,he,ha,hc⟩ := h.full_at (q+1) le_rfl
  have heq : (pathField ℝ ι c (s+1) W).toSubfield = EB :=
    segment_add_right L h hs.le hb hl he ha
  have hf : Full (Rv.p (s+1)) (Rv.u s) := by
    rw [hr.line s (Nat.lt_succ_self s)]
    exact (hr.full_at s (Nat.le_succ s)).shift _
  obtain ⟨f,d,hf,hl',hj'⟩ := hf
  have hke : (lineField ℝ ι d).toSubfield ≤ E :=
    ray_field_le_prefix L hr hb hl hj hf hl' hj'
  have hf' : constantCoeff (W.u (s+1) (f none)) ≠ 0 := hU.symm ▸ hf
  have hm := reciprocal_step (b := d) (y := y) (E := E) L hw he ha hc hf'
    (fun i => by rw [hU,hP]; exact hl' i) hj'
  change (lineField ℝ ι d).toSubfield ≤ E →
    E ≤ (pathField ℝ ι c (s+1) W).toSubfield → _ at hm
  rw [heq,hG,hP] at hm
  have hle : E ≤ EB := le_generated _ _
  have hy : y ∈ EB := generated_mem _ (Or.inl ⟨k,rfl⟩)
  unfold EA at hd
  rw [path_succ] at hd
  exact hm hke hle hy ht hd

end Ivrii.Formal
