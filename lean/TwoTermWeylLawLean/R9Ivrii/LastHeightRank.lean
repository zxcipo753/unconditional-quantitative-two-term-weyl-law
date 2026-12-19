module
public import TwoTermWeylLawLean.R9Ivrii.ConjugateRank
import Mathlib.Tactic.Ring

/-! ## A nonrational dependent contact on a real optical path has finite rank over an interior segment -/

public section
noncomputable section
open MvPowerSeries Set
namespace Ivrii.Formal

variable {n q s : ℕ} {P : Path n} {e a : Axes n} {c b : Vars n → R n}
    (L : Type) [Field L] [CharZero L] [Algebra (R n) L] [IsFractionRing (R n) L]
    [Algebra ℝ L] [IsScalarTower ℝ (R n) L]

theorem incident_shift_coordinates (h : Valid (q+1) P)
    (hl : ∀ i, P.u q (a (some i)) = b (.inl i) * P.u q (a none) ∧
      P.p q (a (some i)) = b (.inr i) + b (.inl i) * P.p q (a none)) :
    ∀ i, P.u q (a (some i)) = b (.inl i) * P.u q (a none) ∧
      P.p (q+1) (a (some i)) = b (.inr i) + b (.inl i) * P.p (q+1) (a none) := by
  intro i
  refine ⟨(hl i).1,?_⟩
  rw [h.line q (Nat.lt_succ_self q)]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,(hl i).2,(hl i).1]
  ring

theorem last_height_rank (h : Valid (q+1) P)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    (hb : constantCoeff (P.u q (a none)) ≠ 0)
    (hl : ∀ i, P.u q (a (some i)) = b (.inl i) * P.u q (a none) ∧
      P.p q (a (some i)) = b (.inr i) + b (.inl i) * P.p q (a none))
    (hj : (Matrix.of fun i j => constantCoeff (pderiv j (b i))).det ≠ 0)
    (ht : AlgebraicIndependent ℝ (P.p (q+1))) :
    let ι := algebraMap (R n) L
    let y := ι (P.p (q+1) (a none))
    IsAlgebraic (pathField ℝ ι c q P).toSubfield y →
    y ∉ (pathField ℝ ι c q P).toSubfield →
    ∃ s < q,
      let E := (pathField ℝ ι b s (P.back q)).toSubfield
      let B := ((P.graph q).markField ι E (P.p (q+1))).toSubfield
      Transcendental E y ∧
      ∃ U : Set L, U.Finite ∧ U ⊆ B ∧ ∀ z ∈ B, IsAlgebraic (generated E U) z := by
  intro ι y hd hn
  have hk : P.u q (a none) ≠ 0 := fun hz => hb (by rw [hz,map_zero])
  obtain ⟨s,hs,hfree,_,_,hcomm,hT,hy,σ,hne,_,hσ⟩ :=
    dependent_conjugate L h he ha hb hl hj hk ht hd hn
  refine ⟨s,hs,?_⟩
  intro E B
  let Rv := P.back q
  let EA := (pathField ℝ ι b (s+1) Rv).toSubfield
  let T := (P.graph q).markField ι EA (P.p (q+1))
  let U := (Rv.graph s).markField ι B (Rv.p (s+1))
  have hdep : IsAlgebraic EA y := algebraic_in_field (E := T) hy
  let _ : FiniteDimensional B U := finite_opposite_end L h hs hb hl hj _ hfree hdep
  have hle : E ≤ EA := fun _ hx => path_mono ℝ ι b (Nat.le_succ s) hx
  have hbk : ∀ x ∈ EA, IsAlgebraic B x := by
    intro x hx
    have hm : x ∈ T.toSubfield := T.algebraMap_mem ⟨_,hx⟩
    change T.toSubfield = U.toSubfield at hcomm
    rw [hcomm] at hm
    exact algebraic_in_field (E := U) hm
  have hbt : B ≤ T.toSubfield := generated_le (hle.trans (le_generated _ _))
    (fun _ hx => generated_mem _ hx)
  obtain ⟨W,D,hW,hD,hc,hstable⟩ :=
    stable_prefixes L (h.prefix (Nat.le_succ q)).back hb hl hj
  have hm (j) : ι (b j) ∈ E :=
    line_le_path (IntermediateField.subset_adjoin _ _ (mem_range_self j))
  have hq := Nat.lt_succ_self q
  exact ⟨hfree,conjugate_rank (IsFractionRing.injective (R n) L) (h.unit q hq.le)
    (h.incidence q hq) (h.transverse q hq) hb (incident_shift_coordinates h hl) hj
    hW hD hc (hstable s hs.le) (hstable (s+1) hs) hle hm (y := ⟨_,hy⟩) rfl σ hne
    hbt hbk (hσ _)⟩

end Ivrii.Formal
