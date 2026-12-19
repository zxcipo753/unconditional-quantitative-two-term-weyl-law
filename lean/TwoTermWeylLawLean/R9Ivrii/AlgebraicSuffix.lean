module
public import TwoTermWeylLawLean.R9Ivrii.EndLineField

/-! ## Dependence at any cut before an algebraic suffix of an identity -/

public section
noncomputable section
open MvPowerSeries Set
namespace Ivrii.Formal

variable {n q i : ℕ} {g : Motion n} {P : Path n} {e a : Axes n} {c b : Vars n → R n}
    (L : Type) [Field L] [CharZero L] [Algebra (R n) L] [IsFractionRing (R n) L]
    [Algebra ℝ L] [IsScalarTower ℝ (R n) L]

theorem suffix_ray (h : Valid q P) (hi : IdentityOnLines q P g)
    (hi' : i < q) (hs : ∀ j, i < j → j < q → ¬ AlgebraicIndependent ℝ (P.p (j+1)))
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none)) :
    let ι := algebraMap (R n) L
    let F := (pathField ℝ ι c i P).toSubfield
    let E := (algebraicClosure F L).toSubfield
    Anchored ι E (P.p (i+1)) (P.u (i+1)) ∧ Scaled ι E 1 (P.u (i+1)) := by
  intro ι F E
  let r := q-(i+1)
  have hr : r < q := by unfold r; omega
  have heq : q-r = i+1 := by unfold r; omega
  have heq' : q-(r+1) = i := by unfold r; omega
  have inj : Function.Injective ι := IsFractionRing.injective _ _
  obtain ⟨a,b,hb,hl,hj⟩ := h.full_at q le_rfl
  have hle : (lineField ℝ ι b).toSubfield ≤ F := by
    intro z hz
    exact line_le_path (closing_line_le inj (phase_constants n L) hi he ha hb hl hz)
  have hpre : ∀ j < r, ¬ AlgebraicIndependent ℝ ((P.back q).p (j+1)) := by
    intro j hj'
    rw [P.back_contact (hj'.trans hr)]
    exact hs _ (by omega) (by omega)
  have hrev := h.back.prefix (show r+1 ≤ q from hr)
  have halg := algebraic_prefix L (hrev.prefix (Nat.le_succ r)) hb hl hj hpre
  obtain ⟨hp,hu,hx⟩ := path_incoming hrev inj (K := ℝ)
    (fun v => ⟨v,phase_constants n L v⟩) hb hl
  have ha' := line_in_algebraic_closure hp hu hx (hrev.unit r (Nat.le_succ r))
    (fun z hz => algebraic_mono hle (halg z hz))
  rw [P.back_contact hr,heq',show (P.back q).u r = P.u (i+1) from congrArg P.u heq] at ha'
  exact ha'

theorem dependent_before_suffix (hn : 1 ≤ n) (h : Valid q P) (hi : IdentityOnLines q P g)
    (hi' : i < q) (hs : ∀ j, i < j → j < q → ¬ AlgebraicIndependent ℝ (P.p (j+1)))
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none)) :
    let ι := algebraMap (R n) L
    let F := (pathField ℝ ι c i P).toSubfield
    ∀ k, IsAlgebraic F (ι (P.p (i+1) k)) := by
  intro ι F
  have inj : Function.Injective ι := IsFractionRing.injective _ _
  obtain ⟨hp,hu,hx⟩ := path_incoming (h.prefix (show i+1 ≤ q from hi')) inj (K := ℝ)
    (fun r => ⟨r,phase_constants n L r⟩) he ha
  obtain ⟨ha',hs'⟩ := line_in_algebraic_closure hp hu hx (h.unit i hi'.le) (F := F)
    (fun _ hz => isAlgebraic_algebraMap (A := L) (⟨_,hz⟩ : F))
  obtain ⟨hb,hv⟩ := suffix_ray L h hi hi' hs he ha
  obtain ⟨hm,hd⟩ := h.angle_ne hn i hi'
  have hy := ha'.intersection inj hb hs' hv (h.unit i hi'.le) (h.unit (i+1) hi')
    one_ne_zero hm hd
  exact fun k => mem_algebraicClosure_iff.mp (hy k)

end Ivrii.Formal
