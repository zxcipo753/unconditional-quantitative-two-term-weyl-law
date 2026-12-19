module
public import TwoTermWeylLawLean.R9Ivrii.ConjugateControl

/-! ## The conjugate alternative for a dependent nonalgebraic end (§4.2) -/

public section
noncomputable section
open MvPowerSeries Set
namespace Ivrii.Formal

variable {n q s : ℕ} {P : Path n} {e a : Axes n} {c b : Vars n → R n}
    (L : Type) [Field L] [CharZero L] [Algebra (R n) L] [IsFractionRing (R n) L]
    [Algebra ℝ L] [IsScalarTower ℝ (R n) L]

theorem dependent_conjugate (h : Valid (q+1) P)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    (hb : constantCoeff (P.u q (a none)) ≠ 0)
    (hl : ∀ i, P.u q (a (some i)) = b (.inl i) * P.u q (a none) ∧
      P.p q (a (some i)) = b (.inr i) + b (.inl i) * P.p q (a none))
    (hj : (Matrix.of fun i j => constantCoeff (pderiv j (b i))).det ≠ 0)
    {k : Axis n} (hk : P.u q k ≠ 0) (ht : AlgebraicIndependent ℝ (P.p (q+1))) :
    let ι := algebraMap (R n) L
    let y := ι (P.p (q+1) k)
    IsAlgebraic (pathField ℝ ι c q P).toSubfield y →
    y ∉ (pathField ℝ ι c q P).toSubfield →
    ∃ s < q,
      let Rv := P.back q
      let E := (pathField ℝ ι b s Rv).toSubfield
      let EA := (pathField ℝ ι b (s+1) Rv).toSubfield
      let EB := ((P.graph q).markField ι E (P.p (q+1))).toSubfield
      let T := (P.graph q).markField ι EA (P.p (q+1))
      Transcendental E y ∧ AlgebraicIndependent ℝ (Rv.p (s+1)) ∧
      (∀ j, Rv.u s j ≠ 0 → Transcendental E (ι (Rv.p (s+1) j))) ∧
      T.toSubfield = ((Rv.graph s).markField ι EB (Rv.p (s+1))).toSubfield ∧
      FiniteDimensional EA T ∧
      ∃ (hy : y ∈ T) (σ : T →ₐ[EA] AlgebraicClosure L),
        σ ⟨y,hy⟩ ≠ algebraMap L (AlgebraicClosure L) y ∧
        Transcendental E (σ ⟨y,hy⟩) ∧ ∀ z : T, IsAlgebraic EB (σ z) := by
  intro ι y hd hn
  obtain ⟨s,hs,hfree,_,hp,hx,hT,hT'⟩ := dependent_segment L h he ha hb hl hj hk ht hd
  refine ⟨s,hs,?_⟩
  intro Rv E EA EB T
  let U := (Rv.graph s).markField ι EB (Rv.p (s+1))
  have hcomm : T.toSubfield = U.toSubfield := by
    unfold T EA
    rw [path_succ]
    exact generated_order E
      (range (ι ∘ Rv.p (s+1)) ∪ range (ι ∘ (Rv.graph s).jet (Rv.p (s+1))))
      (range (ι ∘ P.p (q+1)) ∪ range (ι ∘ (P.graph q).jet (P.p (q+1))))
  have hrev : pathField ℝ ι c q P = pathField ℝ ι b q Rv :=
    (reversed_field L (h.prefix (Nat.le_succ q)) he ha hb hl).1
  have hne : y ∉ EA := by
    rw [hrev] at hn
    exact fun hy => hn (path_mono ℝ ι b (show s+1 ≤ q from hs) hy)
  have hle : E ≤ EA := fun _ hz => path_mono ℝ ι b (Nat.le_succ s) hz
  have hf : ∀ x ∈ EA, IsAlgebraic EB x := by
    intro x hx'
    have hm : x ∈ T.toSubfield := T.algebraMap_mem ⟨_,hx'⟩
    rw [hcomm] at hm
    exact algebraic_in_field (E := U) hm
  have hy : y ∈ T := IntermediateField.subset_adjoin _ _ (Or.inl ⟨k,rfl⟩)
  exact ⟨hfree,hp,hx,hcomm,hT,hy,conjugate_control hle hf (⟨_,hy⟩ : T) hfree hne⟩

end Ivrii.Formal
