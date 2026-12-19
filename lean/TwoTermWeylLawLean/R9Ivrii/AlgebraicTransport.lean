module
public import TwoTermWeylLawLean.R9Ivrii.IndividualCriterion

/-! ## Algebraic and transcendental heights at arbitrary cuts -/

public section
noncomputable section
open MvPowerSeries Set
namespace Ivrii.Formal

theorem algebraic_over_subfield {L : Type} [Field L] {K F : Subfield L}
    (h : K ≤ F) (ha : ∀ x ∈ F, IsAlgebraic K x) (z : L) :
    IsAlgebraic F z ↔ IsAlgebraic K z := by
  let _ : Algebra K F := (Subfield.inclusion h).toAlgebra
  let _ : IsScalarTower K F L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let _ : Algebra.IsAlgebraic K F := by
    constructor
    intro x
    exact (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom K F L)
      (IsScalarTower.toAlgHom K F L).injective).mp (ha _ x.2)
  exact ⟨fun hz => hz.restrictScalars K,algebraic_mono h⟩

variable {n q : ℕ} {P : Path n} {e a : Axes n} {c b : Vars n → R n}
    (L : Type) [Field L] [CharZero L] [Algebra (R n) L] [IsFractionRing (R n) L]
    [Algebra ℝ L] [IsScalarTower ℝ (R n) L]

omit [CharZero L] in
theorem ray_field_le_prefix (h : Valid (q+1) P)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    (hc : (Matrix.of fun i j => constantCoeff (pderiv j (c i))).det ≠ 0)
    (hb : constantCoeff (P.u q (a none)) ≠ 0)
    (hl : ∀ i, P.u q (a (some i)) = b (.inl i) * P.u q (a none) ∧
      P.p (q+1) (a (some i)) = b (.inr i) + b (.inl i) * P.p (q+1) (a none))
    (hj : (Matrix.of fun i j => constantCoeff (pderiv j (b i))).det ≠ 0) :

    let ι := algebraMap (R n) L
    (lineField ℝ ι b).toSubfield ≤ (pathField ℝ ι c q P).toSubfield := by
  intro ι
  have hr := (incoming_frame L h he ha hc hb hl hj).1
  apply IntermediateField.adjoin_le_subfield
  · rintro _ ⟨r,rfl⟩
    exact (pathField ℝ ι c q P).algebraMap_mem r
  · rintro _ ⟨i,rfl⟩
    exact hr i

omit [CharZero L] in
theorem algebraic_transport (h : Valid (q+1) P)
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
    let K := (lineField ℝ ι c).toSubfield
    let M := (lineField ℝ ι b).toSubfield
    (∀ x ∈ F, IsAlgebraic K x) →
      (∀ z : L, IsAlgebraic M z ↔ IsAlgebraic K z) ∧
      (∀ z : L, IsAlgebraic F z ↔ IsAlgebraic K z) := by
  intro ι F K M hF
  have hi : AlgebraicIndependent ℝ (ι ∘ b) := (independent_of_jacobian hj).map'
    (f := IsScalarTower.toAlgHom ℝ (R n) L) (IsFractionRing.injective (R n) L)
  have hr := (incoming_frame L h he ha hc hb hl hj).1
  exact ⟨(field_exchange (b := ι ∘ c) hi rfl (fun i => hF _ (hr i))).2,
    algebraic_over_subfield (fun _ hx => line_le_path hx) hF⟩

end Ivrii.Formal
