module
public import TwoTermWeylLawLean.R9Ivrii.DisjointTensors

/-! ## Dichotomy for every new hit in the real optical tower (§1.4) -/

public section
noncomputable section
open MvPowerSeries
open scoped TensorProduct
namespace Ivrii.Formal

variable {n q : ℕ} {P : Path n} {e : Axes n} {c : Vars n → R n} {k : Axis n}
    (L : Type) [Field L] [CharZero L] [Algebra (R n) L] [IsFractionRing (R n) L]
    [Algebra ℝ L] [IsScalarTower ℝ (R n) L]

omit [CharZero L] [Algebra (R n) L] [IsFractionRing (R n) L] [Algebra ℝ L] [IsScalarTower ℝ (R n) L] in
theorem mark_closed {F : Subfield L} {E : IntermediateField F L}
    (h : ∀ x ∈ E, IsAlgebraic F x → x ∈ F) : IsIntegrallyClosedIn F E := by
  refine isIntegrallyClosedIn_iff.mpr ⟨(algebraMap F E).injective,?_⟩
  intro x hx
  have he := h x x.2 (IntermediateField.isIntegral_iff.mp hx).isAlgebraic
  exact ⟨⟨_,he⟩,Subtype.ext rfl⟩

theorem impact_dichotomy (h : Valid (q+1) P)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    (hc : (Matrix.of fun i j => constantCoeff (pderiv j (c i))).det ≠ 0)
    (hk : P.u q k ≠ 0) :
    let ι := algebraMap (R n) L
    let F := (pathField ℝ ι c q P).toSubfield
    let y := ι (P.p (q+1) k)
    let E := (P.graph q).markField ι F (P.p (q+1))
    (IsAlgebraic F y ∧ E = IntermediateField.adjoin F ({y} : Set L) ∧
      FiniteDimensional F E) ∨
    (Transcendental F y ∧ IsIntegrallyClosedIn F E ∧
      ∀ (A : Type*) [Field A] [Algebra F A] [FiniteDimensional F A], IsField (E ⊗[F] A)) := by
  intro ι F y E
  by_cases ht : IsAlgebraic F y
  · obtain ⟨heq,hfin⟩ := algebraic_step L h he ha hc hk ht
    rw [path_succ] at heq
    exact Or.inl ⟨ht,IntermediateField.toSubfield_injective heq,hfin⟩
  · have hclosed : IsIntegrallyClosedIn F E := by
      apply mark_closed
      intro x hx ha'
      apply transcendental_step L h he ha hc ht x _ ha'
      change x ∈ (pathField ℝ ι c (q+1) P).toSubfield
      rw [path_succ]
      exact hx
    refine Or.inr ⟨ht,hclosed,?_⟩
    intro A _ _ _
    exact disjoint_tensor F E A

end Ivrii.Formal
