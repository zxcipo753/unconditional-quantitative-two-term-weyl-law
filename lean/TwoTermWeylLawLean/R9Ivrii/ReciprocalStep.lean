module
public import TwoTermWeylLawLean.R9Ivrii.DisjointTransfer

/-! ## A free step preserves transcendence even over an intermediate background -/

public section
noncomputable section
open MvPowerSeries Set
namespace Ivrii.Formal

variable {n q : ℕ} {P : Path n} {e a : Axes n} {c b : Vars n → R n}
    (L : Type) [Field L] [CharZero L] [Algebra (R n) L] [IsFractionRing (R n) L]
    [Algebra ℝ L] [IsScalarTower ℝ (R n) L]

theorem reciprocal_step (h : Valid (q+1) P)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    (hc : (Matrix.of fun i j => constantCoeff (pderiv j (c i))).det ≠ 0)
    (hb : constantCoeff (P.u q (a none)) ≠ 0)
    (hl : ∀ i, P.u q (a (some i)) = b (.inl i) * P.u q (a none) ∧
      P.p (q+1) (a (some i)) = b (.inr i) + b (.inl i) * P.p (q+1) (a none))
    (hj : (Matrix.of fun i j => constantCoeff (pderiv j (b i))).det ≠ 0) 
    {E : Subfield L} {y : L} :
    let ι := algebraMap (R n) L
    let F := (pathField ℝ ι c q P).toSubfield
    (lineField ℝ ι b).toSubfield ≤ E → E ≤ F → y ∈ F → Transcendental E y →
    IsAlgebraic ((P.graph q).markField ι E (P.p (q+1))).toSubfield y →
    FiniteDimensional F ((P.graph q).markField ι F (P.p (q+1))) := by
  intro ι F hke hef hy ht hdep
  have hk : P.u q (a none) ≠ 0 := fun hz => hb (by rw [hz,map_zero])
  by_cases h0 : IsAlgebraic F (ι (P.p (q+1) (a none)))
  · exact (algebraic_step L h he ha hc hk h0).2
  exfalso
  let K := (lineField ℝ ι b).toSubfield
  let H := (P.graph q).markField ι K (P.p (q+1))
  obtain ⟨_,hd,_⟩ := free_incidence L h he ha hc hb hl hj h0
  have ht' := disjoint_transfer hke hef hd hy ht
  apply ht'
  apply algebraic_mono _ hdep
  apply generated_le (le_generated E (H : Set L))
  exact fun _ hz => generated_mem E (show _ ∈ H from IntermediateField.subset_adjoin _ _ hz)

theorem free_causing_step (h : Valid (q+1) P)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    (hc : (Matrix.of fun i j => constantCoeff (pderiv j (c i))).det ≠ 0)
    {y : L} :
    let ι := algebraMap (R n) L
    let F := (pathField ℝ ι c q P).toSubfield
    Transcendental F y → IsAlgebraic (pathField ℝ ι c (q+1) P).toSubfield y →
    AlgebraicIndependent ℝ (P.p (q+1)) ∧
      ∀ k, P.u q k ≠ 0 → Transcendental F (ι (P.p (q+1) k)) := by
  intro ι F ht hy
  constructor
  · by_contra hp
    exact ht (((algebraic_contact L h he ha hc hp).2 y).mp hy)
  · intro k hk hx
    let E := (P.graph q).markField ι F (P.p (q+1))
    let _ : FiniteDimensional F E := (algebraic_step L h he ha hc hk hx).2
    rw [path_succ] at hy
    exact ht (algebraic_below_closure (fun _ hz => algebraic_in_field (E := E) hz) hy)

end Ivrii.Formal
