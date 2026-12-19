module
public import TwoTermWeylLawLean.R9Ivrii.ConstantDescent
public import TwoTermWeylLawLean.R9Ivrii.OddWords

/-! ## A new square root at a transcendental mark would give a new first integral -/

public section
noncomputable section
open Set
namespace Ivrii.Formal

variable {L I : Type} [Field L] {F : Subfield L} {x y : L} {D : I → Derivation ℤ L L}

theorem transcendental_preserves (hy : Transcendental F y) :
    PreservesSquares F (insertRoot F y) := by
  have ha : AlgebraicIndependent F (fun _ : Unit => y) :=
    algebraicIndependent_unique_type_iff.mpr hy
  simpa only [range_const,insertRoot] using rational_preserves _ ha

theorem new_constant [CharZero L] (hy : Transcendental F y)
    (hd : DiffClosed D (insertRoot F y)) (hx : x ∉ F) (hs : x^2 ∈ F)
    (he : x ∈ IntermediateField.adjoin (insertRoot F y) (stationary D : Set L)) :
    ∃ z ∈ insertRoot (insertRoot F y) x, z ∉ insertRoot F y ∧ ∀ i, D i z = 0 := by
  let H := insertRoot F y
  have ha : IsAlgebraic H x := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    exact isAlgebraic_algebraMap (A := L) (⟨_,le_insertRoot F y hs⟩ : H)
  have hm : DiffClosed D (insertRoot H x) := hd.algebraic ha
  by_contra hn
  apply hx
  apply (transcendental_preserves hy).2 x _ hs
  apply constants_descent (le_insertRoot H x) hm _ (root_mem H x) he
  intro z hz h0
  exact by_contra fun hne => hn ⟨z,hz,hne,h0⟩

theorem new_constant_of_mark [CharZero L] {n : ℕ} {G : Graph n} {p : V n}
    {ι : R n →+* L} (hy : Transcendental F y)
    (hd : DiffClosed D (insertRoot F y)) (hx : x ∉ F) (hs : x^2 ∈ F)
    (he : x ∈ G.markField ι F p) (hp : ∀ j i, D i (ι (p j)) = 0)
    (hj : ∀ is i, D i (ι (G.jet p is)) = 0) :
    ∃ z ∈ insertRoot (insertRoot F y) x, z ∉ insertRoot F y ∧ ∀ i, D i z = 0 := by
  apply new_constant hy hd hx hs
  let H := insertRoot F y
  let E := IntermediateField.adjoin H (stationary D : Set L)
  have hle : (G.markField ι F p).toSubfield ≤ E.toSubfield := by
    apply IntermediateField.adjoin_le_subfield
    · rintro _ ⟨r,rfl⟩
      exact E.algebraMap_mem ⟨_,le_insertRoot F y r.2⟩
    rintro _ (⟨j,rfl⟩|⟨is,rfl⟩)
    · exact IntermediateField.subset_adjoin H _ (hp j)
    · exact IntermediateField.subset_adjoin H _ (hj is)
  exact hle he

end Ivrii.Formal
