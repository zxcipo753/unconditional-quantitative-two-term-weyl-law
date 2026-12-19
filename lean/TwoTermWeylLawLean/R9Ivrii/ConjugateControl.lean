module
public import TwoTermWeylLawLean.R9Ivrii.DistinctEmbedding

/-! ## Controlling the two endpoint fields in the algebraic closure -/

public section
noncomputable section
open MvPowerSeries Set
namespace Ivrii.Formal

variable {L : Type} [Field L] {E K F : Subfield L} {T : IntermediateField K L}

theorem generated_order (E : Subfield L) (S U : Set L) :
    generated (generated E S) U = generated (generated E U) S := by
  have aux (S U : Set L) : generated (generated E S) U ≤ generated (generated E U) S := by
    apply generated_le
    · apply generated_le ((le_generated E U).trans (le_generated _ S))
      exact fun _ hx => generated_mem _ hx
    · exact fun _ hx => le_generated _ S (generated_mem _ hx)
  exact le_antisymm (aux S U) (aux U S)

theorem embedding_transcendental (he : E ≤ K) (y : T) (ht : Transcendental E (y : L))
    (σ : T →ₐ[K] AlgebraicClosure L) : Transcendental E (σ y) := by
  let j := Subfield.inclusion he
  let _ : Algebra E T := ((algebraMap K T).comp j).toAlgebra
  let v : T →ₐ[E] L := { T.val.toRingHom with commutes' := fun _ => rfl }
  let w : T →ₐ[E] AlgebraicClosure L :=
    { σ.toRingHom with commutes' := fun r => σ.commutes (j r) }
  exact fun hy => ht (((isAlgebraic_algHom_iff w w.injective).mp hy).algHom v)

theorem conjugate_control [CharZero L] [FiniteDimensional K T] (he : E ≤ K)
    (hf : ∀ x ∈ K, IsAlgebraic F x) (y : T) (ht : Transcendental E (y : L))
    (hne : (y : L) ∉ K) :
    ∃ σ : T →ₐ[K] AlgebraicClosure L,
      σ y ≠ algebraMap L (AlgebraicClosure L) (y : L) ∧
      Transcendental E (σ y) ∧ ∀ z : T, IsAlgebraic F (σ z) := by
  obtain ⟨σ,hσ⟩ := distinct_embedding y hne
  exact ⟨σ,hσ,embedding_transcendental he y ht σ,fun z =>
    algebraic_conjugate hf ((Algebra.IsAlgebraic.isAlgebraic z).algHom σ)⟩

end Ivrii.Formal
