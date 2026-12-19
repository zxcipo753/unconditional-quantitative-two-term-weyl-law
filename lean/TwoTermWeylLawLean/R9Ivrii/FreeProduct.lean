module
public import TwoTermWeylLawLean.R9Ivrii.FreeIndependence

/-! ## Multiplication over the common field (§1.5) -/

@[expose] public section
noncomputable section
open Set
namespace Ivrii.Formal

variable {L I : Type} [Field L] {K M : Subfield L} {y : L}
    {D : I → Derivation ℤ L L}

def overBase {K M : Subfield L} (h : K ≤ M) : IntermediateField K L :=
  M.toIntermediateField fun x : K => h x.2

theorem free_disjoint (hle : K ≤ M) (ht : Transcendental M y)
    (hd : DiffClosed D (insertRoot M y))
    (h0 : ∀ x ∈ insertRoot M y, (∀ i, D i x = 0) → x ∈ insertRoot K y)
    {H : IntermediateField K L}
    (hh : H.toSubfield ≤ generated (insertRoot K y) (stationary D : Set L)) :
    (overBase hle).LinearDisjoint H := by
  let E := generated (insertRoot K y) (stationary D : Set L)
  have hke : K ≤ E := (le_insertRoot _ _).trans (le_generated _ _)
  have hi : (overBase hle).LinearDisjoint (overBase hke) := by
    let B := Module.Basis.ofVectorSpace K (overBase hle)
    apply IntermediateField.LinearDisjoint.of_basis_left B
    have hv := B.linearIndependent.map' (overBase hle).val.toLinearMap
      (LinearMap.ker_eq_bot.mpr (overBase hle).val.injective)
    exact free_independent hle ht hd h0 hv (fun i => (B i).2)
  exact hi.of_le_right hh

theorem free_product (hle : K ≤ M) (ht : Transcendental M y)
    (hd : DiffClosed D (insertRoot M y))
    (h0 : ∀ x ∈ insertRoot M y, (∀ i, D i x = 0) → x ∈ insertRoot K y)
    {H : IntermediateField K L}
    (hh : H.toSubfield ≤ generated (insertRoot K y) (stationary D : Set L)) :
    Function.Injective ((overBase hle).toSubalgebra.mulMap H.toSubalgebra) :=
  Subalgebra.linearDisjoint_iff_injective.mp
    (IntermediateField.linearDisjoint_iff'.mp (free_disjoint hle ht hd h0 hh))

end Ivrii.Formal
