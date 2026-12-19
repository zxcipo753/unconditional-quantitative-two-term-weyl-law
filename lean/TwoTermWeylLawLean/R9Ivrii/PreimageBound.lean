module
public import TwoTermWeylLawLean.R9Ivrii.FinitePencil

/-! ## Descent along a joint field algebraic in both orders -/

public section
noncomputable section
open MvPowerSeries Set
namespace Ivrii.Formal

variable {L : Type} [Field L] {K B H : Subfield L} {T : IntermediateField K L}
    {σ : T →ₐ[K] AlgebraicClosure L}

theorem preimage_bound [FiniteDimensional K T] (hbt : B ≤ T.toSubfield)
    (hbk : ∀ z ∈ K, IsAlgebraic B z)
    (hf : B ≤ preimageField H σ) : ∀ z ∈ B, IsAlgebraic H z := by
  have hk : K ≤ preimageField H σ := by
    intro z hz
    have hzt : z ∈ T := T.algebraMap_mem ⟨_,hz⟩
    exact preimage_relative (x := ⟨z,hzt⟩) hf (hbk _ hz)
  intro z hz
  exact algebraic_below_closure (K := H) (E := K)
    (fun _ hx => preimage_descend hk hx) (algebraic_in_field (E := T) (hbt hz))

end Ivrii.Formal
