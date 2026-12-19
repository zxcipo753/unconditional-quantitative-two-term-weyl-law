module
public import TwoTermWeylLawLean.R9Ivrii.NormalSheet
public import Mathlib.FieldTheory.Normal.Closure

/-! # Intersecting a marked path field with a finite normal extension -/

@[expose] public section
noncomputable section
namespace Ivrii.Formal
open IntermediateField

variable {M : Type} [Field M] [CharZero M] {K H N E T L : Subfield M} {m : ℕ} {δ z : M}

omit [CharZero M] in
theorem FiniteNormal.enlarge [IsAlgClosed M] (h : FiniteNormal K N) (hz : z^2 ∈ K) :
    ∃ T, FiniteNormal K T ∧ N ≤ T ∧ z ∈ T := by
  let _ : Algebra K M := RingHom.toAlgebra K.subtype
  obtain ⟨hk,hf,hn⟩ := h
  let F : IntermediateField K M := subfieldToIF hk
  let D := IntermediateField.adjoin K ({z} : Set M)
  have ha : IsAlgebraic K z :=
    IsAlgebraic.of_pow (n := 2) (by decide) (isAlgebraic_algebraMap (A := M) (⟨_,hz⟩ : K))
  have _ : FiniteDimensional K F := hf
  have _ : FiniteDimensional K D := IntermediateField.adjoin.finiteDimensional ha.isIntegral
  let U := F ⊔ D
  have _ : FiniteDimensional K U := finiteDimensional_sup F D
  let V := IntermediateField.normalClosure K U M
  have _ : IsNormalClosure K U V :=
    Algebra.IsAlgebraic.isNormalClosure_normalClosure (fun _ => IsAlgClosed.splits _)
  have hv : U ≤ V := le_normalClosure U
  have hk' : K ≤ V.toSubfield := fun x hx => V.algebraMap_mem ⟨x,hx⟩
  refine ⟨V.toSubfield,⟨hk',?_,?_⟩,?_,hv ((le_sup_right : D ≤ U) (mem_adjoin_simple_self K z))⟩
  · exact (inferInstance : FiniteDimensional K V)
  · exact (IsNormalClosure.normal (K := U) : Normal K V)
  · exact (show F ≤ V from le_sup_left.trans hv)

end Ivrii.Formal
