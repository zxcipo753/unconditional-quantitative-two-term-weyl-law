module
public import TwoTermWeylLawLean.R9Ivrii.GenericFold

/-! ## Substitution of independent coordinates in a rational function field -/

public section
noncomputable section
open Set MvPolynomial
namespace Ivrii.Formal

variable {K L M I : Type} [Field K] [Field L] [Field M]

theorem rational_rename [Algebra K L] [Algebra K M] {x : I → L} {y : I → M}
    (hx : AlgebraicIndependent K x) (hy : AlgebraicIndependent K y) :
    ∃ f : IntermediateField.adjoin K (range x) →ₐ[K] M, ∀ i, f
      ⟨x i,IntermediateField.subset_adjoin K (range x) (mem_range_self i)⟩ = y i := by
  let E := IntermediateField.adjoin K (range y)
  let f := E.val.comp (hx.aevalEquivField.symm.trans hy.aevalEquivField).toAlgHom
  refine ⟨f,fun i => ?_⟩
  let v := algebraMap (MvPolynomial I K) (FractionRing (MvPolynomial I K)) (X i)
  have he : (⟨x i,IntermediateField.subset_adjoin K (range x) (mem_range_self i)⟩ :
      IntermediateField.adjoin K (range x)) = hx.aevalEquivField v := by
    apply Subtype.ext
    exact ((hx.aevalEquivField_algebraMap_apply_coe _).trans (aeval_X _ _)).symm
  rw [he]
  change (hy.aevalEquivField (hx.aevalEquivField.symm (hx.aevalEquivField v)) : M) = y i
  rw [AlgEquiv.symm_apply_apply]
  exact (hy.aevalEquivField_algebraMap_apply_coe _).trans (aeval_X _ _)

theorem pair_independence [Algebra K L] {a b : L} (ha : Transcendental K a)
    (hb : Transcendental (IntermediateField.adjoin K ({a} : Set L)).toSubfield b) :
    AlgebraicIndependent K (Sum.elim (fun _ : Unit => b) (fun _ : Unit => a)) := by
  rw [AlgebraicIndependent.sumElim_iff,algebraicIndependent_unique_type_iff,
    algebraicIndependent_unique_type_iff,range_const]
  exact ⟨ha,fun h => hb (algebraic_adjoin_iff.mp h)⟩

theorem lift_algebraic_parameters [Algebra K L] [Algebra K M] [IsAlgClosed M]
    {x : I → L} {y : I → M} (hx : IsTranscendenceBasis K x)
    (hy : AlgebraicIndependent K y) :
    ∃ f : L →ₐ[K] M, ∀ i, f (x i) = y i := by
  let E := IntermediateField.adjoin K (range x)
  obtain ⟨g,hg⟩ := rational_rename hx.1 hy
  let _ : Algebra E M := g.toRingHom.toAlgebra
  let _ : Algebra.IsAlgebraic E L := hx.isAlgebraic_field
  let h : L →ₐ[E] M := IsAlgClosed.lift
  have he (r : E) : h (r : L) = g r := h.commutes r
  let f : L →ₐ[K] M := { h.toRingHom with
    commutes' := fun r => (he (algebraMap K E r)).trans (g.commutes r) }
  exact ⟨f,fun i => (he ⟨x i,IntermediateField.subset_adjoin _ _ (mem_range_self i)⟩).trans
    (hg i)⟩

end Ivrii.Formal
