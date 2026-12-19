module
public import TwoTermWeylLawLean.R9Ivrii.PerturbedRay
public import TwoTermWeylLawLean.R9Ivrii.ArcSquare

/-! ## Gluing arbitrary fields along an identified family of independent parameters -/

public section
noncomputable section
open Set
namespace Ivrii.Formal.NullArc

variable {F L T I : Type} [Field F] [Field L] [Field T] [CharZero T]

theorem extend_embedding [Algebra F L] (j : F →+* T) :
    ∃ (M : Type) (_ : Field M) (_ : CharZero M) (ι : T →+* M) (ψ : L →+* M),
      ∀ r : F, ψ (algebraMap F L r) = ι (j r) := by
  obtain ⟨S,hS⟩ := exists_isTranscendenceBasis F L
  obtain ⟨M,hm,hc,ha,ι,v,hv⟩ := ambient_extension T S
  let _ : Algebra F M := (ι.comp j).toAlgebra
  have hle : (ι.comp j).fieldRange ≤ ι.fieldRange := by
    intro x hx
    obtain ⟨r,rfl⟩ := RingHom.mem_fieldRange.mp hx
    exact RingHom.mem_fieldRange.mpr ⟨j r,rfl⟩
  have hi : AlgebraicIndependent F v := independent_along (ι.comp j)
    ((monomial_independence _ _).mpr (subfield_independent hle
      ((monomial_independence _ _).mp hv)))
  obtain ⟨ψ,_⟩ := lift_algebraic_parameters hS hi
  exact ⟨M,hm,hc,ι,ψ.toRingHom,fun r => ψ.commutes r⟩

theorem align_fields [Algebra F L] [Algebra F T] {x : I → L} {y : I → T}
    (hx : AlgebraicIndependent F x) (hy : AlgebraicIndependent F y) :
    ∃ (M : Type) (_ : Field M) (_ : CharZero M) (ι : T →+* M) (ψ : L →+* M),
      (∀ r : F, ψ (algebraMap F L r) = ι (algebraMap F T r)) ∧
      ∀ i, ψ (x i) = ι (y i) := by
  obtain ⟨f,hf⟩ := rational_rename hx hy
  let E := IntermediateField.adjoin F (range x)
  obtain ⟨M,hm,hc,ι,ψ,he⟩ := extend_embedding (L := L) f.toRingHom
  refine ⟨M,hm,hc,ι,ψ,fun r => ?_,fun i => ?_⟩
  · exact (he (algebraMap F E r)).trans (congrArg ι (f.commutes r))
  · exact (he ⟨x i,IntermediateField.subset_adjoin F _ (mem_range_self i)⟩).trans
      (congrArg ι (hf i))

end Ivrii.Formal.NullArc
