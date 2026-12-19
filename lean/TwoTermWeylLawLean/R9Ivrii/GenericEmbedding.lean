module
public import TwoTermWeylLawLean.R9Ivrii.RationalRename

/-! ## Independent residue parameters over the whole ambient field -/

public section
noncomputable section
open Set MvPolynomial
namespace Ivrii.Formal

variable {K L M I : Type} [Field K] [Field L] [Field M]

theorem independent_fieldRange [Algebra K L] {v : I → L}
    (h : AlgebraicIndependent K v) :
    AlgebraicIndependent (algebraMap K L).fieldRange v := by
  let F := (algebraMap K L).fieldRange
  let f : K → F := fun x => ⟨_,RingHom.mem_fieldRange.mpr ⟨x,rfl⟩⟩
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨z,hz⟩ := RingHom.mem_fieldRange.mp y.2
    exact ⟨z,Subtype.ext hz⟩
  apply (monomial_independence F v).mpr
  exact ((monomial_independence K v).mp h).map_of_surjective_injective
    f (AddMonoidHom.id L) hs (fun _ hx => hx) (fun x y => Algebra.smul_def x y)

theorem independent_along (j : K →+* L) {v : I → L} (h : AlgebraicIndependent j.fieldRange v) :
    let _ := j.toAlgebra
    AlgebraicIndependent K v := by
  let _ := j.toAlgebra
  let f : K →+* j.fieldRange := j.codRestrict j.fieldRange
    (fun x => RingHom.mem_fieldRange.mpr ⟨x,rfl⟩)
  let _ : Algebra K j.fieldRange := f.toAlgebra
  let _ : IsScalarTower K j.fieldRange L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact h.restrictScalars f.injective

theorem ambient_extension (L I : Type) [Field L] [CharZero L] :
    ∃ (M : Type) (_ : Field M) (_ : CharZero M) (_ : IsAlgClosed M)
      (ι : L →+* M) (u : I → M), AlgebraicIndependent ι.fieldRange u := by
  let R := MvPolynomial I L
  let F := FractionRing R
  let M := AlgebraicClosure F
  let _ : Algebra L F := ((algebraMap R F).comp (algebraMap L R)).toAlgebra
  let _ : Algebra L M := ((algebraMap F M).comp (algebraMap L F)).toAlgebra
  let f : R →ₐ[L] F := { algebraMap R F with commutes' := fun _ => rfl }
  let g : F →ₐ[L] M := { algebraMap F M with commutes' := fun _ => rfl }
  let _ : CharZero M := charZero_of_injective_algebraMap (algebraMap L M).injective
  have hf : Function.Injective f := IsFractionRing.injective _ _
  have hu := ((algebraicIndependent_X I L).map' hf).map' g.injective
  exact ⟨M,inferInstance,inferInstance,inferInstance,algebraMap L M,_,independent_fieldRange hu⟩

theorem free_embedding [CharZero L] {F E : Subfield L} (hle : F ≤ E) (j : F →+* L) :
    ∃ (M : Type) (_ : Field M) (_ : CharZero M) (ι : L →+* M) (ψ : E →+* M)
      (S : Set E), (∀ r : F, ψ (Subfield.inclusion hle r) = ι (j r)) ∧
      AlgebraicIndependent ι.fieldRange (fun i : S => ψ i.val) ∧
      let _ := (Subfield.inclusion hle).toAlgebra
      Algebra.IsAlgebraic (IntermediateField.adjoin F S) E := by
  let _ : Algebra F E := (Subfield.inclusion hle).toAlgebra
  obtain ⟨S,hS⟩ := exists_isTranscendenceBasis F E
  obtain ⟨M,hm,hc,ha,ι,v,hv⟩ := ambient_extension L S
  let _ : Algebra F M := (ι.comp j).toAlgebra
  have hi : AlgebraicIndependent F v := independent_along (ι.comp j)
    ((monomial_independence _ _).mpr (subfield_independent (show (ι.comp j).fieldRange ≤
      ι.fieldRange by
        intro x hx
        obtain ⟨r,rfl⟩ := RingHom.mem_fieldRange.mp hx
        exact RingHom.mem_fieldRange.mpr ⟨j r,rfl⟩)
      ((monomial_independence _ _).mp hv)))
  obtain ⟨ψ,hψ⟩ := lift_algebraic_parameters hS hi
  refine ⟨M,hm,hc,ι,ψ.toRingHom,S,fun r => ψ.commutes r,?_,?_⟩
  · have he (i : S) : ψ.toRingHom i.val = v i := hψ i
    simp_rw [he]
    exact hv
  · have halg := hS.isAlgebraic_field
    rw [Subtype.range_coe] at halg
    exact halg

end Ivrii.Formal
