module
public import TwoTermWeylLawLean.R9Ivrii.ArcPath
public import TwoTermWeylLawLean.R9Ivrii.GenericEmbedding

/-! ## Adding a free infinitesimal to independent constants -/

public section
noncomputable section
open PowerSeries Set
namespace Ivrii.Formal.NullArc

variable {K : Type} [Field K] {I : Type}

theorem variable_free (c : K) : Transcendental K (C c + X : PowerSeries K) := by
  have hx : Transcendental K (X : PowerSeries K) := by
    apply transcendental_iff_injective.mpr
    intro p q he
    rw [Polynomial.aeval_def,Polynomial.aeval_def,algebraMap_eq,
      Polynomial.eval₂_C_X_eq_coe,Polynomial.eval₂_C_X_eq_coe] at he
    exact Polynomial.coe_injective K he
  intro h
  apply hx
  have hs := h.sub (isAlgebraic_algebraMap (A := PowerSeries K) c)
  rwa [algebraMap_eq,add_sub_cancel_left] at hs

variable {F : Type} [Field F] [Algebra F K]

theorem variable_over_constants (v : I → K) (c : K) :
    Transcendental (Algebra.adjoin F (range (C ∘ v))) (C c + X) := by
  let f : K →ₐ[F] PowerSeries K := { C with commutes' := fun _ => PowerSeries.algebraMap_apply.symm }
  let A := Algebra.adjoin F (range (C ∘ v))
  have ha : A ≤ f.range := Algebra.adjoin_le (range_subset_iff.mpr fun i => ⟨v i,rfl⟩)
  let g : A →+* K := constantCoeff.comp (algebraMap A (PowerSeries K))
  have he (z : A) : C (g z) = (z : PowerSeries K) := by
    obtain ⟨w,hw⟩ := ha z.2
    change C (constantCoeff (z : PowerSeries K)) = _
    rw [← hw]
    exact congrArg C (constantCoeff_C w)
  let _ : Algebra A K := g.toAlgebra
  let _ : IsScalarTower A K (PowerSeries K) :=
    IsScalarTower.of_algebraMap_eq (fun z => (he z).symm)
  have hg : Function.Injective (algebraMap A K) :=
    fun x y hxy => Subtype.ext ((he x).symm.trans ((congrArg C hxy).trans (he y)))
  change Transcendental A (C c + X)
  exact Transcendental.restrictScalars (R := A) (S := K) hg (variable_free c)

theorem independent_variable {v : I → K} (h : AlgebraicIndependent F v) (c : K) :
    AlgebraicIndependent F (Sum.elim (fun _ : Unit => C c + X) (C ∘ v)) := by
  let f : K →ₐ[F] PowerSeries K := { C with commutes' := fun _ => PowerSeries.algebraMap_apply.symm }
  apply AlgebraicIndependent.sumElim_iff.mpr
  constructor
  · exact h.map' (f := f) f.injective
  · exact (algebraicIndependent_unique_type_iff (ι := Unit)).mpr (variable_over_constants (F := F) v c)

end Ivrii.Formal.NullArc
