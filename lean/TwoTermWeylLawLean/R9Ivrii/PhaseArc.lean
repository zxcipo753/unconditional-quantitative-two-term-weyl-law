module
public import TwoTermWeylLawLean.R9Ivrii.ArcAmalgamation

/-! ## Embedding the actual formal phase ring along a prescribed free arc -/

public section
noncomputable section
open PowerSeries
namespace Ivrii.Formal.NullArc

variable {K : Type} [Field K] [Algebra ℝ K] {n : ℕ}
    {c : Vars n → R n} {v : Vars n → PowerSeries K}

theorem phase_arc [IsAlgClosed K] (hc : AlgebraicIndependent ℝ c)
    (hv : AlgebraicIndependent ℝ v) :
    ∃ (M : Type) (_ : Field M) (_ : Algebra (PowerSeries K) M) (_ : Algebra ℝ M)
      (_ : IsScalarTower ℝ (PowerSeries K) M) (_ : Origin K M) (φ : R n →ₐ[ℝ] M),
      Function.Injective φ ∧ ∀ j, φ (c j) = algebraMap (PowerSeries K) M (v j) := by
  let L := FractionRing (R n)
  let T := FractionRing (PowerSeries K)
  let f := IsScalarTower.toAlgHom ℝ (R n) L
  let g := IsScalarTower.toAlgHom ℝ (PowerSeries K) T
  have hf : Function.Injective f := IsFractionRing.injective _ _
  have hg : Function.Injective g := IsFractionRing.injective _ _
  let _ : CharZero T := charZero_of_injective_algebraMap (algebraMap ℝ T).injective
  obtain ⟨M,hm,_,ι,ψ,he,hj⟩ := align_fields (hc.map' hf) (hv.map' hg)
  let k := ι.comp g.toRingHom
  let _ : Algebra (PowerSeries K) M := k.toAlgebra
  let _ : Algebra ℝ M := (k.comp (algebraMap ℝ (PowerSeries K))).toAlgebra
  let _ : IsScalarTower ℝ (PowerSeries K) M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hi : Function.Injective (algebraMap (PowerSeries K) M) := ι.injective.comp hg
  obtain ⟨o⟩ := Origin.exists_origin (K := K) hi
  let φ : R n →ₐ[ℝ] M := { ψ.comp f.toRingHom with
    commutes' := fun r => (congrArg ψ (f.commutes r)).trans
      ((he r).trans (congrArg ι (g.commutes r).symm)) }
  exact ⟨M,hm,inferInstance,inferInstance,inferInstance,o,φ,ψ.injective.comp hf,hj⟩

end Ivrii.Formal.NullArc
