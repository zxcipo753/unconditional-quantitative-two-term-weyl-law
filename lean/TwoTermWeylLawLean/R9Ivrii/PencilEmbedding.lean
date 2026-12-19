module
public import TwoTermWeylLawLean.R9Ivrii.GenericPencil

/-! ## Embedding the phase field with an entire subfield held constant -/

public section
noncomputable section
open PowerSeries
namespace Ivrii.Formal.NullArc

variable {K L I : Type} [Field K] [Field L] [Algebra ℝ L] [Algebra ℝ K]
    {E : Subfield L} {s : I → L} {a : I → PowerSeries K}

theorem pencil_embedding [IsAlgClosed K] (j : L →ₐ[ℝ] K)
    (hr : ∀ r, algebraMap ℝ L r ∈ E) (hs : AlgebraicIndependent E s)
    (ha : let _ : Algebra E K := (j.toRingHom.comp (algebraMap E L)).toAlgebra
          AlgebraicIndependent E a) :
    ∃ (M : Type) (_ : Field M) (_ : Algebra (PowerSeries K) M) (_ : Algebra ℝ M)
      (_ : IsScalarTower ℝ (PowerSeries K) M) (_ : Origin K M) (φ : L →ₐ[ℝ] M),
      (∀ y ∈ E, φ y = constantMap M (j y)) ∧
        ∀ i, φ (s i) = algebraMap (PowerSeries K) M (a i) := by
  let _ : Algebra E K := (j.toRingHom.comp (algebraMap E L)).toAlgebra
  let T := FractionRing (PowerSeries K)
  let g := IsScalarTower.toAlgHom E (PowerSeries K) T
  have hg : Function.Injective g := IsFractionRing.injective _ _
  let _ : CharZero T := charZero_of_injective_algebraMap (algebraMap ℝ T).injective
  obtain ⟨M,hm,_,ι,ψ,he,hj⟩ := align_fields hs (ha.map' hg)
  let k := ι.comp g.toRingHom
  let _ : Algebra (PowerSeries K) M := k.toAlgebra
  let _ : Algebra ℝ M := (k.comp (algebraMap ℝ (PowerSeries K))).toAlgebra
  let _ : IsScalarTower ℝ (PowerSeries K) M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hi : Function.Injective (algebraMap (PowerSeries K) M) := ι.injective.comp hg
  obtain ⟨o⟩ := Origin.exists_origin (K := K) hi
  have hy (y : L) (h : y ∈ E) : ψ y = constantMap M (j y) := by
    let z : E := ⟨y,h⟩
    have h0 := (he z).trans (congrArg ι (g.commutes z).symm)
    rw [PowerSeries.algebraMap_apply] at h0
    exact h0
  let φ : L →ₐ[ℝ] M := { ψ with
    commutes' := fun r => (hy _ (hr r)).trans (by rw [j.commutes,constant_real]) }
  exact ⟨M,hm,inferInstance,inferInstance,inferInstance,o,φ,hy,hj⟩

end Ivrii.Formal.NullArc
