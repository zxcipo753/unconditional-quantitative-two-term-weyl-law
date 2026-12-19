module
public import TwoTermWeylLawLean.R9Ivrii.RayImage
public import TwoTermWeylLawLean.R9Ivrii.ChosenContact
public import TwoTermWeylLawLean.R9Ivrii.InitialArc

/-! ## A common ambient field for the extended marked path and the series ring -/

@[expose] public section
noncomputable section
open PowerSeries
namespace Ivrii.Formal.NullArc

variable {K L T : Type} [Field K] [Field L] [Field T] [Algebra ℝ K] [Algebra ℝ L]
    [Algebra (PowerSeries K) T] {E D : Subfield L} {f : E →+* T} {g : D →+* T}

structure OverReals (K : Type) [Field K] [Algebra ℝ K] [Algebra (PowerSeries K) T]
    (f : E →+* T) : Prop where
  mem : ∀ r, algebraMap ℝ L r ∈ E
  eq : ∀ r, f ⟨_,mem r⟩ = algebraMap (PowerSeries K) T (algebraMap ℝ (PowerSeries K) r)

theorem OverReals.extend (h : OverReals K f) (he : Extends f g) : OverReals K g :=
  ⟨fun r => he.le (h.mem r),fun r => (he.eq _ (h.mem r)).trans (h.eq r)⟩

variable [IsFractionRing (PowerSeries K) T] [IsAlgClosed K]

theorem OverReals.display (h : OverReals K f) :
    ∃ (M : Type) (_ : Field M) (_ : Algebra (PowerSeries K) M) (_ : Algebra ℝ M)
      (_ : IsScalarTower ℝ (PowerSeries K) M) (_ : Origin K M)
      (ψ : L →ₐ[ℝ] M) (j : T →+* M), Displays K f ψ.toRingHom j := by
  let k := algebraMap (PowerSeries K) T
  have hk : Function.Injective k := IsFractionRing.injective _ _
  let _ : Algebra ℝ T := (k.comp (algebraMap ℝ (PowerSeries K))).toAlgebra
  let _ : CharZero T := charZero_of_injective_algebraMap (algebraMap ℝ T).injective
  obtain ⟨M,hm,_,j,ψ,he⟩ := extend_embedding (L := L) f
  let _ : Algebra (PowerSeries K) M := (j.comp k).toAlgebra
  let _ : Algebra ℝ M := ((j.comp k).comp (algebraMap ℝ (PowerSeries K))).toAlgebra
  let _ : IsScalarTower ℝ (PowerSeries K) M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hi : Function.Injective (algebraMap (PowerSeries K) M) := j.injective.comp hk
  obtain ⟨o⟩ := Origin.exists_origin (K := K) hi
  let φ : L →ₐ[ℝ] M := { ψ with
    commutes' := fun r => (he ⟨_,h.mem r⟩).trans (congrArg j (h.eq r)) }
  exact ⟨M,hm,inferInstance,inferInstance,inferInstance,o,φ,j,fun x hx => he ⟨x,hx⟩,fun _ => rfl⟩

end Ivrii.Formal.NullArc
