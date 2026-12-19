module
public import TwoTermWeylLawLean.R9Ivrii.AlgebraicDerivative

/-! ## Preimages of the relative algebraic closure under a conjugation -/

@[expose] public section
noncomputable section
open MvPowerSeries Set
namespace Ivrii.Formal

variable {L : Type} [Field L] {K F H : Subfield L} {T : IntermediateField K L}
    {σ : T →ₐ[K] AlgebraicClosure L}

def preimageField (H : Subfield L) (σ : T →ₐ[K] AlgebraicClosure L) : Subfield L :=
  (((algebraicClosure H (AlgebraicClosure L)).toSubfield).comap σ.toRingHom).map T.val.toRingHom

theorem preimage_iff {x : T} :
    (x : L) ∈ preimageField H σ ↔ IsAlgebraic H (σ x) := by
  constructor
  · intro h
    obtain ⟨z,hz,he⟩ := Subfield.mem_map.mp h
    obtain rfl : z = x := T.val.injective he
    exact mem_algebraicClosure_iff.mp (Subfield.mem_comap.mp hz)
  · intro h
    exact Subfield.mem_map.mpr ⟨x,Subfield.mem_comap.mpr
      (mem_algebraicClosure_iff.mpr h),rfl⟩

theorem preimage_base (hf : F ≤ K) (hh : F ≤ H) : F ≤ preimageField H σ := by
  intro z hz
  let x : K := ⟨z,hf hz⟩
  change ((algebraMap K T x : T) : L) ∈ preimageField H σ
  rw [preimage_iff,σ.commutes]
  exact isAlgebraic_algebraMap (A := AlgebraicClosure L) (⟨_,hh hz⟩ : H)

theorem preimage_descend (h : K ≤ preimageField H σ) {x : L} (hx : x ∈ K) :
    IsAlgebraic H x := by
  let z := (⟨x,hx⟩ : K)
  have hs := (preimage_iff (H := H) (σ := σ) (x := algebraMap K T z)).mp (h hx)
  rw [σ.commutes] at hs
  exact (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom H L (AlgebraicClosure L))
    (IsScalarTower.toAlgHom H L (AlgebraicClosure L)).injective).mp hs

theorem preimage_relative {x : T} (hf : F ≤ preimageField H σ)
    (hx : IsAlgebraic F (x : L)) : (x : L) ∈ preimageField H σ := by
  let C := algebraicClosure H (AlgebraicClosure L)
  have hft : F ≤ T.toSubfield := by
    intro z hz
    obtain ⟨u,_,hu⟩ := Subfield.mem_map.mp (hf hz)
    exact hu ▸ u.2
  let j : F →+* T := Subfield.inclusion hft
  let _ : Algebra F T := j.toAlgebra
  let f : T →ₐ[F] L := { T.val.toRingHom with commutes' := fun _ => rfl }
  have ha := (isAlgebraic_algHom_iff f f.injective (a := x)).mp hx
  let g : F →+* C := (σ.toRingHom.comp j).codRestrict C.toSubfield (fun r =>
    mem_algebraicClosure_iff.mpr ((preimage_iff (x := j r)).mp (hf r.2)))
  have ht : IsAlgebraic C (σ x) :=
    IsAlgebraic.ringHom_of_comp_eq g σ.toRingHom ha g.injective rfl
  exact preimage_iff.mpr (ht.restrictScalars H)

end Ivrii.Formal
