module
public import TwoTermWeylLawLean.R9Ivrii.ExtensionDerivation

/-! ## Commuting extensions and transport through an algebraic embedding -/

public section
noncomputable section
open MvPowerSeries Set
namespace Ivrii.Formal

variable {L I : Type} [Field L] {D : I → Derivation ℤ L L}
    {K : Subfield L} {T : IntermediateField K L}
    (M : Type) [Field M] [Algebra L M]

theorem commuting_extension [Algebra.IsSeparable L M] (hd : CommuteFamily D D) :
    ∃ W : I → Derivation ℤ M M,
      (∀ i x, W i (algebraMap L M x) = algebraMap L M (D i x)) ∧ CommuteFamily W W := by
  choose W hW using fun i => extend_derivation M (D i)
  refine ⟨W,hW,fun i j z => ?_⟩
  let B : Derivation ℤ M M := Derivation.mk'
    (((W i).toLinearMap.comp (W j).toLinearMap) - ((W j).toLinearMap.comp (W i).toLinearMap))
    (fun x y => commutator_product (W i) (W j) x y)
  have hb : ∀ x, B (algebraMap L M x) = 0 := by
    intro x
    change W i (W j (algebraMap L M x)) - W j (W i (algebraMap L M x)) = 0
    rw [hW,hW,hW,hW,hd,sub_self]
  exact sub_eq_zero.mp (extend_zero M B hb z)

theorem restrict_derivation (d : Derivation ℤ L L) (h : ∀ x ∈ K, d x ∈ K) :
    ∃ δ : Derivation ℤ K K, ∀ x : K, (δ x : L) = d x := by
  let f : K →ₗ[ℤ] L := d.toLinearMap.comp K.subtype.toAddMonoidHom.toIntLinearMap
  let g : K →ₗ[ℤ] K := f.codRestrict K.toAddSubgroup.toIntSubmodule fun x => h _ x.2
  exact ⟨Derivation.mk' g (fun x y => Subtype.ext (d.leibniz x.val y.val)),fun _ => rfl⟩

variable [CharZero L] [FiniteDimensional K T]

theorem embedding_derivative (h : DiffClosed D K) (i : I)
    {e : Derivation ℤ (AlgebraicClosure L) (AlgebraicClosure L)}
    (he : ∀ x, e (algebraMap L (AlgebraicClosure L) x) =
      algebraMap L (AlgebraicClosure L) (D i x))
    (σ : T →ₐ[K] AlgebraicClosure L) (z : T) :
    ∃ w : T, (w : L) = D i z.val ∧ σ w = e (σ z) := by
  obtain ⟨δ,hδ⟩ := restrict_derivation (D i) (h i)
  let _ : Differential K := ⟨δ⟩
  let _ : Differential L := ⟨D i⟩
  let _ : Differential (AlgebraicClosure L) := ⟨e⟩
  let _ : DifferentialAlgebra K L := ⟨fun x => (hδ x).symm⟩
  let _ : DifferentialAlgebra K (AlgebraicClosure L) := ⟨fun x =>
    (he x.val).trans (congrArg (algebraMap L (AlgebraicClosure L)) (hδ x).symm)⟩
  have hs := Algebra.IsSeparable.isSeparable K z
  exact ⟨Differential.deriv z,Differential.algHom_deriv T.val T.val.injective z hs,
    Differential.algHom_deriv σ σ.injective z hs⟩

end Ivrii.Formal
