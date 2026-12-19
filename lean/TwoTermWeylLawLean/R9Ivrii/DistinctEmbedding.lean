module
public import TwoTermWeylLawLean.R9Ivrii.ShortestSuffix
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! ## Galois embeddings moving a nonrational algebraic height -/

public section
noncomputable section
open MvPowerSeries Set
namespace Ivrii.Formal

variable {L : Type} [Field L] {K F E : Subfield L} {T : IntermediateField K L}

theorem distinct_embedding [CharZero L] [Algebra.IsAlgebraic K T] (y : T)
    (hne : (y : L) ∉ K) :
    ∃ σ : T →ₐ[K] AlgebraicClosure L, σ y ≠ algebraMap L (AlgebraicClosure L) (y : L) := by
  let W := AlgebraicClosure L
  let D := algebraicClosure K W
  let f : T →ₐ[K] W := (IsScalarTower.toAlgHom K L W).comp T.val
  let j : T →ₐ[K] D := f.codRestrict D.toSubalgebra fun x => mem_algebraicClosure_iff.mpr
    ((Algebra.IsAlgebraic.isAlgebraic x).algHom f)
  have hv : j y ∉ (⊥ : IntermediateField K D) := by
    intro hy
    obtain ⟨r,hr⟩ := IntermediateField.mem_bot.mp hy
    have he : (r : L) = (y : L) := (algebraMap L W).injective (congrArg D.val hr)
    exact hne (he ▸ r.2)
  rw [InfiniteGalois.mem_bot_iff_fixed] at hv
  push Not at hv
  obtain ⟨g,hg⟩ := hv
  exact ⟨D.val.comp (g.toAlgHom.comp j),fun he => hg (D.val.injective he)⟩

theorem algebraic_conjugate {z : AlgebraicClosure L}
    (h : ∀ x ∈ K, IsAlgebraic F x) (hz : IsAlgebraic K z) :
    IsAlgebraic F z := by
  let B := (algebraicClosure F L).toSubfield
  have hfb : F ≤ B := fun _ hx => (algebraicClosure F L).algebraMap_mem ⟨_,hx⟩
  have hkb : K ≤ B := fun _ hx => mem_algebraicClosure_iff.mpr (h _ hx)
  let _ : Algebra K B := (Subfield.inclusion hkb).toAlgebra
  let htw : IsScalarTower K B (AlgebraicClosure L) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hb : IsAlgebraic B z := @IsAlgebraic.tower_top K B (AlgebraicClosure L) _ _ _ _ _ _ htw z hz
  let _ : Algebra F B := (Subfield.inclusion hfb).toAlgebra
  let htw' : IsScalarTower F B (AlgebraicClosure L) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let _ : IsScalarTower F B L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let _ : Algebra.IsAlgebraic F B := by
    constructor
    intro x
    exact (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom F B L)
      (IsScalarTower.toAlgHom F B L).injective).mp (mem_algebraicClosure_iff.mp x.2)
  exact @IsAlgebraic.restrictScalars F B (AlgebraicClosure L) _ _ _ _ _ _ htw' _ _ z hb

end Ivrii.Formal
