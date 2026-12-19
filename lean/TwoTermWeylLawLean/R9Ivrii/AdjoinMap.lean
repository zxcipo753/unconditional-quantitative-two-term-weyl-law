module
public import TwoTermWeylLawLean.R9Ivrii.ConstantTransfer
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-! ## Extending a substitution with the same polynomial relations to a field -/

public section
noncomputable section
open Set MvPolynomial
open scoped IntermediateField.algebraAdjoinAdjoin
namespace Ivrii.Formal

variable {L M K : Type} [Field L] [Field M] [Field K] [Algebra K L] [Algebra K M]

theorem map_adjoin {s : Set L} {v : s → M}
    (hp : ∀ p : MvPolynomial s K, aeval (Subtype.val : s → L) p = 0 ↔ aeval v p = 0) :
    ∃ f : IntermediateField.adjoin K s →+* M,
      (∀ r : K, f (algebraMap K _ r) = algebraMap K M r) ∧
      ∀ z : s, f ⟨z,IntermediateField.subset_adjoin K s z.2⟩ = v z := by
  let A := Algebra.adjoin K s
  let B := IntermediateField.adjoin K s
  let q := aeval (Subtype.val : s → L) (R := K)
  let σ : MvPolynomial s K →ₐ[K] A := q.codRestrict A (by
    intro p
    unfold A
    rw [Algebra.adjoin_eq_range]
    exact ⟨p,rfl⟩)
  have hs : Function.Surjective σ := by
    intro z
    have hz : (z : L) ∈ Algebra.adjoin K s := z.2
    rw [Algebra.adjoin_eq_range] at hz
    obtain ⟨p,hp'⟩ := hz
    exact ⟨p,Subtype.ext hp'⟩
  have he (p) : σ p = 0 ↔ aeval v p = 0 := by
    rw [← hp p]
    exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  have hk : RingHom.ker σ.toRingHom ≤ RingHom.ker (aeval v : MvPolynomial s K →ₐ[K] M).toRingHom :=
    fun p h => (he p).mp h
  let τ := AlgHom.liftOfSurjective σ hs (aeval v) hk
  have ht (p) : τ (σ p) = aeval v p := AlgHom.liftOfSurjective_apply _ _ _ _ _
  have hi : Function.Injective τ.toRingHom := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨p,rfl⟩ := hs z
    exact (he p).mpr ((ht p).symm.trans hz)
  let f : B →+* M := IsFractionRing.lift hi
  have hf (z : A) : f (algebraMap A B z) = τ z := IsFractionRing.lift_algebraMap hi _
  refine ⟨f,fun r => (hf (algebraMap K A r)).trans (τ.commutes r),fun z => ?_⟩
  have hz : algebraMap A B (σ (X z)) = ⟨z,IntermediateField.subset_adjoin K s z.2⟩ :=
    Subtype.ext (aeval_X (Subtype.val : s → L) z)
  exact (congrArg f hz.symm).trans ((hf _).trans ((ht _).trans (aeval_X _ _)))

end Ivrii.Formal
