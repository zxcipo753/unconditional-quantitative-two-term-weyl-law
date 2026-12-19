module
public import TwoTermWeylLawLean.R9Ivrii.ContactFree
public import Mathlib.LinearAlgebra.Vandermonde

/-! # The marked root, its stabilizer and the sign of the root permutation -/

public section
noncomputable section
namespace Ivrii.Formal
open Polynomial Equiv

variable {M : Type} [Field M] {K : Subfield M} {N : IntermediateField K M}
    [FiniteDimensional K N] [IsGalois K N] {m : ℕ}

theorem sheet_stabilizer (x z : N) :
    (z : M) ∈ insertRoot K (x : M) ↔ ∀ σ : N ≃ₐ[K] N, σ x = x → σ z = z := by
  constructor
  · intro h σ hs
    obtain ⟨p,q,he⟩ := (IntermediateField.mem_adjoin_simple_iff K (α := (x : M)) z.val).mp h
    have hz : z = aeval x p / aeval x q := by
      apply (show Function.Injective (N.val : N →ₐ[K] M) from N.val.injective)
      rw [map_div₀, ← aeval_algHom_apply, ← aeval_algHom_apply]
      exact he
    rw [hz,map_div₀, ← aeval_algHom_apply, ← aeval_algHom_apply, hs]
  · intro h
    have hz : z ∈ IntermediateField.adjoin K ({x} : Set N) := by
      rw [← IsGalois.fixedField_fixingSubgroup (IntermediateField.adjoin K ({x} : Set N)), IntermediateField.mem_fixedField_iff]
      intro σ hσ
      exact h σ ((IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ x
        (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)))
    obtain ⟨p,q,he⟩ := (IntermediateField.mem_adjoin_simple_iff K _).mp hz
    apply (IntermediateField.mem_adjoin_simple_iff K (α := (x : M)) z.val).mpr
    refine ⟨p,q,?_⟩
    change N.val z = aeval (N.val x) p / aeval (N.val x) q
    rw [he,map_div₀,aeval_algHom_apply,aeval_algHom_apply]

omit [FiniteDimensional K N] [IsGalois K N] in
theorem sheet_sign (x : Fin m → N) (σ : N ≃ₐ[K] N) (τ : Perm (Fin m))
    (hs : ∀ i, σ (x i) = x (τ i)) :
    σ (Matrix.vandermonde x).det = (Perm.sign τ : N) * (Matrix.vandermonde x).det := by
  have he : σ.toRingEquiv.toRingHom.mapMatrix (Matrix.vandermonde x) =
      (Matrix.vandermonde x).submatrix τ id := by
    apply Matrix.ext
    intro i j
    change σ (x i ^ j.val) = x (τ i) ^ j.val
    rw [map_pow,hs]
  exact (RingHom.map_det σ.toRingEquiv.toRingHom _).trans
    ((congrArg Matrix.det he).trans (Matrix.det_permute _ _))

theorem sheet_sign_sq (x : Fin m → N) (ρ : (N ≃ₐ[K] N) ≃* Perm (Fin m))
    (hs : ∀ σ i, σ (x i) = x (ρ σ i)) :
    ((Matrix.vandermonde x).det.val : M) ^ 2 ∈ K := by
  have he : (Matrix.vandermonde x).det ^ 2 ∈ (⊥ : IntermediateField K N) := by
    rw [← IsGalois.fixedField_top, IntermediateField.mem_fixedField_iff]
    intro σ _
    rw [map_pow, sheet_sign x σ (ρ σ) (hs σ),mul_pow,← Int.cast_pow,
      ← Units.val_pow_eq_pow_val,Int.units_sq,Units.val_one,Int.cast_one,one_mul]
  obtain ⟨a,ha⟩ := IntermediateField.mem_bot.mp he
  exact (show (a : M) = (Matrix.vandermonde x).det.val ^ 2 from
    congrArg Subtype.val ha) ▸ a.2

theorem symSplit_of_sheet_action (hm : 2 ≤ m) (x : Fin m → N)
    (hx : Function.Injective x) (ρ : (N ≃ₐ[K] N) ≃* Perm (Fin m))
    (hs : ∀ σ i, σ (x i) = x (ρ σ i)) :
    SymSplit K (insertRoot K (x ⟨0,by omega⟩ : M)) N.toSubfield m
      ((Matrix.vandermonde x).det.val ^ 2) := by
  have hn : (Matrix.vandermonde x).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hx
  have hl : K ≤ N.toSubfield := fun y hy => N.algebraMap_mem ⟨y,hy⟩
  refine ⟨hm, le_insertRoot _ _, insertRoot_le hl (x _).2, sheet_sign_sq x ρ hs,
    pow_ne_zero 2 (fun h => hn (Subtype.ext h)), ?_⟩
  change FiniteDimensional K N ∧ IsGalois K N ∧ _
  refine ⟨inferInstance,inferInstance,ρ,x,_,hx,hs,hn,rfl,fun σ => sheet_sign x σ _ (hs σ),?_⟩
  have hf (z : N) (i : Fin m) : z.val ∈ insertRoot K (x i).val ↔
      ∀ σ : N ≃ₐ[K] N, ρ σ i = i → σ z = z := by
    rw [sheet_stabilizer (x i) z]
    simp only [hs, hx.eq_iff]
  exact fun z => hf z _

end Ivrii.Formal
