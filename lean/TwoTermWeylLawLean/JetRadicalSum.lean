module

public import TwoTermWeylLawLean.JetInfinitePath

@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace ContDiff Topology

namespace Weyl.Jet.Infinite

variable {ι E : Type} [Fintype ι] [_root_.Field E] [CharZero E]

/-- If the sum of a family of square roots is fixed, any conjugation
reversing some of their signs would force a zero subsum. -/
theorem signs_fixed (x y : ι → E) (hs : ∑ i, y i = ∑ i, x i)
    (hsq : ∀ i, y i ^ 2 = x i ^ 2)
    (hn : ∀ I : Finset ι, I.Nonempty → ∑ i ∈ I, x i ≠ 0) : ∀ i, y i = x i := by
  classical
  let I := Finset.univ.filter fun i => y i ≠ x i
  have he : ∑ i ∈ I, x i = 0 := by
    apply mul_left_cancel₀ (two_ne_zero : (2:E) ≠ 0)
    rw [mul_zero,Finset.mul_sum]
    refine Eq.trans ?_ (sub_eq_zero.mpr hs.symm)
    rw [← Finset.sum_sub_distrib]
    unfold I
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    split
    next h => rw [(sq_eq_sq_iff_eq_or_eq_neg.mp (hsq i)).resolve_left h]; ring
    next h => rw [not_ne_iff.mp h,sub_self]
  intro i
  by_contra hi
  exact hn I ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩ he

/-- A family of radicals with no vanishing nonempty subsum is recovered
from their squares and their total in any characteristic-zero field. -/
theorem radicals_in_base (F : Subfield E) (x : ι → E)
    (hs : ∑ i, x i ∈ F) (hsq : ∀ i, x i ^ 2 ∈ F)
    (hn : ∀ I : Finset ι, I.Nonempty → ∑ i ∈ I, x i ≠ 0) :
    ∀ i, x i ∈ F := by
  let L := AlgebraicClosure E
  let j : E →ₐ[F] L := IsScalarTower.toAlgHom F E L
  let B := algebraicClosure F L
  have hmem (i) : j (x i) ∈ B := by
    apply mem_algebraicClosure_iff'.mpr
    apply IsIntegral.of_pow (by decide : 0 < 2)
    rw [← map_pow,show x i ^ 2 = algebraMap F E (⟨_,hsq i⟩ : F) from rfl,j.commutes]
    exact isIntegral_algebraMap
  let z := fun i => (⟨_,hmem i⟩ : B)
  have hsum : ∑ i, z i = algebraMap F B (⟨_,hs⟩ : F) := by
    apply B.val.injective
    rw [map_sum]
    change ∑ i, j (x i) = B.val (algebraMap F B (⟨_,hs⟩ : F))
    rw [B.val.commutes,← j.commutes,← map_sum]
    rfl
  have hsq' (i) : z i ^ 2 = algebraMap F B (⟨_,hsq i⟩ : F) := by
    apply B.val.injective
    rw [map_pow]
    change j (x i) ^ 2 = B.val (algebraMap F B (⟨_,hsq i⟩ : F))
    rw [B.val.commutes,← j.commutes,← map_pow]
    rfl
  have hn' (I : Finset ι) (hi : I.Nonempty) : ∑ i ∈ I, z i ≠ 0 := by
    intro he
    apply hn I hi
    apply j.injective
    rw [map_sum,map_zero]
    have hh := congrArg B.val he
    rw [map_sum,map_zero] at hh
    exact hh
  have fixed (σ : B ≃ₐ[F] B) : ∀ i, σ (z i) = z i := by
    apply signs_fixed z _ _ _ hn'
    · rw [← map_sum,hsum,σ.commutes]
    · intro i
      rw [← map_pow,hsq',σ.commutes]
  intro i
  obtain ⟨a,ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ↥F) (z i)).mpr
    (fun σ => fixed σ i)
  have he : a.val = x i := by
    apply j.injective
    have h := congrArg B.val ha
    rw [B.val.commutes,← j.commutes] at h
    exact h
  exact he ▸ a.property

end Weyl.Jet.Infinite
