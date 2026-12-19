module
public import TwoTermWeylLawLean.R9Ivrii.LongFreeBridge

/-! # A sheet orbit reached by automorphisms of order dividing three -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open Equiv IntermediateField
variable {M I : Type} [Field M] [Field I] {m : ℕ}

theorem move_by_triangle (hm : 3 ≤ m) (a b : Fin m) :
    ∃ π : Perm (Fin m), π ^ 3 = 1 ∧ π a = b := by
  by_cases he : a = b
  · exact ⟨1,by simp,he⟩
  obtain ⟨c,hca,hcb⟩ := exists_third hm (i := a) (j := b)
  let π := swap a b * swap b c
  have ha : π a = b := by simp [π,swap_apply_of_ne_of_ne he hca.symm]
  have hb : π b = c := by simp [π,swap_apply_of_ne_of_ne hca hcb]
  have hc : π c = a := by simp [π]
  refine ⟨π,?_,ha⟩
  apply Equiv.ext
  intro j
  change π (π (π j)) = j
  by_cases h : j = a
  · rw [h,ha,hb,hc]
  by_cases h' : j = b
  · rw [h',hb,hc,ha]
  by_cases h'' : j = c
  · rw [h'',hc,ha,hb]
  have hj : π j = j := by
    rw [show π = _ from rfl,Perm.mul_apply,swap_apply_of_ne_of_ne h' h'',swap_apply_of_ne_of_ne h h']
  rw [hj,hj,hj]

theorem cube_fixes_square [Algebra I M] (σ : Gal(M/I)) (hc : σ^3 = 1) {x : M}
    (hs : σ (x^2) = x^2) : σ x = x := by
  rw [map_pow] at hs
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hh|hh
  · exact hh
  have he : σ (σ (σ x)) = x := DFunLike.congr_fun hc x
  rw [hh,map_neg,hh,neg_neg] at he
  exact he

theorem triangle_base_change [CharZero I] [Algebra I M]
    (F D : IntermediateField I M) [FiniteDimensional I F] [IsGalois I F]
    (hd : F ⊓ D = ⊥) {H : Subfield M} (hu : H ≤ F.toSubfield)
    (horb : ∀ σ : Gal(F/I), ∃ τ : Gal(F/I), τ^3 = 1 ∧
      ∀ y : F, (y : M) ∈ H → σ y = τ y)
    {z : M} (hz : z^2 ∈ D) (hx : z ∈ H ⊔ D.toSubfield) : z ∈ D := by
  let V := F ⊔ D
  have hF : F ≤ V := le_sup_left
  have hD : D ≤ V := le_sup_right
  let _ : Algebra D V := (inclusion hD).toRingHom.toAlgebra
  obtain ⟨hfin,hgal,r,hr,_⟩ := galois_base_change F D hd
  have hH : H ≤ V.toSubfield := fun y hy => hF (hu hy)
  let x : V := ⟨z,sup_le hH (show D.toSubfield ≤ V.toSubfield from hD) hx⟩
  suffices x ∈ (⊥ : IntermediateField D V) by
    obtain ⟨v,hv⟩ := mem_bot.mp this
    exact (show (v : M) = z from congrArg Subtype.val hv) ▸ v.2
  rw [← IsGalois.fixedField_top,mem_fixedField_iff]
  intro σ _
  obtain ⟨τ,hτ,ha⟩ := horb (r σ)
  let υ := r.symm τ
  have hu3 : υ ^ 3 = 1 := by rw [show υ = _ from rfl,← map_pow,hτ,map_one]
  have hux := cube_fixes_square υ hu3 (x := x) (υ.commutes (⟨z^2,hz⟩ : D))
  suffices σ x = υ x from this.trans hux
  let S := (RingHom.eqLocusField σ.toAlgHom.toRingHom υ.toAlgHom.toRingHom).map V.val.toRingHom
  have mem (y : V) : (y : M) ∈ S ↔ σ y = υ y := by
    constructor
    · rintro ⟨v,hv,hy⟩
      have hv' : v = y := Subtype.ext hy
      subst v
      exact hv
    intro hy
    exact ⟨y,hy,rfl⟩
  apply (mem x).mp
  apply (show H ⊔ D.toSubfield ≤ S from sup_le ?_ ?_) hx
  · intro y hy
    let a : F := ⟨y,hu hy⟩
    have he : (r σ) a = (r υ) a := by
      rw [show r υ = τ from r.apply_symm_apply τ]
      exact ha a hy
    apply (mem ⟨y,hH hy⟩).mpr
    exact Subtype.ext ((hr σ a).symm.trans ((congrArg Subtype.val he).trans (hr υ a)))
  · intro y hy
    exact (mem ⟨y,hD hy⟩).mpr ((σ.commutes ⟨y,hy⟩).trans (υ.commutes ⟨y,hy⟩).symm)

end Ivrii.Formal
