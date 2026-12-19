module
public import TwoTermWeylLawLean.R9Ivrii.FiveSigns
public import Mathlib.FieldTheory.Normal.Basic

/-! # A symmetric sheet over a normal auxiliary field -/

@[expose] public section
noncomputable section
namespace Ivrii.Formal
open Equiv IntermediateField

variable {M : Type} [Field M] {K H N L : Subfield M} {m : ℕ} {δ z : M}

def FiniteNormal (K L : Subfield M) : Prop :=
  let _ : Algebra K M := RingHom.toAlgebra K.subtype
  ∃ h : K ≤ L, let F : IntermediateField K M := subfieldToIF h
              FiniteDimensional K F ∧ Normal K F

theorem SymSplit.normal (s : SymSplit K H N m δ) : FiniteNormal K N := by
  obtain ⟨hf,hg,_⟩ := s.exists_galois
  exact ⟨s.hEH.trans s.hHN,hf,hg.to_normal⟩

theorem FiniteNormal.raise (h : FiniteNormal K L) (hk : K ≤ H) (hl : H ≤ L) :
    FiniteNormal H L := by
  let _ : Algebra K M := RingHom.toAlgebra K.subtype
  obtain ⟨hkl,hf,hn⟩ := h
  let E : IntermediateField K M := subfieldToIF hk
  let F : IntermediateField K M := subfieldToIF hkl
  let _ : Algebra E F := (inclusion (show E ≤ F from hl)).toAlgebra
  let _ : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  refine ⟨hl,?_,?_⟩
  · exact FiniteDimensional.right K E F
  · exact Normal.tower_top_of_normal K E F

theorem flip_triangle {T : Type} [Field T] [Algebra K T]
    (hm : 3 ≤ m) (a : Fin m) (ρ : Gal(T/K) →* Perm (Fin m)) (hr : Function.Surjective ρ)
    (U : Subgroup Gal(T/K)) [hU : U.Normal] {x : T}
    (hs : ∀ σ : Gal(T/K), σ x = x ∨ σ x = -x)
    (hfix : ∀ σ ∈ U, ρ σ a = a → σ x = x) :
    ∀ σ ∈ U, σ x = x := by
  intro σ hσ
  by_contra hne
  have hn := (hs σ).resolve_left hne
  have ha : a ≠ ρ σ a := fun h => hne (hfix σ hσ h.symm)
  have edge (i j : Fin m) (hij : i ≠ j) : ∃ τ ∈ U, ρ τ i = j ∧ τ x = -x := by
    let p := swap a i
    have hp : p a = i := swap_apply_left _ _
    have hi : i ≠ p (ρ σ a) := fun he => ha (p.injective (hp.trans he))
    obtain ⟨τ,ht⟩ := hr (swap (p (ρ σ a)) j * p)
    have h1 : ρ τ a = i := by rw [ht,Perm.mul_apply,hp,swap_apply_of_ne_of_ne hi hij]
    have h2 : ρ τ (ρ σ a) = j := by rw [ht,Perm.mul_apply,swap_apply_left]
    refine ⟨_,hU.conj_mem σ hσ τ,?_,?_⟩
    · rw [map_mul,map_mul,map_inv,Perm.mul_apply,Perm.mul_apply,← h1,show (ρ τ)⁻¹ (ρ τ a) = a from (ρ τ).symm_apply_apply a,h2]
    · change τ (σ (τ.symm x)) = -x
      apply τ.symm.injective
      rw [AlgEquiv.symm_apply_apply,map_neg]
      rcases hs τ.symm with hh|hh <;> rw [hh] <;> simp only [map_neg,hn]
  obtain ⟨b,hb,hc⟩ := exists_third hm (i := a) (j := ρ σ a)
  obtain ⟨τ,ht,ht',htx⟩ := edge (ρ σ a) b hc.symm
  obtain ⟨υ,hu,hu',hux⟩ := edge b a hb
  have he := hfix _ (U.mul_mem hu (U.mul_mem ht hσ)) (by
    rw [map_mul,map_mul,Perm.mul_apply,Perm.mul_apply,ht',hu'])
  change υ (τ (σ x)) = x at he
  rw [hn,map_neg,htx,neg_neg,hux] at he
  exact hne (hn.trans he)


theorem SymSplit.over_normal [CharZero M] (s : SymSplit K H N m δ) (hm : 3 ≤ m)
    (hl : FiniteNormal K L) (hz : z^2 ∈ K) (hx : z ∈ H ⊔ L) : z ∈ L := by
  let _ : Algebra K M := RingHom.toAlgebra K.subtype
  let _ : CharZero K := ⟨fun _ _ he => by exact_mod_cast congrArg Subtype.val he⟩
  obtain ⟨hkl,hf,hn⟩ := hl
  obtain ⟨hf',hg,ρ,_,_,_,_,_,_,_,hfix⟩ := s.exists_galois
  let E : IntermediateField K M := subfieldToIF hkl
  let F : IntermediateField K M := subfieldToIF (s.hEH.trans s.hHN)
  let T := F ⊔ E
  have he : E ≤ T := le_sup_right
  have hF : F ≤ T := le_sup_left
  have _ : FiniteDimensional K E := hf
  have _ : Normal K E := hn
  have _ : FiniteDimensional K F := hf'
  have _ : IsGalois K F := hg
  have _ : FiniteDimensional K T := finiteDimensional_sup F E
  have _ : Normal K T := inferInstance
  have _ : IsGalois K T := {}
  let _ : Algebra F T := (inclusion hF).toAlgebra
  let _ : IsScalarTower K F T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let r : Gal(T/K) →* Perm (Fin m) := ρ.toMonoidHom.comp (AlgEquiv.restrictNormalHom F)
  have hr : Function.Surjective r :=
    ρ.surjective.comp (AlgEquiv.restrictNormalHom_surjective T)
  let D := IntermediateField.restrict he
  have hU : D.fixingSubgroup.Normal := by
    constructor
    intro σ hσ τ
    apply (mem_fixingSubgroup_iff _ _).mpr
    intro y hy
    have hy' : τ.symm y ∈ D := (mem_restrict he _).mpr <|
      normal_subfield_stable he τ.symm (x := y.val) ((mem_restrict he y).mp hy)
    change τ (σ (τ.symm y)) = y
    rw [(mem_fixingSubgroup_iff _ _).mp hσ _ hy',AlgEquiv.apply_symm_apply]
  have hH : H ≤ T.toSubfield := s.hHN.trans (show N ≤ T.toSubfield from hF)
  let x : T := ⟨z,sup_le hH (show L ≤ T.toSubfield from he) hx⟩
  have hx2 (σ : Gal(T/K)) : σ x = x ∨ σ x = -x := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow]
    exact σ.commutes ⟨z^2,hz⟩
  let a : Fin m := ⟨0,by omega⟩
  suffices x ∈ D from (mem_restrict he x).mp this
  rw [← IsGalois.fixedField_fixingSubgroup D,mem_fixedField_iff]
  apply flip_triangle hm a r hr D.fixingSubgroup hx2
  intro σ hσ ha
  let S := (IntermediateField.fixedField (Subgroup.closure {σ})).toSubfield.map T.val.toRingHom
  have mem (y : T) : (y : M) ∈ S ↔ σ y = y := by
    constructor
    · rintro ⟨u,hu,hy⟩
      have : u = y := Subtype.ext hy
      subst u
      exact ((mem_fixedField_iff _ _).mp hu) σ (Subgroup.subset_closure rfl)
    intro hy
    refine ⟨y,(mem_fixedField_iff _ _).mpr ?_,rfl⟩
    intro τ hτ
    induction hτ using Subgroup.closure_induction with
    | mem g h => obtain rfl : g = σ := h; exact hy
    | one => rfl
    | mul g j _ _ ih ij => exact (congrArg g ij).trans ih
    | inv g _ ih => exact (congrArg g.symm ih.symm).trans (g.symm_apply_apply y)
  apply (mem x).mp
  apply (show H ⊔ L ≤ S from sup_le ?_ ?_) hx
  · intro y hy
    apply (mem ⟨y,hH hy⟩).mpr
    let u : F := ⟨y,s.hHN hy⟩
    have hu := (hfix u).mp hy (σ.restrictNormal F) ha
    exact (σ.restrictNormal_commutes F u).symm.trans (congrArg (algebraMap F T) hu)
  · intro y hy
    exact (mem ⟨y,he hy⟩).mpr ((mem_fixingSubgroup_iff _ _).mp hσ _ ((mem_restrict he _).mpr hy))

end Ivrii.Formal
