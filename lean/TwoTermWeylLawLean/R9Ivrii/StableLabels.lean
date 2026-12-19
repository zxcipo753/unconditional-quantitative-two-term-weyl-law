module
public import TwoTermWeylLawLean.R9Ivrii.LabelTriangle

/-! # Stable square classes from triangles in a stabilizer action -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open Equiv IntermediateField
variable {M : Type} [Field M] {K H N L I : Subfield M} {m : ℕ} {δ z : M}

theorem flip_by_labels {T : Type} [Field T] [Algebra K T]
    (hm : 4 ≤ m) (a : Fin m) (ρ : Gal(T/K) →* Perm (Fin m)) 
    (f : Perm (Fin m) ≃* Perm (Fin m)) (b : Fin m)
    (hr : ∀ p, f p b = b ↔ ∃ τ, ρ τ = p)
    (U : Subgroup Gal(T/K)) [hU : U.Normal] {x : T}
    (hs : ∀ σ : Gal(T/K), σ x = x ∨ σ x = -x)
    (hfix : ∀ σ ∈ U, ρ σ a = a → σ x = x) :
    ∀ σ ∈ U, σ x = x := by
  intro σ hσ
  by_contra hne
  have hn := (hs σ).resolve_left hne
  have ha : a ≠ ρ σ a := fun h => hne (hfix σ hσ h.symm)
  let j := ρ σ a
  obtain ⟨b',p,q,hp,hq,h1,h2,h3,h4⟩ := label_triangle hm f b a j ha
    ⟨ρ σ,(hr _).mpr ⟨σ,rfl⟩,rfl⟩
  obtain ⟨t,ht⟩ := (hr _).mp hp
  obtain ⟨u,hu'⟩ := (hr _).mp hq
  have edge (i k : Fin m) (τ : Gal(T/K)) (h1 : ρ τ a = i) (h2 : ρ τ (ρ σ a) = k) :
      ∃ υ ∈ U, ρ υ i = k ∧ υ x = -x := by
    refine ⟨_,hU.conj_mem σ hσ τ,?_,?_⟩
    · rw [map_mul,map_mul,map_inv,Perm.mul_apply,Perm.mul_apply,← h1,show (ρ τ)⁻¹ (ρ τ a) = a from (ρ τ).symm_apply_apply a,h2]
    · change τ (σ (τ.symm x)) = -x
      apply τ.symm.injective
      rw [AlgEquiv.symm_apply_apply,map_neg]
      rcases hs τ.symm with hh|hh <;> rw [hh] <;> simp only [map_neg,hn]
  obtain ⟨τ,ht₁,ht',htx⟩ := edge j b' t (by rw [ht,h1]) (by rw [ht]; exact h2)
  obtain ⟨υ,hu,hυ,hux⟩ := edge b' a u (by rw [hu',h3]) (by rw [hu']; exact h4)
  unfold j at ht'
  have he := hfix _ (U.mul_mem hu (U.mul_mem ht₁ hσ)) (by
    rw [map_mul,map_mul,Perm.mul_apply,Perm.mul_apply,ht',hυ])
  change υ (τ (σ x)) = x at he
  rw [hn,map_neg,htx,neg_neg,hux] at he
  exact hne (hn.trans he)


theorem stable_by_labels [CharZero M] (hkn : K ≤ N) (hh : H ≤ N) (hm : 4 ≤ m)
    (f : Perm (Fin m) ≃* Perm (Fin m)) (a b : Fin m)
    (lab : let _ : Algebra K M := RingHom.toAlgebra K.subtype
           let F : IntermediateField K M := subfieldToIF hkn
           FiniteDimensional K F ∧ IsGalois K F ∧ ∃ ρ : Gal(F/K) →* Perm (Fin m),
             (∀ p, f p b = b ↔ ∃ τ, ρ τ = p) ∧
             ∀ y : F, (y : M) ∈ H → ∀ σ, ρ σ a = a → σ y = y) :
    StableSquares K (H ⊔ K) := by
  refine ⟨le_sup_right,?_⟩
  intro L hl z hz hx
  obtain ⟨hkl,hf,hn⟩ := hl
  rw [sup_assoc,sup_eq_right.mpr hkl] at hx
  let _ : Algebra K M := RingHom.toAlgebra K.subtype
  let _ : CharZero K := ⟨fun _ _ he => by exact_mod_cast congrArg Subtype.val he⟩
  let E : IntermediateField K M := subfieldToIF hkl
  let F : IntermediateField K M := subfieldToIF hkn
  obtain ⟨hf',hg,ρ,hr',hfix⟩ := lab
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
  let r : Gal(T/K) →* Perm (Fin m) := ρ.comp (AlgEquiv.restrictNormalHom F)
  have hr (p : Perm (Fin m)) : f p b = b ↔ ∃ τ, r τ = p := by
    rw [hr']
    constructor
    · rintro ⟨v,rfl⟩
      obtain ⟨σ,hσ⟩ := (AlgEquiv.restrictNormalHom_surjective T) v
      exact ⟨σ,congrArg ρ hσ⟩
    · rintro ⟨v,rfl⟩
      exact ⟨_,rfl⟩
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
  have hH : H ≤ T.toSubfield := hh.trans (show N ≤ T.toSubfield from hF)
  let x : T := ⟨z,sup_le hH (show L ≤ T.toSubfield from he) hx⟩
  have hx2 (σ : Gal(T/K)) : σ x = x ∨ σ x = -x := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow]
    exact σ.commutes ⟨z^2,hz⟩
  suffices x ∈ D from (mem_restrict he x).mp this
  rw [← IsGalois.fixedField_fixingSubgroup D,mem_fixedField_iff]
  apply flip_by_labels hm a r f b hr D.fixingSubgroup hx2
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
    let u : F := ⟨y,hh hy⟩
    have hu := hfix u hy (σ.restrictNormal F) ha
    exact (σ.restrictNormal_commutes F u).symm.trans (congrArg (algebraMap F T) hu)
  · intro y hy
    exact (mem ⟨y,he hy⟩).mpr ((mem_fixingSubgroup_iff _ _).mp hσ _ ((mem_restrict he _).mpr hy))

end Ivrii.Formal

