module
public import TwoTermWeylLawLean.R9Ivrii.PassDegree

/-! # Stable square classes after restricting a symmetric group to a field
fixed by its elements of order three -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open Equiv IntermediateField
variable {M : Type} [Field M] {K H N L I : Subfield M} {m : ℕ} {δ z : M}

theorem flip_by_cubes {T : Type} [Field T] [Algebra K T]
    (hm : 3 ≤ m) (a : Fin m) (ρ : Gal(T/K) →* Perm (Fin m)) (hr : ∀ p, p^3 = 1 → ∃ τ, ρ τ = p)
    (U : Subgroup Gal(T/K)) [hU : U.Normal] {x : T}
    (hs : ∀ σ : Gal(T/K), σ x = x ∨ σ x = -x)
    (hfix : ∀ σ ∈ U, ρ σ a = a → σ x = x) :
    ∀ σ ∈ U, σ x = x := by
  intro σ hσ
  by_contra hne
  have hn := (hs σ).resolve_left hne
  have ha : a ≠ ρ σ a := fun h => hne (hfix σ hσ h.symm)
  obtain ⟨b,hb,hc⟩ := exists_third hm (i := a) (j := ρ σ a)
  let j := ρ σ a
  let p := swap a j * swap j b
  have hp : p a = j := by simp [p,j,swap_apply_of_ne_of_ne ha hb.symm]
  have hq : p j = b := by simp [p,j,swap_apply_of_ne_of_ne hb hc]
  have hr' : p b = a := by simp [p]
  have cube : p^3 = 1 := by
    apply Equiv.ext
    intro y
    change p (p (p y)) = y
    by_cases h : y = a
    · rw [h,hp,hq,hr']
    by_cases h' : y = j
    · rw [h',hq,hr',hp]
    by_cases h'' : y = b
    · rw [h'',hr',hp,hq]
    have hy : p y = y := by
      simp only [p,Perm.mul_apply,swap_apply_of_ne_of_ne h' h'',swap_apply_of_ne_of_ne h h']
    rw [hy,hy,hy]
  obtain ⟨t,ht⟩ := hr p cube
  have edge (i k : Fin m) (τ : Gal(T/K)) (h1 : ρ τ a = i) (h2 : ρ τ (ρ σ a) = k) :
      ∃ υ ∈ U, ρ υ i = k ∧ υ x = -x := by
    refine ⟨_,hU.conj_mem σ hσ τ,?_,?_⟩
    · rw [map_mul,map_mul,map_inv,Perm.mul_apply,Perm.mul_apply,← h1,show (ρ τ)⁻¹ (ρ τ a) = a from (ρ τ).symm_apply_apply a,h2]
    · change τ (σ (τ.symm x)) = -x
      apply τ.symm.injective
      rw [AlgEquiv.symm_apply_apply,map_neg]
      rcases hs τ.symm with hh|hh <;> rw [hh] <;> simp only [map_neg,hn]
  obtain ⟨τ,ht₁,ht',htx⟩ := edge j b t (by rw [ht,hp]) (by rw [ht]; exact hq)
  obtain ⟨υ,hu,hu',hux⟩ := edge b a (t*t) (by rw [map_mul,ht,Perm.mul_apply,hp,hq])
    (by rw [map_mul,ht,Perm.mul_apply]; exact (congrArg p hq).trans hr')
  unfold j at ht'
  have he := hfix _ (U.mul_mem hu (U.mul_mem ht₁ hσ)) (by
    rw [map_mul,map_mul,Perm.mul_apply,Perm.mul_apply,ht',hu'])
  change υ (τ (σ x)) = x at he
  rw [hn,map_neg,htx,neg_neg,hux] at he
  exact hne (hn.trans he)


theorem SymSplit.stable_restriction [CharZero M] (s : SymSplit I H N m δ) (hm : 3 ≤ m)
    (hik : I ≤ K) (hkn : K ≤ N) (ho : QuadraticOverlap I N K) :
    StableSquares K (H ⊔ K) := by
  refine ⟨le_sup_right,?_⟩
  intro L hl z hz hx
  obtain ⟨hkl,hf,hn⟩ := hl
  rw [sup_assoc,sup_eq_right.mpr hkl] at hx
  let _ : Algebra K M := RingHom.toAlgebra K.subtype
  let _ : CharZero K := ⟨fun _ _ he => by exact_mod_cast congrArg Subtype.val he⟩
  let _ : Algebra I M := RingHom.toAlgebra I.subtype
  obtain ⟨_,_,ρ,_,_,_,_,_,_,_,hfix⟩ := s.exists_galois
  let W : IntermediateField I M := subfieldToIF (s.hEH.trans s.hHN)
  let E : IntermediateField K M := subfieldToIF hkl
  let F : IntermediateField K M := subfieldToIF hkn
  obtain ⟨_,hf',hg⟩ := s.normal.raise hik hkn
  let T := F ⊔ E
  have he : E ≤ T := le_sup_right
  have hF : F ≤ T := le_sup_left
  have _ : FiniteDimensional K E := hf
  have _ : Normal K E := hn
  have _ : FiniteDimensional K F := hf'
  have _ : Normal K F := hg
  have _ : IsGalois K F := {}
  have _ : FiniteDimensional K T := finiteDimensional_sup F E
  have _ : Normal K T := inferInstance
  have _ : IsGalois K T := {}
  let _ : Algebra F T := (inclusion hF).toAlgebra
  let _ : IsScalarTower K F T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let forget : Gal(F/K) →* Gal(W/I) :=
    { toFun := fun σ => AlgEquiv.ofCommutes σ.toRingEquiv (fun x => σ.commutes ⟨x,hik x.2⟩)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let r : Gal(T/K) →* Perm (Fin m) :=
    ρ.toMonoidHom.comp (forget.comp (AlgEquiv.restrictNormalHom F))
  have hr (π : Perm (Fin m)) (h3 : π^3 = 1) : ∃ τ, r τ = π := by
    let v : Gal(W/I) := ρ.symm π
    have hv3 : v ^ 3 = 1 := by rw [show v = _ from rfl,← map_pow,h3,map_one]
    let S := (RingHom.eqLocusField v.toAlgHom.toRingHom (RingHom.id W)).map W.val.toRingHom
    have mem (y : W) : (y : M) ∈ S ↔ v y = y := by
      constructor
      · rintro ⟨t,ht,hy⟩
        have ht' : t = y := Subtype.ext hy
        subst t
        exact ht
      intro hy
      exact ⟨y,hy,rfl⟩
    have hks : I ≤ S := fun y hy =>
      (mem ⟨y,s.hEH.trans s.hHN hy⟩).mpr (v.commutes ⟨y,hy⟩)
    have hclosed : RootClosedIn N S := by
      intro y hy hh
      exact (mem ⟨y,hy⟩).mpr (cube_fixes_square v hv3 ((mem ((⟨y,hy⟩ : W)^2)).mp hh))
    have hvs (x : K) : v (⟨x,hkn x.2⟩ : W) = ⟨x,hkn x.2⟩ :=
      (mem _).mp (ho S hks hclosed ⟨hkn x.2,x.2⟩)
    let τ : Gal(F/K) := AlgEquiv.ofCommutes v.toRingEquiv (hvs)
    obtain ⟨σ,hσ⟩ := (AlgEquiv.restrictNormalHom_surjective T) τ
    refine ⟨σ,?_⟩
    change ρ (forget (AlgEquiv.restrictNormalHom F σ)) = π
    rw [hσ]
    exact ρ.apply_symm_apply π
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
  apply flip_by_cubes hm a r hr D.fixingSubgroup hx2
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
    have hu := (hfix u).mp hy (forget (σ.restrictNormal F)) ha
    exact (σ.restrictNormal_commutes F u).symm.trans (congrArg (algebraMap F T) hu)
  · intro y hy
    exact (mem ⟨y,he hy⟩).mpr ((mem_fixingSubgroup_iff _ _).mp hσ _ ((mem_restrict he _).mpr hy))

end Ivrii.Formal
