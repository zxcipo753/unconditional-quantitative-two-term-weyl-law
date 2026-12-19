module
public import TwoTermWeylLawLean.R9Ivrii.NormalSheet
public import Mathlib.FieldTheory.Normal.Closure

/-! # Intersecting a marked path field with a finite normal extension -/

@[expose] public section
noncomputable section
namespace Ivrii.Formal
open IntermediateField

variable {M : Type} [Field M] [CharZero M] {K H N E T L : Subfield M} {m : ℕ} {δ z : M}

omit [CharZero M] in
theorem galois_cut {I : Type} [Field I] [CharZero I] [Algebra I M]
    (F D U : IntermediateField I M) [FiniteDimensional I F] [IsGalois I F]
    (hd : F ⊓ D = ⊥) (hu : U ≤ F)
    (hz : z ∈ F) (hx : z ∈ U.toSubfield ⊔ D.toSubfield) : z ∈ U := by
  let V := F ⊔ D
  have hF : F ≤ V := le_sup_left
  have hD : D ≤ V := le_sup_right
  let _ : Algebra D V := (inclusion hD).toRingHom.toAlgebra
  obtain ⟨_,_,r,hr,_⟩ := galois_base_change F D hd
  let u : F := ⟨z,hz⟩
  suffices u ∈ IntermediateField.restrict hu from (mem_restrict hu u).mp this
  rw [← IsGalois.fixedField_fixingSubgroup (IntermediateField.restrict hu),mem_fixedField_iff]
  intro τ htau
  obtain ⟨σ,rfl⟩ := r.surjective τ
  apply Subtype.ext
  rw [hr]
  let x : V := ⟨z,hF hz⟩
  suffices σ x = x from congrArg Subtype.val this
  let S := (RingHom.eqLocusField σ.toAlgHom.toRingHom (RingHom.id V)).map V.val.toRingHom
  have mem (y : V) : (y : M) ∈ S ↔ σ y = y := by
    constructor
    · rintro ⟨v,hv,hy⟩
      have hv' : v = y := Subtype.ext hy
      subst v
      exact hv
    intro hy
    exact ⟨y,hy,rfl⟩
  apply (mem x).mp
  apply (show U.toSubfield ⊔ D.toSubfield ≤ S from sup_le ?_ ?_) hx
  · intro y hy
    let a : F := ⟨y,hu hy⟩
    have ha : (r σ) a = a := (mem_fixingSubgroup_iff _ _).mp htau _ <|
      (mem_restrict hu a).mpr hy
    apply (mem ⟨y,hF (hu hy)⟩).mpr
    exact Subtype.ext ((hr σ a).symm.trans (congrArg Subtype.val ha))
  · intro y hy
    exact (mem ⟨y,hD hy⟩).mpr (σ.commutes ⟨y,hy⟩)

theorem FiniteNormal.cut_aux {I : Subfield M} (ht : FiniteNormal I T) (he : I ≤ E)
    (hie : T ⊓ E ≤ I) (hh : H ≤ T) (hz : z ∈ T) (hx : z ∈ H ⊔ E) : z ∈ H ⊔ I := by
  let _ : Algebra I M := RingHom.toAlgebra I.subtype
  let _ : CharZero I := ⟨fun _ _ he => by exact_mod_cast congrArg Subtype.val he⟩
  obtain ⟨hi,hf,hn⟩ := ht
  let F : IntermediateField I M := subfieldToIF hi
  let D : IntermediateField I M := subfieldToIF he
  let U : IntermediateField I M := subfieldToIF (le_sup_right : I ≤ H ⊔ I)
  have hu : U ≤ F := fun y hy => (sup_le hh hi : H ⊔ I ≤ T) hy
  have _ : FiniteDimensional I F := hf
  have _ : Normal I F := hn
  have _ : IsGalois I F := {}
  have hd : F ⊓ D = ⊥ := by
    rw [eq_bot_iff]
    exact fun y hy => IntermediateField.mem_bot.mpr ⟨⟨y,hie hy⟩,rfl⟩
  have h' : z ∈ (H ⊔ I) ⊔ E := sup_le_sup_right (le_sup_left : H ≤ H ⊔ I) E hx
  exact galois_cut F D U hd hu hz h'

theorem FiniteNormal.cut (ht : FiniteNormal K T) (hk : K ≤ E) (hh : H ≤ T)
    (hz : z ∈ T) (hx : z ∈ H ⊔ E) : z ∈ H ⊔ (T ⊓ E) := by
  have hkt : K ≤ T := by obtain ⟨h,_⟩ := ht; exact h
  exact (ht.raise (le_inf hkt hk) inf_le_left).cut_aux inf_le_right le_rfl hh hz hx

theorem SymSplit.cut (s : SymSplit K H N m δ) (hm : 3 ≤ m) (hk : K ≤ E)
    (hz : z^2 ∈ K) (hx : z ∈ H ⊔ E)
    (ht : FiniteNormal K T) (hn : N ≤ T) (hzt : z ∈ T)
    (hl : FiniteNormal K L) (hle : T ⊓ E ≤ L) : z ∈ L :=
  s.over_normal hm hl hz (sup_le_sup_left hle H
    (ht.cut hk (s.hHN.trans hn) hzt hx))

end Ivrii.Formal
