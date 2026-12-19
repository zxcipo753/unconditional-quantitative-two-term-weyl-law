module
public import TwoTermWeylLawLean.R9Ivrii.Dynamical.PeriodSixFree

/-! # Square-root descent along towers with a finite normal auxiliary field -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open IntermediateField RegularWord
variable {M : Type} [Field M] [CharZero M] {K H N E T L : Subfield M} {m : ℕ} {δ z : M}

theorem FiniteNormal.extend_aux {I : Subfield M} (ht : FiniteNormal I T) (he : I ≤ E)
    (hie : T ⊓ E ≤ I) : FiniteNormal E (T ⊔ E) := by
  let _ : Algebra I M := RingHom.toAlgebra I.subtype
  let _ : CharZero I := ⟨fun _ _ he => by exact_mod_cast congrArg Subtype.val he⟩
  obtain ⟨hi,hf,hn⟩ := ht
  let F : IntermediateField I M := subfieldToIF hi
  let D : IntermediateField I M := subfieldToIF he
  have _ : FiniteDimensional I F := hf
  have _ : Normal I F := hn
  have _ : IsGalois I F := {}
  have hd : F ⊓ D = ⊥ := by
    rw [eq_bot_iff]
    exact fun y hy => IntermediateField.mem_bot.mpr ⟨⟨y,hie hy⟩,rfl⟩

  let U := F ⊔ D
  have hD : D ≤ U := le_sup_right
  let _ : Algebra D U := (inclusion hD).toRingHom.toAlgebra
  obtain ⟨hfin,hgal,_⟩ := galois_base_change F D hd
  have eq : T ⊔ E = U.toSubfield := by
    apply le_antisymm
    · exact sup_le (show T ≤ U.toSubfield from (le_sup_left : F ≤ U)) (show E ≤ U.toSubfield from hD)
    · let S : IntermediateField I M := subfieldToIF (he.trans (le_sup_right : E ≤ T ⊔ E))
      have h1 : F ≤ S := fun _ hy => (le_sup_left : T ≤ T ⊔ E) hy
      have h2 : D ≤ S := fun _ hy => (le_sup_right : E ≤ T ⊔ E) hy
      exact fun _ hy => (sup_le h1 h2) hy
  rw [eq]
  exact ⟨hD,hfin,hgal.to_normal⟩

theorem FiniteNormal.extend (ht : FiniteNormal K T) (hk : K ≤ E) : FiniteNormal E (T ⊔ E) := by
  have hkt : K ≤ T := by obtain ⟨h,_⟩ := ht; exact h
  exact (ht.raise (le_inf hkt hk) inf_le_left).extend_aux inf_le_right le_rfl

def StableSquares (K E : Subfield M) : Prop :=
  K ≤ E ∧ ∀ (T : Subfield M), FiniteNormal K T → ∀ z : M, z^2 ∈ K → z ∈ E ⊔ T → z ∈ T

omit [CharZero M] in
theorem StableSquares.refl (K : Subfield M) : StableSquares K K := by
  refine ⟨le_rfl,fun T ht z _ hx => ?_⟩
  obtain ⟨h,_⟩ := ht
  rwa [sup_eq_right.mpr h] at hx

theorem StableSquares.trans (h : StableSquares K H) (h' : StableSquares H E) :
    StableSquares K E := by
  refine ⟨h.1.trans h'.1,fun T ht z hz hx => h.2 T ht z hz ?_⟩
  rw [sup_comm]
  apply h'.2 _ (ht.extend h.1) z (h.1 hz)
  rw [sup_comm T H,← sup_assoc,sup_eq_left.mpr h'.1]
  exact hx

theorem StableSquares.sheet (s : SymSplit K H N m δ) (hm : 3 ≤ m) :
    StableSquares K H := ⟨s.hEH,fun _ ht _ hz hx => s.over_normal hm ht hz hx⟩

theorem StableSquares.regular (h : RegularOver K E) : StableSquares K E := by
  refine ⟨h.1,?_⟩
  intro T ht z hz hx
  obtain ⟨hk,hfin,_⟩ := ht
  let _ : Algebra K M := RingHom.toAlgebra K.subtype
  have halg : ∀ x ∈ T, IsAlgebraic K x := by
    let F : IntermediateField K M := subfieldToIF hk
    have _ : FiniteDimensional K F := hfin
    have _ : Algebra.IsIntegral K F := Algebra.IsIntegral.of_finite K F
    intro x hx
    obtain ⟨p,hp,he⟩ := Algebra.IsIntegral.isIntegral (R := K) (⟨x,hx⟩ : F)
    refine ⟨p,hp.ne_zero,?_⟩
    have hh := congrArg F.val.toRingHom he
    rw [Polynomial.hom_eval₂,map_zero] at hh
    exact hh
  apply (h.free.algebraic_ext hk halg).regular_sup z hx
  exact IsAlgebraic.of_pow (n := 2) (by decide) (isAlgebraic_algebraMap (A := M) (⟨_,hk hz⟩ : T))

end Ivrii.Formal
