module
public import TwoTermWeylLawLean.R9Ivrii.IndexOrbit

/-! # Essential composita of two symmetric sheets -/
public section
noncomputable section
namespace Ivrii.Formal
open Equiv IntermediateField NullArc RegularWord
variable {M : Type} [Field M] {K H N E T : Subfield M} {m r : ℕ} {δ ε : M}

theorem SymSplit.index_witness (s : SymSplit K H N m δ) (t : SymSplit K E T r ε)
    (hle : E ≤ N) (hne : ¬ H ≤ E) : DegreeAtLeast E H (m-1) := by
  have ht := t.minimal_normal s.normal hle
  let _ : Algebra K M := RingHom.toAlgebra K.subtype
  let F : IntermediateField K M := subfieldToIF (s.hEH.trans s.hHN)
  let D : IntermediateField K M := subfieldToIF (t.hEH.trans t.hHN)
  obtain ⟨hf,hg,ρ,x,_,hinj,ha,_,_,_,hfix⟩ := s.exists_galois
  obtain ⟨hd,hi,π,x',_,hi',ha',_,_,_,hE⟩ := t.exists_galois
  have _ : FiniteDimensional K F := hf
  have _ : IsGalois K F := hg
  have _ : FiniteDimensional K D := hd
  have _ : IsGalois K D := hi
  let _ : Algebra D F := (inclusion (show D ≤ F from ht)).toAlgebra
  let _ : IsScalarTower K D F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let f : Perm (Fin m) →* Perm (Fin r) :=
    π.toMonoidHom.comp ((AlgEquiv.restrictNormalHom D).comp ρ.symm.toMonoidHom)
  have hf' : Function.Surjective f := π.surjective.comp
    ((AlgEquiv.restrictNormalHom_surjective F).comp ρ.symm.surjective)
  have hcard (k : ℕ) : Nat.card (Perm (Fin k)) = k.factorial := by
    rw [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]
  have hle' := Nat.card_le_card_of_surjective f hf'
  rw [hcard,hcard] at hle'
  have hr : r ≤ m := le_of_not_gt fun hh =>
    (Nat.factorial_lt_of_lt (by have := s.hm; omega) hh).not_ge hle'
  let a : Fin m := ⟨0,by have := s.hm; omega⟩
  let b : Fin r := ⟨0,by have := t.hm; omega⟩
  have equiv (p : Perm (Fin m)) : f p b = b ↔
      ∀ y : F, (y : M) ∈ E → ρ.symm p y = y := by
    let σ := ρ.symm p
    constructor
    · intro hp y hy
      let v : D := ⟨_,t.hHN hy⟩
      change σ (algebraMap D F v) = algebraMap D F v
      rw [← σ.restrictNormal_commutes D v,(hE v).mp hy (σ.restrictNormal D) hp]
    intro hp
    have hx : (x' b : M) ∈ E := (hE (x' b)).mpr (fun τ hu => (ha' τ b).trans (congrArg x' hu))
    change π (σ.restrictNormal D) b = b
    apply hi'
    rw [← ha']
    apply (algebraMap D F).injective
    rw [σ.restrictNormal_commutes]
    exact hp _ hx
  have hm : ∃ p, f p b = b ∧ p a ≠ a := by
    by_contra! hh
    apply hne
    let J := IntermediateField.restrict (show subfieldToIF t.hEH ≤ F from hle)
    intro y hy
    let v : F := ⟨y,s.hHN hy⟩
    suffices v ∈ J from (mem_restrict _ _).mp this
    rw [← IsGalois.fixedField_fixingSubgroup J,mem_fixedField_iff]
    intro σ hσ
    apply (hfix v).mp hy
    apply hh (ρ σ)
    rw [equiv,ρ.symm_apply_apply]
    exact fun u hu => (mem_fixingSubgroup_iff _ _).mp hσ u ((mem_restrict _ _).mpr hu)
  have hx : (x a : M) ∈ H := (hfix (x a)).mpr (fun σ hh => (ha σ a).trans (congrArg x hh))
  have hal := algebraic_mono t.hEH (isAlgebraic_of_symSplit s _ (x a).2)
  refine ⟨(x a : M),hx,?_⟩
  apply (index_orbit hr f a b hm).trans
  apply conjugate_bound (F := F) hle (fun i => x i.val) (fun _ _ he => Subtype.ext (hinj he)) (x a) hal
  rintro ⟨j,p,hp,rfl⟩
  exact ⟨ρ.symm p,(ha _ _).trans (by rw [ρ.apply_symm_apply]),(equiv p).mp hp⟩

theorem SymSplit.across_any [CharZero M] (s : SymSplit K H N m δ) (t : SymSplit K E T r ε)
    (hne : ¬ H ≤ E) :
    DegreeAtLeast E (H ⊔ E) (m-1) := by
  rcases t.simple.disjoint_or_le (s.hEH.trans s.hHN) with hd|hle
  · obtain ⟨y,hy,h⟩ := (s.base_change t.hEH hd).degree_witness
    exact ⟨y,hy,by omega⟩
  obtain ⟨y,hy,h⟩ := s.index_witness t hle hne
  exact ⟨y,(le_sup_left : H ≤ H ⊔ E) hy,h⟩

end Ivrii.Formal
