module
public import TwoTermWeylLawLean.R9Ivrii.AlgebraicLink
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-! # Normal fields containing a symmetric sheet and the possible degrees -/
public section
noncomputable section
namespace Ivrii.Formal
open Equiv IntermediateField
variable {M : Type} [Field M] {K H N E T : Subfield M} {m r : ℕ} {δ ε : M}

theorem perm_quotient_degree (hr : 3 ≤ r) (hm : 3 ≤ m)
    (f : Perm (Fin m) →* Perm (Fin r)) (hf : Function.Surjective f) :
    r = m ∨ (m = 4 ∧ r = 3) := by
  have hcard (k : ℕ) : Nat.card (Perm (Fin k)) = k.factorial := by
    rw [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]
  have hle := Nat.card_le_card_of_surjective f hf
  rw [hcard,hcard] at hle
  by_cases h : r < m
  · by_cases h5 : 5 ≤ m
    swap
    · exact .inr (by omega)
    have hn : f.ker ≠ ⊥ := by
      intro he
      have hi := Nat.card_le_card_of_injective f (f.ker_eq_bot_iff.mp he)
      rw [hcard,hcard] at hi
      exact (Nat.factorial_lt_of_lt (by omega) h).not_ge hi
    have ht := Perm.alternatingGroup_le_of_normal (α := Fin m)
      (by simpa using h5) (f.ker.nontrivial_iff_ne_bot.mpr hn)
    have _ : Nontrivial (Fin m) := ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,by simp⟩⟩
    have hidx := Subgroup.index_antitone ht
    rw [Subgroup.index_ker,MonoidHom.range_eq_top.mpr hf,alternatingGroup.index_eq_two] at hidx
    have hgt := Nat.factorial_lt_of_lt (by decide : 0 < 2) (show 2 < r by omega)
    simp only [Subgroup.mem_top, Nat.card_eq_fintype_card, Fintype.card_subtype_true,
      Fintype.card_perm,Fintype.card_fin] at hidx
    exact (hgt.not_ge hidx).elim
  · exact .inl (by
      by_contra he
      exact (Nat.factorial_lt_of_lt (by omega) (show m < r by omega)).not_ge hle)

theorem SymSplit.minimal_normal (s : SymSplit K H N m δ) (ht : FiniteNormal K T)
    (hle : H ≤ T) : N ≤ T := by
  let _ : Algebra K M := RingHom.toAlgebra K.subtype
  obtain ⟨hk,hf,hn⟩ := ht
  let D : IntermediateField K M := subfieldToIF hk
  let F : IntermediateField K M := subfieldToIF (s.hEH.trans s.hHN)
  obtain ⟨hfin,hgal,ρ,x,_,hinj,hact,_,_,_,hfix⟩ := s.exists_galois
  have _ : FiniteDimensional K D := hf
  have _ : Normal K D := hn
  have _ : FiniteDimensional K F := hfin
  have _ : IsGalois K F := hgal
  let U := F ⊔ D
  have hF : F ≤ U := le_sup_left
  have hD : D ≤ U := le_sup_right
  let _ : Algebra F U := (inclusion hF).toAlgebra
  let _ : IsScalarTower K F U := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have _ : FiniteDimensional K U := finiteDimensional_sup F D
  have _ : Normal K U := inferInstance
  let a : Fin m := ⟨0,by have := s.hm; omega⟩
  have ha : (x a : M) ∈ D := hle ((hfix (x a)).mpr fun σ hσ =>
    (hact σ a).trans (congrArg x hσ))
  have hx (i : Fin m) : (x i : M) ∈ D := by
    obtain ⟨σ,hσ⟩ := (AlgEquiv.restrictNormalHom_surjective U) (ρ.symm (swap a i))
    have he : σ (algebraMap F U (x a)) = algebraMap F U (x i) := by
      rw [← σ.restrictNormal_commutes F,show σ.restrictNormal F = _ from hσ,
        hact,ρ.apply_symm_apply,swap_apply_left]
    exact (show (σ (algebraMap F U (x a)) : M) = (x i : M) from congrArg Subtype.val he) ▸
      normal_subfield_stable hD σ ha
  let L := IntermediateField.restrict (show F ⊓ D ≤ F from inf_le_left)
  have htop : L = ⊤ := by
    rw [← IsGalois.fixedField_fixingSubgroup L]
    suffices L.fixingSubgroup = ⊥ by rw [this,IntermediateField.fixedField_bot]
    rw [eq_bot_iff]
    intro σ hσ
    apply Subgroup.mem_bot.mpr
    apply ρ.injective
    rw [map_one]
    apply Equiv.ext
    intro i
    apply hinj
    rw [← hact]
    exact (mem_fixingSubgroup_iff _ _).mp hσ (x i) ((mem_restrict _ _).mpr ⟨(x i).2,hx i⟩)
  intro y hy
  have hy' : (⟨y,hy⟩ : F) ∈ L := by rw [htop]; trivial
  exact ((mem_restrict _ _).mp hy').2

theorem SymSplit.degree_of_le (s : SymSplit K H N m δ) (t : SymSplit K E T r ε)
    (hm : 3 ≤ m) (hr : 3 ≤ r) (hle : E ≤ N) :
    r = m ∨ (m = 4 ∧ r = 3) := by
  have ht := t.minimal_normal s.normal hle
  let _ : Algebra K M := RingHom.toAlgebra K.subtype
  let F : IntermediateField K M := subfieldToIF (s.hEH.trans s.hHN)
  let D : IntermediateField K M := subfieldToIF (t.hEH.trans t.hHN)
  obtain ⟨hf,hg,ρ,_⟩ := s.exists_galois
  obtain ⟨hd,hi,π,_⟩ := t.exists_galois
  have _ : FiniteDimensional K F := hf
  have _ : IsGalois K F := hg
  have _ : FiniteDimensional K D := hd
  have _ : IsGalois K D := hi
  let _ : Algebra D F := (inclusion (show D ≤ F from ht)).toAlgebra
  let _ : IsScalarTower K D F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let f : Perm (Fin m) →* Perm (Fin r) :=
    π.toMonoidHom.comp ((AlgEquiv.restrictNormalHom D).comp ρ.symm.toMonoidHom)
  exact perm_quotient_degree hr hm f (π.surjective.comp
    ((AlgEquiv.restrictNormalHom_surjective F).comp ρ.symm.surjective))

end Ivrii.Formal
