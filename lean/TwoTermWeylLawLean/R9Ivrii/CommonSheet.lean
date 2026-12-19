module
public import TwoTermWeylLawLean.R9Ivrii.StarImage

/-! # Two marked fields with the same symmetric normal closure -/
public section
noncomputable section
namespace Ivrii.Formal
open Equiv IntermediateField
variable {M : Type} [Field M] {K H E N T : Subfield M} {m r : ℕ} {δ ε : M}

theorem SymSplit.equal_closure (s : SymSplit K H N m δ) (t : SymSplit K E T m ε)
    (hle : E ≤ N) : T = N := by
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
  have he : D = F := by
    apply IntermediateField.eq_of_le_of_finrank_le (show D ≤ F from ht)
    rw [← IsGalois.card_aut_eq_finrank,← IsGalois.card_aut_eq_finrank,
      Nat.card_congr ρ.toEquiv,Nat.card_congr π.toEquiv]
  exact congrArg IntermediateField.toSubfield he

theorem SymSplit.common_pair (s : SymSplit K H N m δ) (t : SymSplit K E N m ε)
    (hm : 7 ≤ m) : H = E ∨ SymSplitPair K H E N m δ := by
  let _ : Algebra K M := RingHom.toAlgebra K.subtype
  let F : IntermediateField K M := subfieldToIF (s.hEH.trans s.hHN)
  obtain ⟨hf,hg,ρ,x,d,hx,ha,hd,hd2,hs,hH⟩ := s.exists_galois
  obtain ⟨_,_,π,_,_,_,_,_,_,_,hE⟩ := t.exists_galois
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  obtain ⟨a,ha'⟩ := stabilizer_transport hm (π.symm.trans ρ) i
  have hx' (σ : Gal(F/K)) : ρ σ a = a ↔ π σ i = i := by
    simpa using ha' (π σ)
  by_cases he : a = i
  · left
    subst a
    have hiff (z : F) : (z : M) ∈ H ↔ (z : M) ∈ E := by
      rw [hH,hE]
      exact forall_congr' fun σ => imp_congr (hx' σ) Iff.rfl
    exact le_antisymm (fun y hy => (hiff ⟨y,s.hHN hy⟩).mp hy)
      (fun y hy => (hiff ⟨y,t.hHN hy⟩).mpr hy)
  right
  let p := swap a j
  have hi : p i = i := swap_apply_of_ne_of_ne (Ne.symm he) (by simp [i,j])
  have hj : p j = a := swap_apply_right _ _
  let τ := ρ.trans (MulAut.conj p)
  have hτ (σ : Gal(F/K)) (b : Fin m) : τ σ b = p (ρ σ (p b)) := by
    change (p * ρ σ * p⁻¹) b = _
    rw [show p⁻¹ = p from swap_inv _ _]
    rfl
  have hp (b : Fin m) : p (p b) = b := Equiv.congr_fun (swap_swap a j) b
  have ht (σ : Gal(F/K)) (b : Fin m) : τ σ b = b ↔ ρ σ (p b) = p b := by
    rw [hτ]
    exact ⟨fun h => (hp _).symm.trans (congrArg p h),fun h => by rw [h,hp]⟩
  refine ⟨by omega,s.hEH,t.hEH,s.hHN,t.hHN,s.hΔE,s.hΔ0,hf,hg,τ,fun u => x (p u),d,
    hx.comp p.injective,?_,hd,hd2,?_,?_,?_⟩
  · intro σ u
    simp only [ha,hτ,hp]
  · intro σ
    have heq : Perm.sign (τ σ) = Perm.sign (ρ σ) := by
      change Perm.sign (p * ρ σ * p⁻¹) = _
      rw [map_mul,map_mul,map_inv,mul_comm (Perm.sign p),mul_assoc,mul_inv_cancel,mul_one]
    rw [heq,hs]
  · intro z
    rw [hH]
    exact forall_congr' fun σ => imp_congr (by rw [ht σ i,hi]) Iff.rfl
  · intro z
    rw [hE]
    exact forall_congr' fun σ => imp_congr (by rw [ht σ j,hj,hx']) Iff.rfl

end Ivrii.Formal
