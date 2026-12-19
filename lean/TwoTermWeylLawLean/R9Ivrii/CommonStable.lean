module
public import TwoTermWeylLawLean.R9Ivrii.StableLabels

/-! # Stability across two high-degree sheets after a regular base extension -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open Equiv IntermediateField RegularWord
variable {M : Type} [Field M] [CharZero M] {K N H E I T : Subfield M} {m r : ℕ} {δ ε : M}

theorem SymSplit.common_stable (s : SymSplit I H N m δ) (t : SymSplit I K N m ε)
    (hm : 4 ≤ m) (h : RegularOver K E) : StableSquares E (H ⊔ E) := by
  let _ : Algebra I M := RingHom.toAlgebra I.subtype
  let _ : Algebra K M := RingHom.toAlgebra K.subtype
  let _ : CharZero K := ⟨fun _ _ he => by exact_mod_cast congrArg Subtype.val he⟩
  obtain ⟨_,_,ρ,_,_,_,_,_,_,_,hfix⟩ := s.exists_galois
  obtain ⟨_,_,π,x,_,hi,ha,_,_,_,hK⟩ := t.exists_galois
  let W : IntermediateField I M := subfieldToIF (s.hEH.trans s.hHN)
  let F : IntermediateField K M := subfieldToIF t.hHN
  let D : IntermediateField K M := subfieldToIF h.1
  obtain ⟨_,hf,hn⟩ := s.normal.raise t.hEH t.hHN
  have _ : FiniteDimensional K F := hf
  have _ : Normal K F := hn
  have _ : IsGalois K F := {}
  have hd : F ⊓ D = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    have hal : IsAlgebraic K y := algebraic_mono t.hEH (isAlgebraic_of_symSplit s y hy.1)
    exact IntermediateField.mem_bot.mpr ⟨⟨y,h.2 y hy.2 hal⟩,rfl⟩
  let V := F ⊔ D
  have hD : D ≤ V := le_sup_right
  let _ : Algebra D V := (inclusion hD).toRingHom.toAlgebra
  obtain ⟨hfin,hgal,r,hr,_⟩ := galois_base_change F D hd
  let forget : Gal(F/K) →* Gal(W/I) :=
    { toFun := fun σ => AlgEquiv.ofCommutes σ.toRingEquiv (fun u => σ.commutes ⟨u,t.hEH u.2⟩)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let f := ρ.symm.trans π
  let a : Fin m := ⟨0,by omega⟩
  have hh : H ≤ V.toSubfield := s.hHN.trans (show F ≤ V from le_sup_left)
  apply stable_by_labels (K := E) (N := V.toSubfield) hD hh hm f a a
  let act : Gal(V/D) →* Perm (Fin m) := ρ.toMonoidHom.comp (forget.comp r.toMonoidHom)
  refine ⟨hfin,hgal,act,?_,?_⟩
  · intro p
    constructor
    · intro hp
      let v : Gal(W/I) := ρ.symm p
      have hvs (u : K) : v (⟨u,t.hHN u.2⟩ : W) = ⟨u,t.hHN u.2⟩ :=
        (hK _).mp u.2 v hp
      let τ : Gal(F/K) := AlgEquiv.ofCommutes v.toRingEquiv (hvs)
      refine ⟨r.symm τ,?_⟩
      change ρ (forget (r (r.symm τ))) = p
      rw [r.apply_symm_apply]
      exact ρ.apply_symm_apply p
    rintro ⟨σ,rfl⟩
    change π (ρ.symm (ρ (forget (r σ)))) a = a
    rw [ρ.symm_apply_apply]
    apply hi
    rw [← ha]
    have hx : (x a : M) ∈ K := (hK (x a)).mpr (fun τ hu => (ha τ a).trans (congrArg x hu))
    exact (r σ).commutes ⟨_,hx⟩
  intro y hy σ hσ
  let u : F := ⟨y,s.hHN hy⟩
  have hu : (r σ) u = u := (hfix (show W from u)).mp hy (forget (r σ)) hσ
  exact Subtype.ext ((hr σ u).symm.trans (congrArg Subtype.val hu))

theorem SymSplit.high_stable (s : SymSplit I H N m δ) (t : SymSplit I K T r ε)
    (hm : 4 ≤ m) (hr : 4 ≤ r) (h : RegularOver K E) : StableSquares E (H ⊔ E) := by
  rcases t.simple.disjoint_or_le (s.hEH.trans s.hHN) with hd|hle
  · have hs := (s.base_change t.hEH hd).regular_base_change h.1 h.2
    rw [sup_assoc,sup_eq_right.mpr h.1] at hs
    exact .sheet hs (by omega)
  have he : r = m := (s.degree_of_le t (by omega) (by omega) hle).resolve_right (by omega)
  subst r
  obtain rfl := s.equal_closure t hle
  exact s.common_stable t hm h

end Ivrii.Formal
