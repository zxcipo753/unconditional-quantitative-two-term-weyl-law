module
public import TwoTermWeylLawLean.R9Ivrii.LocalSign
public import TwoTermWeylLawLean.R9Ivrii.PrimitiveContact

/-! # Descent from two sheets over a common marked field -/

public section
noncomputable section
namespace Ivrii.Formal
open Equiv

variable {M : Type} [Field M] [CharZero M] {K H N L : Subfield M} {m : ℕ} {δ : M}

omit [CharZero M] in
theorem SymSplit.simple (s : SymSplit K H N m δ) : SimpleExtension K H := by
  let E : IntermediateField K M := subfieldToIF (s.hEH.trans s.hHN)
  obtain ⟨hfin,hgal,ρ,x,_,hx,hs,_,_,_,hfix⟩ := s.exists_galois
  let _ : FiniteDimensional K E := hfin
  let _ : IsGalois K E := hgal
  have hm := s.hm
  let a : Fin m := ⟨0, by omega⟩
  let b : Fin m := ⟨1, by omega⟩
  have he : H = insertRoot K (x a).val := by
    apply le_antisymm
    · intro y hy
      let z : E := ⟨y,s.hHN hy⟩
      apply (sheet_stabilizer (N := E) (x a) z).mpr
      intro σ hσ
      exact (hfix z).mp hy σ (hx ((hs σ a).symm.trans hσ))
    · exact insertRoot_le s.hEH ((hfix (x a)).mpr (fun σ hσ =>
        (hs σ a).trans (congrArg x hσ)))
  rw [he]
  refine sheet_simple (N := E) x hx (fun σ i => ⟨ρ σ i,(hs σ i).symm⟩) ?_ a b (by simp [a,b])
  intro i j k l hij hkl
  let p := swap i k
  have hpi : p i = k := swap_apply_left i k
  have hkj : k ≠ p j := fun he' => hij (p.injective (hpi.trans he'))
  let τ := swap (p j) l * p
  refine ⟨ρ.symm τ,?_,?_⟩
  · refine (hs (ρ.symm τ) i).trans (congrArg x ?_)
    rw [ρ.apply_symm_apply,show τ i = k by
      rw [show τ = _ from rfl,Perm.mul_apply,hpi,swap_apply_of_ne_of_ne hkj hkl]]
  · refine (hs (ρ.symm τ) j).trans (congrArg x ?_)
    rw [ρ.apply_symm_apply,show τ j = l from swap_apply_left _ _]

/-- If a second primitive extension meets the normal closure, it is contained
in that closure. Otherwise the first sheet remains symmetric over it. -/
theorem SymSplit.exclude_sup (s : SymSplit K H N m δ) (hm : 3 ≤ m)
    (hl : K = L ∨ SimpleExtension K L)
    {z : M} (hz : z ^ 2 ∈ K) (hn : z ∉ N) (ho : z ∉ L) : z ∉ H ⊔ L := by
  have hkl : K ≤ L := hl.elim (fun h => h.le) (fun h => h.1.le)
  by_cases hd : ∀ y : M, y ∈ N → y ∈ L → y ∈ K
  · exact fun hx => ho (((s.base_change hkl hd).preservesSquares hm).2 z hx (hkl hz))
  push Not at hd
  obtain ⟨y,hy,hl',hk⟩ := hd
  rcases hl with rfl | hs
  · exact (hk hl').elim
  have hle := (hs.2 y hl' hk).trans (insertRoot_le (s.hEH.trans s.hHN) hy)
  exact fun hx => hn (sup_le s.hHN hle hx)

end Ivrii.Formal
