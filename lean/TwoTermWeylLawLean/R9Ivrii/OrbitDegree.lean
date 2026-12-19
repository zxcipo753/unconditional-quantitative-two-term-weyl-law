module
public import TwoTermWeylLawLean.R9Ivrii.OrbitSize

/-! # Relative degree without classifying outer automorphisms of S₆ -/
public section
noncomputable section
namespace Ivrii.Formal
open Equiv IntermediateField Polynomial NullArc RegularWord
variable {M : Type} [Field M] {K H N E T : Subfield M} {m r : ℕ} {δ ε : M}

theorem conjugate_bound {F : IntermediateField K M} (he : E ≤ F.toSubfield)
    {I : Type} [Finite I] (x : I → F) (hi : Function.Injective x) (u : F)
    (hu : IsAlgebraic E (u : M))
    (h : ∀ i, ∃ σ : Gal(F/K), σ u = x i ∧ ∀ y : F, (y : M) ∈ E → σ y = y) :
    Nat.card I ≤ (minpoly E (u : M)).natDegree := by
  classical
  let p := minpoly E (u : M)
  let j : E →+* F := E.subtype.codRestrict F (fun y => he y.2)
  let g := p.map j
  have hg : g ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hu.isIntegral)
  have hr : g.eval u = 0 := by
    apply F.val.injective
    rw [map_zero,← eval_map_apply,show g = p.map j from rfl,Polynomial.map_map]
    exact (eval_map _ _).trans (minpoly.aeval E (u : M))
  have hh (i) : x i ∈ g.roots.toFinset := by
    obtain ⟨σ,hs,hf⟩ := h i
    rw [Multiset.mem_toFinset,mem_roots hg,IsRoot.def,← hs]
    have hj : σ.toAlgHom.toRingHom.comp j = j := RingHom.ext fun y => hf (j y) y.2
    have heq := congrArg σ.toAlgHom.toRingHom hr
    rw [map_zero,← eval_map_apply,show g = p.map j from rfl,Polynomial.map_map,hj] at heq
    exact heq
  have hc := Nat.card_le_card_of_injective (fun i => (⟨x i,hh i⟩ : ↥g.roots.toFinset))
    (fun _ _ heq => hi (congrArg Subtype.val heq))
  rw [Nat.card_eq_fintype_card (α := ↥g.roots.toFinset),Fintype.card_coe] at hc
  exact hc.trans ((Multiset.toFinset_card_le _).trans
    ((card_roots' g).trans (natDegree_map_le)))

theorem SymSplit.degree_witness (s : SymSplit K H N m δ) :
    ∃ y ∈ H, m ≤ (minpoly K y).natDegree := by
  let _ : Algebra K M := RingHom.toAlgebra K.subtype
  let F : IntermediateField K M := subfieldToIF (s.hEH.trans s.hHN)
  obtain ⟨_,_,ρ,x,_,hi,ha,_,_,_,hfix⟩ := s.exists_galois
  let a : Fin m := ⟨0,by have := s.hm; omega⟩
  refine ⟨_,(hfix (x a)).mpr (fun σ hh => (ha σ a).trans (congrArg x hh)),?_⟩
  apply le_trans (show m ≤ Nat.card (Fin m) by simp)
  apply conjugate_bound (F := F) (s.hEH.trans s.hHN) x hi _ (isAlgebraic_of_symSplit s _ (x a).2)
  intro i
  exact ⟨ρ.symm (swap a i),(ha _ _).trans (by rw [ρ.apply_symm_apply,swap_apply_left]),
    fun y hy => (ρ.symm (swap a i)).commutes ⟨_,hy⟩⟩

theorem SymSplit.relative_witness (s : SymSplit K H N m δ) (t : SymSplit K E N m ε)
    (hne : ¬ H ≤ E) : ∃ y ∈ H, m - 1 ≤ (minpoly E y).natDegree := by
  let _ : Algebra K M := RingHom.toAlgebra K.subtype
  let F : IntermediateField K M := subfieldToIF (s.hEH.trans s.hHN)
  obtain ⟨_,_,ρ,x,_,hi,ha,_,_,_,hfix⟩ := s.exists_galois
  obtain ⟨_,_,π,_,_,_,_,_,_,_,hE⟩ := t.exists_galois
  let a : Fin m := ⟨0,by have := s.hm; omega⟩
  let f := ρ.symm.trans π
  have hm : ∃ p, f p a = a ∧ p a ≠ a := by
    by_contra! hh
    apply hne
    intro y hy
    let v : F := ⟨y,s.hHN hy⟩
    apply (hE v).mpr
    intro σ hσ
    apply (hfix v).mp hy
    exact hh (ρ σ) (by simpa [f] using hσ)
  have hx : (x a : M) ∈ H := (hfix (x a)).mpr (fun σ hh => (ha σ a).trans (congrArg x hh))
  have hal := algebraic_mono t.hEH (isAlgebraic_of_symSplit s _ (x a).2)
  refine ⟨(x a : M),hx,?_⟩
  apply (large_orbit f a a hm).trans
  apply conjugate_bound (F := F) t.hHN (fun i => x i.val) (fun _ _ he => Subtype.ext (hi he)) (x a) hal
  rintro ⟨j,p,hp,rfl⟩
  exact ⟨ρ.symm p,(ha _ _).trans (by rw [ρ.apply_symm_apply]),fun y hy => (hE y).mp hy _ hp⟩

end Ivrii.Formal
