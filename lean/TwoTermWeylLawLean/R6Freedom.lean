module
public import TwoTermWeylLawLean.R6Pair

@[expose] public section
noncomputable section

open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]
variable [Algebra ℚ A] [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K}

namespace Path
variable (p : Path d q D e)


theorem momentum_active (hd : 2 ≤ d) (j : A →+* F) (hj : Function.Injective j)
    {i : ℕ} (hi : i ∈ Icc 1 q) :
    ∃ x, (j ∘ p.form i) ⬝ᵥ x ≠ 0 := by
  by_contra! he
  have h := dotProduct_eq_zero_iff.mp he
  apply p.nowhere_zero hd hi
  funext a
  exact hj ((congrFun h a).trans (map_zero j).symm)

theorem momentum_fix (j : A →+* F) (k : ℕ) {x} (hx : p.posMap j k x = 0) :
    (j ∘ p.form k) ⬝ᵥ x = 0 := by
  rw [form,← p.momentum_eval,hx,dotProduct_zero]

theorem independent_pair (hd : 2 ≤ d) (j : A →+* F) (hj : Function.Injective j)
    {i : ℕ} (hi : i ∈ Icc 1 q) :
    let k := if i=q then 1 else i+1
    (∃ x, p.posMap j i x = 0 ∧ (j ∘ p.form k) ⬝ᵥ x ≠ 0) ∧
    (∃ y, p.posMap j k y = 0 ∧ (j ∘ p.form i) ⬝ᵥ y ≠ 0) := by
  intro k
  obtain ⟨x,hx⟩ := p.momentum_active hd j hj hi
  obtain ⟨y,hy⟩ := p.momentum_active hd j hj (cyclic_mem hi)
  obtain ⟨v,ha,hb⟩ := p.split_positions (by omega) j hj hi 0 y
  obtain ⟨w,hc,he⟩ := p.split_positions (by omega) j hj hi x 0
  refine ⟨⟨v,ha.trans (map_zero _),?_⟩,⟨w,he.trans (map_zero _),?_⟩⟩
  · rw [form,← p.momentum_eval,hb,p.momentum_eval]
    exact hy
  rw [form,← p.momentum_eval,hc,p.momentum_eval]
  exact hx

/-- On holding either endpoint fixed there is an infinitesimal variation
changing the length, over every field containing the path ring. -/
theorem length_free (hd : 2 ≤ d) (j : A →+* F) (hj : Function.Injective j)
    {i : ℕ} (hi : i ∈ Icc 1 q) (k : ℕ) (hk : k = i ∨ k = (if i=q then 1 else i+1)) :
    ∃ x, p.posMap j k x = 0 ∧ rate (D:=D) j x (p.l i) ≠ 0 := by
  obtain ⟨⟨x,hx,hx'⟩,⟨y,hy,hy'⟩⟩ := p.independent_pair hd j hj hi
  rcases hk with rfl|rfl
  · refine ⟨x,hx,?_⟩
    rw [p.rate_eq j x hi,p.momentum_fix j _ hx,sub_zero]
    exact hx'
  refine ⟨y,hy,?_⟩
  rw [p.rate_eq j y hi,p.momentum_fix j _ hy,zero_sub]
  exact neg_ne_zero.mpr hy'

end Path
end Weyl.Jet.Infinite
