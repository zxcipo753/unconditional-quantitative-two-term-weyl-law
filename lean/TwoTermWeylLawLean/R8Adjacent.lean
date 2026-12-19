module
public import TwoTermWeylLawLean.R8Reversal
public import TwoTermWeylLawLean.R8FormalFlat

@[expose] public section
noncomputable section
open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n m : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]

variable [Algebra ℚ A] [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K}

namespace Path
variable (p : Path d q D e) (j : A →+* F)

/-- A variation with the initial point pinned cannot meet only one
effective curvature impulse at the next contact. -/
theorem half_action (hj : Function.Injective j) (hr : Anisotropic F) (hd : 1 ≤ d)
    {i : ℕ} (hi : i ∈ Icc 1 q) (x : Coord (2*(d-1)) F) (hx : x ≠ 0)
    (hp : p.posMap j i x = 0)
    (hb : ∀ r ∈ Icc 1 q, r ≠ succQ q i → ∀ y, p.bend j r x y = 0) :
    2 * p.l i = p.action := by
  have hk : succQ q i ∈ Icc 1 q := cyclic_mem hi
  have hs : p.speedSq j x i ≠ 0 :=
    fun h => hx (p.phase_rank hd j hj hi x hp (hr _ _ h))
  have he := cyclic_constant hk (p.speedSq j x) (by simp [speedSq,velMap,p.close])
    (fun r h h' => p.conserve_speed j hj hd h x (hb r h h'))
  have hu := (he _ hk.2).trans (he _ hi.2).symm
  have hh := p.reversal j hj hd hk x hb (hu.trans_ne hs)
  rw [p.inclination_step j x hi,p.outgoing_inclination,hp,dotProduct_zero,zero_add,
    hu,← mul_assoc] at hh
  apply hj
  rw [map_mul,map_ofNat]
  exact mul_right_cancel₀ hs hh

theorem adjacent_escape [CharZero A] [IsDomain A] (hj : Function.Injective j)
    (hr : Anisotropic F) (hd : 2 ≤ d) {i : ℕ} (hi : i ∈ Icc 1 q) :
    ∃ x, p.posMap j i x = 0 ∧ rate (D:=D) j x (p.l i) ≠ 0 ∧
      ∃ r ∈ Icc 1 q, r ≠ i ∧ r ≠ succQ q i ∧ ∃ y, p.bend j r x y ≠ 0 := by
  obtain ⟨x,hp,hx⟩ := p.length_free hd j hj hi i (Or.inl rfl)
  refine ⟨x,hp,hx,?_⟩
  by_contra! h
  have hn : x ≠ 0 := by intro he; apply hx; rw [rate,he,dotProduct_zero]
  have hh := p.half_action j hj hr (by omega) hi x hn hp (by
    intro r h₁ h₂ y
    by_cases he : r=i
    · subst r
      rw [p.bend_symm j hi,bend,hp,dotProduct_zero]
    exact h r h₁ he h₂ y)
  obtain ⟨a,ha⟩ := p.length_changes j hd hj hi
  have he := congrArg (D a) hh
  rw [two_mul,map_add,p.action_constant (hi.1.trans hi.2),← two_mul] at he
  exact mul_ne_zero (by norm_num) ha he

end Path
end Weyl.Jet.Infinite
