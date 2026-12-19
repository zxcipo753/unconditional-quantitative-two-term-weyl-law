module
public import TwoTermWeylLawLean.R8ParallelFlat

@[expose] public section
noncomputable section
open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n m : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]

variable [Algebra ℚ A] [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K}

namespace Path
variable (p : Path d q D e) (j : A →+* F)

theorem cross_flat_field (hj : Function.Injective j) {i k : ℕ} (hi : i ∈ Icc 1 q) (hd : 1 ≤ d)
    (hn : momentum D (p.P k) (p.jump i) = 0)
    (hr : ∀ x, p.posMap j i x = 0 → p.posMap j k x = 0 → x = 0) :
    ∀ x y, p.bend j i x y = 0 := by
  have h := (p.turns j hi (p.turn_ne j hj hi)).2
  have ht (x) : (j ∘ p.jump i) ⬝ᵥ p.posMap j k x = 0 := by
    rw [p.momentum_eval,hn,show j ∘ (0 : Coord (2*(d-1)) A) = 0 by ext; simp,zero_dotProduct]
  have hc := chart hd _ _ _ _ _ _ h h (p.normal_map j hi) ht hr
  intro x y
  obtain ⟨z,hz,hk⟩ := hc (p.posMap j i x) 0 (p.normal_map j hi _) (dotProduct_zero _)
  obtain ⟨w,_,hw⟩ := hc 0 (p.posMap j i y) (dotProduct_zero _) (p.normal_map j hi _)
  calc
    p.bend j i x y = p.bend j i y x := p.bend_symm j hi x y
    _ = p.bend j i y z := by rw [bend,bend,hz]
    _ = p.bend j i z y := p.bend_symm j hi y z
    _ = 0 := by rw [p.bend_as_matrix,← hw,p.normal_symmetry j hn,hk,dotProduct_zero,neg_zero]

theorem angular_flat_field (hj : Function.Injective j) (hd : 1 ≤ d)
    {i : ℕ} (hi : i ∈ Icc 1 q) (hl : p.l i ∈ p.angular j i) :
    (∀ x y, p.bend j i x y = 0) ∧ (∀ x y, p.bend j (if i=q then 1 else i+1) x y = 0) := by
  obtain ⟨ha,hb⟩ := p.cross_normals j hj hd hi hl
  exact ⟨p.cross_flat_field j hj hi hd hb (p.pair_rank hd j hj hi),
    p.cross_flat_field j hj (cyclic_mem hi) hd ha (fun x a b => p.pair_rank hd j hj hi x b a)⟩

end Path
end Weyl.Jet.Infinite
