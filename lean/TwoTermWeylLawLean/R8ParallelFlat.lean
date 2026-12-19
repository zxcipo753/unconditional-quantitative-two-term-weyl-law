module
public import TwoTermWeylLawLean.R8Parallel
public import TwoTermWeylLawLean.R8CenterChart

@[expose] public section
noncomputable section
open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n m : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]

variable [Algebra ℚ A] [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K}

namespace Path
variable (p : Path d q D e) (j : A →+* F)

theorem cross_flat {i k : ℕ} (hi : i ∈ Icc 1 q) (hd : 1 ≤ d)
    (hn : momentum D (p.P k) (p.jump i) = 0)
    (hr : ∀ x, p.posMap e i x = 0 → p.posMap e k x = 0 → x = 0) :
    ¬p.live i := by
  have h := (p.turns e hi (p.turn i hi).ne').2
  have ht (x) : (e ∘ p.jump i) ⬝ᵥ p.posMap e k x = 0 := by
    rw [p.momentum_eval,hn,show e ∘ (0 : Coord (2*(d-1)) A) = 0 by ext; simp,zero_dotProduct]
  have hc := chart hd _ _ _ _ _ _ h h (p.normal_map e hi) ht hr
  rintro ⟨x,y,he⟩
  obtain ⟨z,hz,hk⟩ := hc (p.posMap e i x) 0 (p.normal_map e hi _) (dotProduct_zero _)
  obtain ⟨w,_,hw⟩ := hc 0 (p.posMap e i y) (dotProduct_zero _) (p.normal_map e hi _)
  apply he
  calc
    p.bend e i x y = p.bend e i y x := p.bend_symm e hi x y
    _ = p.bend e i y z := by rw [bend,bend,hz]
    _ = p.bend e i z y := p.bend_symm e hi y z
    _ = 0 := by rw [p.bend_as_matrix,← hw,p.normal_symmetry e hn,hk,dotProduct_zero,neg_zero]

theorem angular_flat (hj : Function.Injective j) (hd : 1 ≤ d)
    {i : ℕ} (hi : i ∈ Icc 1 q) (hl : p.l i ∈ p.angular j i) :
    ¬p.live i ∧ ¬p.live (if i=q then 1 else i+1) := by
  obtain ⟨ha,hb⟩ := p.cross_normals j hj hd hi hl
  exact ⟨p.cross_flat hi hd hb (p.center_pair hd hi),
    p.cross_flat (cyclic_mem hi) hd ha (fun x a b => p.center_pair hd hi x b a)⟩

end Path
end Weyl.Jet.Infinite
