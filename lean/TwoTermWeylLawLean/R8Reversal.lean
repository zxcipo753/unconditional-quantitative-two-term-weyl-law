module
public import TwoTermWeylLawLean.R8SingleImpulse
public import TwoTermWeylLawLean.R8Transverse

@[expose] public section
noncomputable section
open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n m : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]

variable [Algebra ℚ A] [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K}

namespace Path
variable (p : Path d q D e) (j : A →+* F)

theorem reversal (hj : Function.Injective j) (hd : 1 ≤ d) {k : ℕ} (hk : k ∈ Icc 1 q)
    (x : Coord (2*(d-1)) F)
    (hb : ∀ i ∈ Icc 1 q, i ≠ k → ∀ y, p.bend j i x y = 0)
    (hs : p.speedSq j x k ≠ 0) :
    2 * p.inclination j x k = j p.action * p.speedSq j x k := by
  have he := cyclic_constant hk (p.speedSq j x) (by simp [speedSq,velMap,p.close])
    (fun i hi h => p.conserve_speed j hj hd hi x (hb i hi h))
  have ht (i : ℕ) (hi : i ∈ Icc 1 q) : p.speedSq j x i = p.speedSq j x k :=
    (he i hi.2).trans (he k hk.2).symm
  obtain ⟨ha,hf⟩ := impulse hk (j ∘ p.l) (p.inclination j x) (p.breadth j x)
    (fun i => p.bend j i x x) (p.speedSq j x k)
    (fun i hi h => hb i hi h x)
    (fun i hi => by rw [← ht i hi]; exact p.inclination_step j x hi)
    (fun i hi => by rw [← ht i hi]; exact p.breadth_step j x hi)
  have hn : j p.action ≠ 0 := by
    intro hz
    have hh := hj (hz.trans (map_zero j).symm)
    exact (p.action_pos (hk.1.trans hk.2)).ne' (by rw [hh,map_zero])
  have hu : p.bend j k x x + j p.action * p.speedSq j x k = 0 := by
    rw [action,map_sum]
    exact ha
  have hv : p.bend j k x x ≠ 0 := by
    intro hz
    rw [hz,zero_add] at hu
    exact mul_ne_zero hn hs hu
  linear_combination (mul_eq_zero.mp hf).resolve_left hv - hu

end Path
end Weyl.Jet.Infinite
