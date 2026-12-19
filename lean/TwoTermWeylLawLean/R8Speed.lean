module
public import TwoTermWeylLawLean.R8Curvature

@[expose] public section
noncomputable section
open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n m : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]

variable [Algebra ℚ A] [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K}

namespace Path
variable (p : Path d q D e) (j : A →+* F)

def speedSq (x : Coord (2*(d-1)) F) (i : ℕ) :=
  p.velMap j i x ⬝ᵥ p.velMap j i x

theorem conserve_speed (hj : Function.Injective j) (hd : 1 ≤ d)
    {i : ℕ} (hi : i ∈ Icc 1 q) (x : Coord (2*(d-1)) F)
    (hf : ∀ y, p.bend j i x y = 0) :
    p.speedSq j x i = p.speedSq j x (i-1) := by
  let a := j ∘ p.u (i-1)
  let b := j ∘ p.u i
  let v := p.velMap j (i-1) x
  let w := p.velMap j i x
  have ha : a ⬝ᵥ a = 1 := p.unit_dot j _ ((Nat.sub_le _ _).trans hi.2)
  have hb : b ⬝ᵥ b = 1 := p.unit_dot j _ hi.2
  have hv : a ⬝ᵥ v = 0 := p.unit_map j ((Nat.sub_le _ _).trans hi.2) x
  have hw : b ⬝ᵥ w = 0 := p.unit_map j hi.2 x
  have he : j ∘ p.jump i = a-b := by ext; simp [jump,a,b]
  have kill (z : Coord d F) (hz : (a-b) ⬝ᵥ z = 0) : (w-v) ⬝ᵥ z = 0 := by
    obtain ⟨y,hy,_⟩ := p.slide j hj hd hi z (by rw [he]; exact hz)
    rw [← hy]
    exact hf y
  have hu := kill (a+b) (by
    rw [sub_dotProduct,dotProduct_add,dotProduct_add,ha,hb,dotProduct_comm a b,add_comm (1:F),sub_self])
  rw [dotProduct_comm,add_dotProduct,dotProduct_sub,dotProduct_sub] at hu
  have hh := kill (w+v) (by
    rw [sub_dotProduct,dotProduct_add,dotProduct_add]
    linear_combination hu + 2*hv - 2*hw)
  rw [sub_dotProduct,dotProduct_add,dotProduct_add,dotProduct_comm v w] at hh
  change w ⬝ᵥ w = v ⬝ᵥ v
  linear_combination hh

end Path
end Weyl.Jet.Infinite
