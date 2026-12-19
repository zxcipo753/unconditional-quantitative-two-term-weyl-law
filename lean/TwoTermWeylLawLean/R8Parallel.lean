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

theorem reverse_plane {u v w : Coord d F} (hu : u ⬝ᵥ w ≠ 0)
    (hv : v ⬝ᵥ v ≠ 0) (h : ∀ x, u ⬝ᵥ x = 0 → v ⬝ᵥ x = 0) :
    ∀ x, v ⬝ᵥ x = 0 → u ⬝ᵥ x = 0 := by
  have he (x) := h (x - ((u ⬝ᵥ x)/(u ⬝ᵥ w)) • w) (by
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ hu,sub_self])
  simp only [dotProduct_sub,dotProduct_smul,smul_eq_mul,sub_eq_zero] at he
  have hw : v ⬝ᵥ w ≠ 0 := fun hz => hv ((he v).trans (by rw [hz,mul_zero]))
  intro x hx
  exact (div_eq_zero_iff.mp ((mul_eq_zero.mp ((he x).symm.trans hx)).resolve_right hw)).resolve_right hu

theorem cross_normals (hj : Function.Injective j) (hd : 1 ≤ d)
    {i : ℕ} (hi : i ∈ Icc 1 q) (hl : p.l i ∈ p.angular j i) :
    let k := if i=q then 1 else i+1
    momentum D (p.P i) (p.jump k) = 0 ∧ momentum D (p.P k) (p.jump i) = 0 := by
  intro k
  have hk : k ∈ Icc 1 q := cyclic_mem hi
  have hh := p.common_tangent j hj hd hi hl
  have hr := reverse_plane (p.turns j hi (p.turn_ne j hj hi)).2
    (show (j ∘ p.jump k) ⬝ᵥ (j ∘ p.jump k) ≠ 0 by
      rw [map_dot]; exact p.turn_ne j hj hk) hh
  have ho (s t : ℕ) (h : ∀ x, (j ∘ p.jump t) ⬝ᵥ p.posMap j s x = 0) :
      momentum D (p.P s) (p.jump t) = 0 := by
    funext a
    have ha := h (Pi.single a 1)
    rw [p.momentum_eval,dotProduct_single,mul_one] at ha
    exact hj (ha.trans (map_zero j).symm)
  exact ⟨ho i k fun x => hh _ (p.normal_map j hi x),
    ho k i fun x => hr _ (p.normal_map j hk x)⟩

end Path
end Weyl.Jet.Infinite
