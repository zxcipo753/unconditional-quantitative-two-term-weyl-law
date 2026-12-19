module
public import TwoTermWeylLawLean.R8Adjacent

@[expose] public section
noncomputable section
open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n m : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]

variable [Algebra ℚ A] [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K}

namespace Path
variable (p : Path d q D e) (j : A →+* F)

def twoCenters (i k : ℕ) :=
  ∀ r ∈ Icc 1 q, r ≠ i → r ≠ k → ∀ x y, p.bend j r x y = 0

theorem one_impulse {i k : ℕ} (hi : i ∈ Icc 1 q) (ht : p.twoCenters j i k)
    {x} (hp : p.posMap j i x = 0) :
    ∀ r ∈ Icc 1 q, r ≠ k → ∀ y, p.bend j r x y = 0 := by
  intro r hr hn y
  by_cases he : r=i
  · subst r
    rw [p.bend_symm j hi,bend,hp,dotProduct_zero]
  exact ht r hr he hn x y

theorem impulse_rank (hj : Function.Injective j) (hr : Anisotropic F)
    (hd : 1 ≤ d) {i k : ℕ} (hi : i ∈ Icc 1 q) (hk : k ∈ Icc 1 q)
    (ht : p.twoCenters j i k) (x)
    (hp : p.posMap j i x = 0) (hq : p.posMap j k x = 0) : x = 0 := by
  by_contra hn
  have hs : p.speedSq j x k ≠ 0 :=
    fun h => hn (p.phase_rank hd j hj hk x hq (hr _ _ h))
  have hh := p.reversal j hj hd hk x (p.one_impulse j hi ht hp) hs
  have ha : j p.action ≠ 0 := by
    intro hz
    have he := hj (hz.trans (map_zero j).symm)
    exact (p.action_pos (hi.1.trans hi.2)).ne' (by rw [he,map_zero])
  rw [inclination,hq,dotProduct_zero,mul_zero] at hh
  exact mul_ne_zero ha hs hh.symm

theorem impulse_free (hj : Function.Injective j) (hr : Anisotropic F)
    (hd : 2 ≤ d) {i k : ℕ} (hi : i ∈ Icc 1 q) (hk : k ∈ Icc 1 q)
    (ht : p.twoCenters j i k) : ∃ x, p.posMap j i x = 0 ∧ (j ∘ p.form k) ⬝ᵥ x ≠ 0 := by
  obtain ⟨y,hy⟩ := p.momentum_active hd j hj hk
  obtain ⟨x,hp,hq⟩ := chart (d:=d) (by omega) _ _ _ _ _ _
    (p.turns j hi (p.turn_ne j hj hi)).2 (p.turns j hk (p.turn_ne j hj hk)).2
    (p.normal_map j hi) (p.normal_map j hk)
    (p.impulse_rank j hj hr (by omega) hi hk ht) 0 (p.posMap j k y)
    (dotProduct_zero _) (p.normal_map j hk y)
  refine ⟨x,hp,?_⟩
  rw [form,← p.momentum_eval,hq,p.momentum_eval]
  exact hy

end Path
end Weyl.Jet.Infinite
