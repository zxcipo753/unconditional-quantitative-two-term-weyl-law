module
public import TwoTermWeylLawLean.R8Antipode
public import TwoTermWeylLawLean.R8BlindContact

@[expose] public section
noncomputable section
open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n m : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]

variable [Algebra ℚ A] [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K}

namespace Path
variable (p : Path d q D e) (j : A →+* F)

theorem unique_exception (hj : Function.Injective j) (hr : Anisotropic F)
    (hd : 1 ≤ d) {i k l : ℕ} (hi : i ∈ Icc 1 q) (hk : k ∈ Icc 1 q)
    (hl : l ∈ Icc 1 q) (hik : i ≤ k) (hil : i ≤ l)
    (h₁ : p.exceptional j i k) (h₂ : p.exceptional j i l) : k = l := by
  have h := congrArg e ((p.exception_length j hj hr hd hi hk hik h₁).trans
    (p.exception_length j hj hr hd hi hl hil h₂).symm)
  rw [map_mul,map_mul,map_ofNat] at h
  have he := mul_left_cancel₀ (by norm_num : (2:K) ≠ 0) h
  rcases lt_trichotomy k l with ha|ha|ha
  · exact False.elim ((p.arc_strict hi hik ha hl.2).ne he)
  · exact ha
  exact False.elim ((p.arc_strict hi hil ha hk.2).ne he.symm)

/-- The curvature measurements off two sites need at least d−1
coordinates, except possibly for a site at exactly half the action. -/
theorem bend_rank (hj : Function.Injective j) (hr : Anisotropic F) (hd : 1 ≤ d)
    {i k : ℕ} (hi : i ∈ Icc 1 q) (hk : k ∈ Icc 1 q) (hik : i ≤ k)
    (hn : 2 * p.runLength i k ≠ p.action)
    (L : Coord (2*(d-1)) F →ₗ[F] Coord m F)
    (hf : ∀ x, p.posMap j i x = 0 → L x = 0 →
      ∀ r ∈ Icc 1 q, r ≠ i → r ≠ k → ∀ y, p.bend j r x y = 0) : d-1 ≤ m := by
  by_contra! hm
  obtain ⟨x,hx,hp,hl⟩ := p.blind_contact j hj hi L hm
  exact hn (p.exception_length j hj hr hd hi hk hik ⟨x,hx,hp,hf x hp hl⟩)

end Path
end Weyl.Jet.Infinite
