module
public import TwoTermWeylLawLean.R8Orthogonal
public import TwoTermWeylLawLean.R8RealCore

@[expose] public section
noncomputable section
open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n m : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]

/-- An isometry cannot have a nonzero fixed vector in the image of
its difference with the identity over an anisotropic field. -/
theorem glide_unique (hr : Anisotropic F) (M : Matrix (Fin d) (Fin d) F)
    (ho : ∀ x y, (M *ᵥ x) ⬝ᵥ (M *ᵥ y) = x ⬝ᵥ y) (x u : Coord d F)
    (hu : M *ᵥ u = u) (hx : M *ᵥ x = x - u) : u = 0 := by
  have h := ho x u
  rw [hu,hx,sub_dotProduct] at h
  exact hr d u (by linear_combination -h)


variable [Algebra ℚ A] [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K}

namespace Path
variable (p : Path d q D e) (j : A →+* F)

def turnMap := (j (p.weight q))⁻¹ • (p.spin q).map j
def shiftVec := (j (p.weight q))⁻¹ • (j ∘ p.offset q)

variable (hj : Function.Injective j)
include hj

theorem scale_ne : j (p.weight q) ≠ 0 := by
  intro he
  have h := hj (he.trans (map_zero j).symm)
  exact (p.weight_pos (le_refl q)).ne' (by rw [h,map_zero])

theorem isometry (x y : Coord d F) :
    (p.turnMap j *ᵥ x) ⬝ᵥ (p.turnMap j *ᵥ y) = x ⬝ᵥ y := by
  have hn := p.scale_ne j hj
  rw [turnMap,smul_mulVec,smul_mulVec,smul_dotProduct,dotProduct_smul,p.spin_dot,
    smul_eq_mul,smul_eq_mul]
  field_simp

theorem glide_eq :
    p.turnMap j *ᵥ (j ∘ p.u 0) = j ∘ p.u 0 ∧
    p.turnMap j *ᵥ (j ∘ p.P 1) + p.shiftVec j =
      (j ∘ p.P 1) - j p.action • (j ∘ p.u 0) := by
  have hn := p.scale_ne j hj
  constructor
  · rw [turnMap,smul_mulVec,p.fixed_ray,inv_smul_smul₀ hn]
  rw [turnMap,shiftVec,smul_mulVec,← smul_add,inv_smul_eq_iff₀ hn]
  funext i
  have h := congrArg j (congrFun p.loop_eq.2 i)
  simpa [mulVec,dotProduct,map_sum] using h

end Path
end Weyl.Jet.Infinite
