module
public import TwoTermWeylLawLean.R8Projection

@[expose] public section
noncomputable section
open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n m : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]


variable [Algebra ℚ A] [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K}

namespace Path
variable (p : Path d q D e) (j : A →+* F)

def returnField (B : Subfield F) : Prop :=
  (∀ i k, p.turnMap j i k ∈ B) ∧ ∀ i, p.shiftVec j i ∈ B

variable (hj : Function.Injective j) (hr : Anisotropic F)
include hj hr

/-- The affine return alone determines the incoming vector scaled
by the perimeter. Both parity classes are covered. -/
theorem displacement_in_field (B : Subfield F) (hb : p.returnField j B) :
    ∀ i, j p.action * j (p.u 0 i) ∈ B := by
  obtain ⟨hu,hx⟩ := p.glide_eq j hj
  exact glide_descent hr B _ (p.isometry j hj) _ _ (j p.action • (j ∘ p.u 0)) (by rw [mulVec_smul,hu]) hx hb.1 hb.2

theorem square_in_field (B : Subfield F) (hb : p.returnField j B) :
    (j p.action)^2 ∈ B := by
  have hu := p.unit_dot j 0 (Nat.zero_le _)
  rw [← mul_one ((j p.action)^2),← hu,dotProduct,Finset.mul_sum]
  apply B.sum_mem
  intro i _
  have h := p.displacement_in_field j hj hr B hb i
  simpa only [Function.comp_apply,mul_pow,← sq] using B.pow_mem h 2

theorem ray_in_field (hq : 1 ≤ q) (B : Subfield F) (hb : p.returnField j B)
    (ha : j p.action ∈ B) : ∀ i, j (p.u 0 i) ∈ B := by
  have hn : j p.action ≠ 0 := by
    intro he
    have hz := hj (he.trans (map_zero j).symm)
    exact (p.action_pos hq).ne' (by rw [hz,map_zero])
  intro i
  simpa only [mul_div_cancel_left₀ _ hn] using
    B.div_mem (p.displacement_in_field j hj hr B hb i) ha

end Path
end Weyl.Jet.Infinite
