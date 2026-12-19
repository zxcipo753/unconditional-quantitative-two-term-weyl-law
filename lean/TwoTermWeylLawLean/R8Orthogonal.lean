module
public import TwoTermWeylLawLean.R7JetGate

@[expose] public section
noncomputable section
open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n m : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]

theorem mirror_dot (v x y : Coord d F) :
    (mirror v *ᵥ x) ⬝ᵥ (mirror v *ᵥ y) = (v ⬝ᵥ v)^2 * (x ⬝ᵥ y) := by
  rw [mirror_apply,mirror_apply,sub_dotProduct,dotProduct_sub,dotProduct_sub]
  simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul]
  rw [dotProduct_comm x v]
  ring

theorem mirror_base (j : A →+* F) (v : Coord d A) :
    (mirror v).map j = mirror (j ∘ v) := by
  ext i k
  simp [mirror,Matrix.one_apply,apply_ite j,← map_dot,two_smul,vecMulVec_apply]

variable [Algebra ℚ A] [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K}

namespace Path
variable (p : Path d q D e) (j : A →+* F)

theorem spin_dot (n : ℕ) (x y : Coord d F) :
    ((p.spin n).map j *ᵥ x) ⬝ᵥ ((p.spin n).map j *ᵥ y) =
      (j (p.weight n))^2 * (x ⬝ᵥ y) := by
  induction n with
  | zero =>
    have h : (1 : Matrix (Fin d) (Fin d) A).map j = 1 := by
      ext; simp [Matrix.one_apply,apply_ite j]
    rw [spin,h,one_mulVec,one_mulVec,weight,map_one,one_pow,one_mul]
  | succ n ih =>
    rw [spin,Matrix.map_mul,mirror_base,← mulVec_mulVec,← mulVec_mulVec,mirror_dot,
      ih,weight,map_mul,mul_pow,mul_assoc]
    rw [scaleAt,map_dot]

end Path
end Weyl.Jet.Infinite
