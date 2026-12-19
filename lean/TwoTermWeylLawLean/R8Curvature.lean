module
public import TwoTermWeylLawLean.R8JetGate

@[expose] public section
noncomputable section
open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n m : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]

variable [Algebra ℚ A] [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K}

namespace Path
variable (p : Path d q D e) (j : A →+* F)

def bend (i : ℕ) (x y : Coord (2*(d-1)) F) :=
  (p.velMap j i x - p.velMap j (i-1) x) ⬝ᵥ p.posMap j i y

def live (i : ℕ) := ∃ x y, p.bend e i x y ≠ 0

theorem bend_as_matrix (i : ℕ) (x y : Coord (2*(d-1)) F) :
    p.bend j i x y = - (liftMatrix j (jac D (p.jump i)) x ⬝ᵥ p.posMap j i y) := by
  have he : liftMatrix j (jac D (p.jump i)) x = p.velMap j (i-1) x - p.velMap j i x := by
    ext
    simp [liftMatrix,velMap,jac,mulVec,dotProduct,jump,sub_mul,Finset.sum_sub_distrib]
  rw [he,← neg_dotProduct,neg_sub,bend]

theorem normal_symmetry {i k : ℕ} (hn : momentum D (p.P k) (p.jump i) = 0)
    (x y : Coord (2*(d-1)) F) :
    liftMatrix j (jac D (p.jump i)) x ⬝ᵥ p.posMap j k y =
      liftMatrix j (jac D (p.jump i)) y ⬝ᵥ p.posMap j k x := by
  have he := exterior p.commute (p.P k) (p.jump i)
  rw [hn,show curl D (0 : Coord (2*(d-1)) A) = 0 by ext; simp [curl]] at he
  have hh := alternating_eval j (jac D (p.P k)) (jac D (p.jump i)) x y
  rw [← he,show liftMatrix j (0 : Matrix (Fin (2*(d-1))) (Fin (2*(d-1))) A) y = 0 by
    ext; simp [liftMatrix],dotProduct_zero,eq_comm,sub_eq_zero,
    dotProduct_comm (liftMatrix j (jac D (p.P k)) x)] at hh
  exact hh

theorem bend_symm {i : ℕ} (hi : i ∈ Icc 1 q) (x y : Coord (2*(d-1)) F) :
    p.bend j i x y = p.bend j i y x := by
  rw [p.bend_as_matrix,p.bend_as_matrix,
    p.normal_symmetry j (i:=i) (k:=i) (funext (p.normal i hi)) x y]

end Path
end Weyl.Jet.Infinite
