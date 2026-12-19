module
public import TwoTermWeylLawLean.R8Speed
public import TwoTermWeylLawLean.R8Cycle

@[expose] public section
noncomputable section
open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n m : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]

variable [Algebra ℚ A] [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K}

namespace Path
variable (p : Path d q D e) (j : A →+* F)

def inclination (x : Coord (2*(d-1)) F) (i : ℕ) :=
  p.velMap j (i-1) x ⬝ᵥ p.posMap j i x

def breadth (x : Coord (2*(d-1)) F) (i : ℕ) :=
  p.posMap j i x ⬝ᵥ p.posMap j i x - ((j ∘ p.form i) ⬝ᵥ x)^2

theorem outgoing_inclination (x : Coord (2*(d-1)) F) (i : ℕ) :
    p.inclination j x i + p.bend j i x x = p.velMap j i x ⬝ᵥ p.posMap j i x := by
  rw [inclination,bend,sub_dotProduct]
  ring

theorem inclination_step (x : Coord (2*(d-1)) F) {i : ℕ} (hi : i ∈ Icc 1 q) :
    p.inclination j x (succQ q i) = p.inclination j x i + p.bend j i x x +
      j (p.l i)*p.speedSq j x i := by
  have he : p.u (succQ q i - 1) = p.u i := by
    unfold succQ
    split
    · next h => rw [h]; exact p.close.symm
    simp
  have hv : p.velMap j (succQ q i - 1) = p.velMap j i := by rw [velMap,he]; rfl
  rw [p.outgoing_inclination,inclination,hv,succQ,dotProduct_comm,sub_eq_iff_eq_add.mp
    (p.motion j x hi),add_dotProduct,add_dotProduct,smul_dotProduct,smul_dotProduct,
    p.unit_map j hi.2,smul_zero,add_zero,dotProduct_comm (p.posMap j i x),add_comm]
  rfl

theorem breadth_step (x : Coord (2*(d-1)) F) {i : ℕ} (hi : i ∈ Icc 1 q) :
    p.breadth j x (succQ q i) - p.breadth j x i =
      2*j (p.l i)*(p.inclination j x i + p.bend j i x x) +
        j (p.l i)^2*p.speedSq j x i := by
  have he := sub_eq_iff_eq_add.mp (p.motion j x hi)
  have hf := sub_eq_iff_eq_add.mp (p.rate_eq j x hi).symm
  rw [p.outgoing_inclination,breadth,breadth,succQ,he,hf,p.outgoing hi,
    ← p.momentum_eval,speedSq]
  simp only [dotProduct_add,add_dotProduct,dotProduct_smul,smul_dotProduct,
    smul_eq_mul,dotProduct_comm (p.posMap j i x) (p.velMap j i x),
    dotProduct_comm (p.posMap j i x) (j ∘ p.u i),
    dotProduct_comm (p.velMap j i x) (j ∘ p.u i),
    p.unit_map j hi.2,p.unit_dot j i hi.2]
  ring

end Path
end Weyl.Jet.Infinite
