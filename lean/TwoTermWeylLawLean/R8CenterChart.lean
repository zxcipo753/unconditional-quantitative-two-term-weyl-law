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

theorem center_rank (hd : 1 ≤ d)
    {i : ℕ} (hi : i ∈ Icc 1 q) (x)
    (hp : p.posMap e i x = 0) (hu : p.velMap e i x = 0) : x = 0 := by
  have hh : e (curl D (p.form i)).det ≠ 0 := by
    rw [p.conserved i hi]
    exact p.at_center hd (hi.1.trans hi.2)
  rw [RingHom.map_det] at hh
  apply Matrix.vecMul_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hh))
  dsimp only
  rw [zero_vecMul]
  apply dotProduct_eq_zero_iff.mp
  intro y
  rw [← dotProduct_mulVec]
  change x ⬝ᵥ liftMatrix e (curl D (p.form i)) y = 0
  rw [p.outgoing hi,exterior p.commute,alternating_eval]
  change p.velMap e i x ⬝ᵥ p.posMap e i y - p.posMap e i x ⬝ᵥ p.velMap e i y = 0
  rw [hu,hp,zero_dotProduct,zero_dotProduct,sub_zero]

theorem center_pair (hd : 1 ≤ d)
    {i : ℕ} (hi : i ∈ Icc 1 q) (x)
    (ha : p.posMap e i x = 0) (hb : p.posMap e (if i=q then 1 else i+1) x = 0) :
    x = 0 := by
  have zero (k) (hk : p.posMap e k x = 0) : (e ∘ p.form k) ⬝ᵥ x = 0 := by
    rw [form,← p.momentum_eval,hk,dotProduct_zero]
  have hl := (p.length_pos i hi).ne'
  have hv := p.motion e x hi
  rw [p.rate_eq e x hi,zero _ ha,zero _ hb,ha,hb,sub_zero,sub_zero,zero_smul,add_zero] at hv
  exact p.center_rank hd hi x ha ((smul_eq_zero.mp hv.symm).resolve_left hl)


end Path
end Weyl.Jet.Infinite
