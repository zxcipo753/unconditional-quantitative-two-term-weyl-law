module
public import TwoTermWeylLawLean.R6Differentials

@[expose] public section
noncomputable section

open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]
variable [Algebra ℚ A] [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K}

namespace Path
variable (p : Path d q D e)


theorem at_center (hd : 1 ≤ d) (hq : 1 ≤ q) :
    e (curl D (p.form 1)).det ≠ 0 := by
  have hi : 1 ∈ Icc 1 q := ⟨le_rfl,hq⟩
  have hn := (p.turns e hi (p.turn 1 hi).ne').1
  apply invertible_of_regular
  intro x hx
  refine regular hd (p.posMap e 1) (p.velMap e 0) (e ∘ p.jump 1) (e ∘ p.u 0)
    hn (p.unit_dot e 0 (Nat.zero_le _)) (p.normal_map e hi)
    (p.unit_map e (Nat.zero_le _)) ?_ x ?_
  · intro z hz hw
    apply p.joint z
    · intro b
      simpa only [posMap,liftMatrix,mulVecLin_apply,mulVec,dotProduct,Matrix.map_apply,
        jac,Matrix.of_apply,mul_comm,Pi.zero_apply] using congrFun hz b
    intro b
    simpa only [velMap,liftMatrix,mulVecLin_apply,mulVec,dotProduct,Matrix.map_apply,
      jac,Matrix.of_apply,mul_comm,Pi.zero_apply] using congrFun hw b
  intro y
  specialize hx y
  rw [form,exterior p.commute,alternating_eval,sub_eq_zero] at hx
  exact hx

theorem nonsingular (hd : 1 ≤ d) (j : A →+* F) (hj : Function.Injective j)
    {i : ℕ} (hi : i ∈ Icc 1 q) : j (curl D (p.form i)).det ≠ 0 := by
  rw [p.conserved i hi]
  intro he
  have hh := hj (he.trans (map_zero j).symm)
  exact p.at_center hd (hi.1.trans hi.2) (by rw [hh,map_zero])

theorem nowhere_zero (hd : 2 ≤ d) {i : ℕ} (hi : i ∈ Icc 1 q) :
    p.form i ≠ 0 := by
  intro he
  have : Nonempty (Fin (2*(d-1))) := Fin.pos_iff_nonempty.mp (by omega)
  have hz : curl D (p.form 1) = 0 := by
    rw [← p.conserved i hi,he]
    ext; simp [curl]
  apply p.at_center (by omega) (hi.1.trans hi.2)
  rw [hz,Matrix.det_zero,map_zero]

theorem phase_rank (hd : 1 ≤ d) (j : A →+* F) (hj : Function.Injective j)
    {i : ℕ} (hi : i ∈ Icc 1 q) (x)
    (hp : p.posMap j i x = 0) (hu : p.velMap j i x = 0) : x = 0 := by
  have hh := p.nonsingular hd j hj hi
  rw [RingHom.map_det] at hh
  apply Matrix.vecMul_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hh))
  dsimp only
  rw [zero_vecMul]
  apply dotProduct_eq_zero_iff.mp
  intro y
  rw [← dotProduct_mulVec]
  change x ⬝ᵥ liftMatrix j (curl D (p.form i)) y = 0
  rw [p.outgoing hi,exterior p.commute,alternating_eval]
  change p.velMap j i x ⬝ᵥ p.posMap j i y - p.posMap j i x ⬝ᵥ p.velMap j i y = 0
  rw [hu,hp,zero_dotProduct,zero_dotProduct,sub_zero]

end Path
end Weyl.Jet.Infinite
