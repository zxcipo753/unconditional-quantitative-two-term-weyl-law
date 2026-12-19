module
public import TwoTermWeylLawLean.R7LoopDerivative

@[expose] public section
noncomputable section

open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n m : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]
variable [Algebra ℚ A] [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K}

namespace Path
variable (p : Path d q D e)

theorem launch (hd : 1 ≤ d) (hq : 1 ≤ q) (v : Coord d K) :
    ∃ x, p.posMap e 1 x = 0 ∧ p.velMap e 0 x = v - ((e ∘ p.u 0) ⬝ᵥ v) • (e ∘ p.u 0) := by
  have hi : 1 ∈ Icc 1 q := ⟨le_rfl,hq⟩
  have hn := (p.turns e hi (p.turn 1 hi).ne').1
  have hu := p.unit_dot e 0 (Nat.zero_le _)
  refine chart hd (p.posMap e 1) (p.velMap e 0) (e ∘ p.jump 1) (e ∘ p.u 0)
    (e ∘ p.u 0) (e ∘ p.u 0) hn (by rw [hu]; exact one_ne_zero) (p.normal_map e hi)
    (p.unit_map e (Nat.zero_le _)) ?_ _ _ (dotProduct_zero _) ?_
  · intro z hz hw
    apply p.joint z
    · intro b
      simpa only [posMap,liftMatrix,mulVecLin_apply,mulVec,dotProduct,Matrix.map_apply,
        jac,Matrix.of_apply,mul_comm,Pi.zero_apply] using congrFun hz b
    intro b
    simpa only [velMap,liftMatrix,mulVecLin_apply,mulVec,dotProduct,Matrix.map_apply,
      jac,Matrix.of_apply,mul_comm,Pi.zero_apply] using congrFun hw b
  rw [dotProduct_sub,dotProduct_smul,hu,smul_eq_mul,mul_one,sub_self]

theorem spin_identity (hd : 1 ≤ d) (hq : 1 ≤ q)
    (hs : ∀ x, p.posMap e 1 x = 0 → p.spinStill e x) :
    (p.spin q).map e = e (p.weight q) • (1 : Matrix (Fin d) (Fin d) K) := by
  have he (v : Coord d K) : (p.spin q).map e *ᵥ v = e (p.weight q) • v := by
    obtain ⟨x,hx,hu⟩ := p.launch hd hq v
    have ha := p.fixed_velocity e x (hs x hx)
    rw [hu,mulVec_sub,mulVec_smul,p.fixed_ray e,smul_sub,smul_comm] at ha
    exact sub_left_inj.mp ha
  ext i k
  have hh := congrFun (he (Pi.single k 1)) i
  simpa only [mulVec_single_one,Matrix.smul_apply,Pi.smul_apply,Matrix.one_apply,
    Pi.single_apply,Matrix.col_apply,eq_comm] using hh

theorem odd_motion (hd : 1 ≤ d) (ho : Odd q) :
    ∃ x, p.posMap e 1 x = 0 ∧ ¬p.spinStill e x := by
  have hq : 1 ≤ q := ho.pos
  by_contra! hn
  have hh := p.spin_det (le_refl q)
  rw [RingHom.map_det] at hh
  change ((p.spin q).map e).det = _ at hh
  rw [p.spin_identity hd hq hn,det_smul,Fintype.card_fin,det_one,mul_one,
    ho.neg_one_pow,neg_one_mul] at hh
  exact (pow_pos (p.weight_pos (le_refl q)) d).ne' (by linarith)

end Path
end Weyl.Jet.Infinite
