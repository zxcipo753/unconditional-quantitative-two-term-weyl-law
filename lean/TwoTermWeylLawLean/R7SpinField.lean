module
public import TwoTermWeylLawLean.R7Incoming

@[expose] public section
noncomputable section

open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n m : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]
variable [Algebra ℚ A] [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K}

namespace Path
variable (p : Path d q D e)

variable (j : A →+* F) (hj : Function.Injective j)

include hj

theorem launch_field (hd : 1 ≤ d) (hq : 1 ≤ q) (v : Coord d F) :
    ∃ x, p.posMap j 1 x = 0 ∧ p.velMap j 0 x = v - ((j ∘ p.u 0) ⬝ᵥ v) • (j ∘ p.u 0) := by
  have hi : 1 ∈ Icc 1 q := ⟨le_rfl,hq⟩
  have hn := (p.turns j hi (by
    intro hz
    have h := hj (hz.trans (map_zero j).symm)
    exact (p.turn 1 hi).ne' ((congrArg e h).trans (map_zero e)))).1
  have hu := p.unit_dot j 0 (Nat.zero_le _)
  refine chart hd (p.posMap j 1) (p.velMap j 0) (j ∘ p.jump 1) (j ∘ p.u 0)
    (j ∘ p.u 0) (j ∘ p.u 0) hn (by rw [hu]; exact one_ne_zero) (p.normal_map j hi)
    (p.unit_map j (Nat.zero_le _)) (p.incoming_rank j hj hd hq) _ _ (dotProduct_zero _) ?_
  rw [dotProduct_sub,dotProduct_smul,hu,smul_eq_mul,mul_one,sub_self]

theorem spin_field (hd : 1 ≤ d) (hq : 1 ≤ q)
    (hs : ∀ x, p.posMap j 1 x = 0 → p.spinStill j x) :
    (p.spin q).map j = j (p.weight q) • (1 : Matrix (Fin d) (Fin d) F) := by
  have he (v : Coord d F) : (p.spin q).map j *ᵥ v = j (p.weight q) • v := by
    obtain ⟨x,hx,hu⟩ := p.launch_field j hj hd hq v
    have ha := p.fixed_velocity j x (hs x hx)
    rw [hu,mulVec_sub,mulVec_smul,p.fixed_ray j,smul_sub,smul_comm] at ha
    exact sub_left_inj.mp ha
  ext i k
  have hh := congrFun (he (Pi.single k 1)) i
  simpa only [mulVec_single_one,Matrix.smul_apply,Pi.smul_apply,Matrix.one_apply,
    Pi.single_apply,Matrix.col_apply,eq_comm] using hh


theorem odd_field (hd : 1 ≤ d) (ho : Odd q) :
    ∃ x, p.posMap j 1 x = 0 ∧ ¬ p.spinStill j x := by
  by_contra! hn
  have hs := p.spin_field j hj hd ho.pos hn
  have hv : p.spin q = p.weight q • (1 : Matrix (Fin d) (Fin d) A) := by
    ext i k
    apply hj
    have ht := congrArg (fun M : Matrix (Fin d) (Fin d) F => M i k) hs
    simpa [Matrix.one_apply,apply_ite j] using ht
  have hh := p.spin_det (le_refl q)
  rw [hv,det_smul,Fintype.card_fin,det_one,mul_one,map_pow,ho.neg_one_pow,neg_one_mul] at hh
  exact (pow_pos (p.weight_pos (le_refl q)) d).ne' (by linarith)

end Path
end Weyl.Jet.Infinite
