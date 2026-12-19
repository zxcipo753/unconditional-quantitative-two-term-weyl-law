module
public import TwoTermWeylLawLean.R6Forms

@[expose] public section
noncomputable section

open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]
theorem map_dot (j : A →+* F) (v w : Coord d A) :
    (j ∘ v) ⬝ᵥ (j ∘ w) = j (v ⬝ᵥ w) := by simp [dotProduct,map_sum]

variable [Algebra ℚ A] [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K}

namespace Path
variable (p : Path d q D e)


def posMap (j : A →+* F) (i : ℕ) := liftMatrix j (jac D (p.P i))
def velMap (j : A →+* F) (i : ℕ) := liftMatrix j (jac D (p.u i))
def jump (i : ℕ) := fun b => p.u (i-1) b - p.u i b

theorem unit_dot (j : A →+* F) (i : ℕ) (hi : i ≤ q) :
    (j ∘ p.u i) ⬝ᵥ (j ∘ p.u i) = 1 := by
  rw [map_dot,show p.u i ⬝ᵥ p.u i = 1 from p.unit i hi,map_one]

theorem momentum_eval (j : A →+* F) (v : Coord d A) (i : ℕ) (x : Coord (2*(d-1)) F) :
    (j ∘ v) ⬝ᵥ p.posMap j i x = (j ∘ momentum D (p.P i) v) ⬝ᵥ x := by
  unfold posMap liftMatrix
  rw [mulVecLin_apply,dotProduct_mulVec]
  congr 1
  funext a
  simp [vecMul,dotProduct,jac,momentum,map_sum]

theorem normal_map (j : A →+* F) {i : ℕ} (hi : i ∈ Icc 1 q) (x) :
    (j ∘ p.jump i) ⬝ᵥ p.posMap j i x = 0 := by
  have hn : momentum D (p.P i) (p.jump i) = 0 := funext (p.normal i hi)
  rw [p.momentum_eval,hn,show j ∘ (0 : Coord (2*(d-1)) A) = 0 by ext; simp,zero_dotProduct]

theorem unit_map (j : A →+* F) {i : ℕ} (hi : i ≤ q) (x) :
    (j ∘ p.u i) ⬝ᵥ p.velMap j i x = 0 := by
  unfold velMap liftMatrix
  rw [mulVecLin_apply,dotProduct_mulVec]
  suffices (j ∘ p.u i) ᵥ* (jac D (p.u i)).map j = 0 by rw [this,zero_dotProduct]
  funext a
  have hh := congrArg (D a) (p.unit i hi)
  rw [map_sum,Derivation.map_one_eq_zero] at hh
  simp only [Derivation.leibniz,smul_eq_mul,Finset.sum_add_distrib] at hh
  have hz : ∑ b, p.u i b * D a (p.u i b) = 0 := by
    exact (smul_eq_zero.mp (show (2:ℚ) • (∑ b, p.u i b * D a (p.u i b)) = 0 by
      rw [two_smul]; exact hh)).resolve_left (by norm_num)
  simpa [vecMul,dotProduct,jac,map_sum] using congrArg j hz

theorem turns (j : A →+* F) {i : ℕ} (hi : i ∈ Icc 1 q)
    (hn : j (p.jump i ⬝ᵥ p.jump i) ≠ 0) :
    (j ∘ p.jump i) ⬝ᵥ (j ∘ p.u (i-1)) ≠ 0 ∧
    (j ∘ p.jump i) ⬝ᵥ (j ∘ p.u i) ≠ 0 := by
  have h₁ := p.unit_dot j (i-1) ((Nat.sub_le _ _).trans hi.2)
  have h₂ := p.unit_dot j i hi.2
  have he : j ∘ p.jump i = j ∘ p.u (i-1) - j ∘ p.u i := by ext; simp [jump]
  rw [← map_dot,he,sub_dotProduct,dotProduct_sub,dotProduct_sub,h₁,h₂,
    dotProduct_comm (j ∘ p.u i)] at hn
  rw [he,sub_dotProduct,sub_dotProduct,h₁,h₂,dotProduct_comm (j ∘ p.u i)]
  constructor
  · intro h; apply hn; linear_combination 2*h
  intro h; apply hn; linear_combination -2*h

end Path
end Weyl.Jet.Infinite
