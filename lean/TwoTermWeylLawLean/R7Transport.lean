module
public import TwoTermWeylLawLean.R7Mirror

@[expose] public section
noncomputable section

open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n m : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]
variable [Algebra ℚ A] [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K}

namespace Path
variable (p : Path d q D e)

def scaleAt (i : ℕ) := p.jump i ⬝ᵥ p.jump i

def weight : ℕ → A
  | 0 => 1
  | n+1 => p.scaleAt (n+1) * weight n

def spin : ℕ → Matrix (Fin d) (Fin d) A
  | 0 => 1
  | n+1 => mirror (p.jump (n+1)) * spin n

def offset : ℕ → Coord d A
  | 0 => 0
  | n+1 => mirror (p.jump (n+1)) *ᵥ (offset n - p.weight n • p.P (n+1)) +
      p.weight (n+1) • p.P (n+1)

theorem step_spin {n : ℕ} (hn : n < q) :
    mirror (p.jump (n+1)) *ᵥ p.u n = p.scaleAt (n+1) • p.u (n+1) :=
  mirror_turn (v:=p.u n) (w:=p.u (n+1)) (p.unit n hn.le) (p.unit _ hn)

theorem spin_direction {n : ℕ} (hn : n ≤ q) :
    p.spin n *ᵥ p.u 0 = p.weight n • p.u n := by
  induction n with
  | zero => rw [spin,weight,one_mulVec,one_smul]
  | succ n ih =>
    rw [spin,← mulVec_mulVec,ih (by omega),mulVec_smul,p.step_spin hn,weight,
      smul_smul,mul_comm]

theorem weight_pos {n : ℕ} (hn : n ≤ q) : 0 < e (p.weight n) := by
  induction n with
  | zero => rw [weight,map_one]; exact zero_lt_one
  | succ n ih =>
    rw [weight,map_mul]
    exact mul_pos (p.turn (n+1) ⟨Nat.succ_pos _,hn⟩) (ih (by omega))

theorem spin_det {n : ℕ} (hn : n ≤ q) :
    e (p.spin n).det = (-1:K)^n * (e (p.weight n))^d := by
  induction n with
  | zero => simp [spin,weight]
  | succ n ih =>
    have h : e (p.jump (n+1) ⬝ᵥ p.jump (n+1)) ≠ 0 :=
      (p.turn _ ⟨Nat.succ_pos _,hn⟩).ne'
    rw [spin,det_mul,map_mul,mirror_det _ _ h,ih (by omega),weight,map_mul,mul_pow,pow_succ]
    unfold scaleAt
    ring

end Path
end Weyl.Jet.Infinite
