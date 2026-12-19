module
public import TwoTermWeylLawLean.R6Symplectic

@[expose] public section
noncomputable section

open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]

variable [Algebra ℚ A]

def jac (D : Fin n → Derivation ℚ A A) (P : Coord d A) : Matrix (Fin d) (Fin n) A :=
  Matrix.of fun i a => D a (P i)

def momentum (D : Fin n → Derivation ℚ A A) (P U : Coord d A) : Coord n A :=
  fun a => ∑ b, U b * D a (P b)

def curl (D : Fin n → Derivation ℚ A A) (f : Coord n A) : Matrix (Fin n) (Fin n) A :=
  Matrix.of fun a b => D a (f b) - D b (f a)

theorem exterior {D : Fin n → Derivation ℚ A A}
    (hc : ∀ i j x, D i (D j x) = D j (D i x)) (P U : Coord d A) :
    curl D (momentum D P U) = alternating (jac D P) (jac D U) := by
  ext i j
  simp only [curl,Matrix.of_apply,momentum,map_sum,Derivation.leibniz,smul_eq_mul,
    alternating,Matrix.sub_apply,Matrix.mul_apply,Matrix.transpose_apply,jac,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hc i j]
  ring

variable [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K}

namespace Path
variable (p : Path d q D e)

def form (i : ℕ) := momentum D (p.P i) (p.u (i-1))

theorem outgoing {i : ℕ} (hi : i ∈ Icc 1 q) :
    p.form i = momentum D (p.P i) (p.u i) := by
  funext a
  have hh := p.normal i hi a
  simp only [sub_mul,Finset.sum_sub_distrib,sub_eq_zero] at hh
  exact hh

theorem one_step {i : ℕ} (hi : i ∈ Icc 1 q) :
    let k := if i=q then 1 else i+1
    ∀ a, p.form k a - p.form i a = D a (p.l i) := by
  intro k a
  have he : p.u (k-1) = p.u i := by
    unfold k
    split
    · next h => rw [h]; exact p.close.symm
    simp
  rw [p.outgoing hi,p.flight_deriv _ hi]
  simp only [form,momentum,he,mul_sub,Finset.sum_sub_distrib]
  rfl

theorem conserved (i : ℕ) (hi : i ∈ Icc 1 q) : curl D (p.form i) = curl D (p.form 1) := by
  induction i with
  | zero => exact (Nat.not_succ_le_zero _ hi.1).elim
  | succ i ih =>
    by_cases hz : i = 0
    · subst i; rfl
    have hh : i < q := hi.2
    have hm : i ∈ Icc 1 q := ⟨by omega,hh.le⟩
    have h := p.one_step hm
    simp only [ite_eq_right hh.ne] at h
    rw [← ih hm]
    ext a b
    have ha := congrArg (D a) (h b)
    have hb := congrArg (D b) (h a)
    rw [map_sub,p.commute a b] at ha
    rw [map_sub] at hb
    simp only [curl,Matrix.of_apply]
    linear_combination ha - hb

end Path
end Weyl.Jet.Infinite
