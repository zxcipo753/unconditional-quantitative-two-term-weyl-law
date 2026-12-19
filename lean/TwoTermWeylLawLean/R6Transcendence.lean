module
public import TwoTermWeylLawLean.R6Pair

@[expose] public section
noncomputable section

open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]

open Polynomial

/-- Algebraicity over any ring of first integrals forces a zero
directional derivative, even when the direction takes values in a
larger field. No extension of the derivation to the field is needed. -/
theorem transcendence [CharZero A] [IsDomain A] (j : A →+* F) (hj : Function.Injective j)
    (r : A → F) (ha : ∀ a b, r (a+b) = r a + r b)
    (hm : ∀ a b, r (a*b) = j a * r b + j b * r a)
    (B : Subring A) (hb : ∀ a ∈ B, r a = 0)
    {z : A} (hz : r z ≠ 0) : Transcendental B z := by
  have hc (f : B[X]) : r (aeval z f) = j (aeval z (derivative f)) * r z := by
    induction f using Polynomial.induction_on with
    | C a =>
      rw [aeval_C,derivative_C,map_zero,map_zero,zero_mul]
      exact hb _ a.property
    | add f g h k =>
      rw [map_add,ha,h,k,map_add,map_add,map_add,add_mul]
    | monomial n a h =>
      rw [pow_succ,← mul_assoc,map_mul,aeval_X,hm,h,derivative_mul (g:=X),derivative_X,mul_one]
      simp only [map_add,map_mul,aeval_X]
      ring
  let rec hh (f : B[X]) (he : aeval z f = 0) : f = 0 := by
    by_cases h : f.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero h,aeval_C] at he
      have ht : f.coeff 0 = 0 := Subtype.ext he
      rw [eq_C_of_natDegree_eq_zero h,ht,map_zero]
    have hx := hc f
    rw [he,hb 0 B.zero_mem] at hx
    have hv := hj (((mul_eq_zero.mp hx.symm).resolve_right hz).trans (map_zero j).symm)
    exact False.elim (h (derivative_eq_zero.mp (hh _ hv)))
  termination_by f.natDegree
  decreasing_by exact natDegree_derivative_lt h
  rintro ⟨f,hf,he⟩
  exact hf (hh f he)

variable [Algebra ℚ A] [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K}

namespace Path
variable (p : Path d q D e)

variable (j : A →+* F) (x : Coord (2*(d-1)) F)

theorem rate_add (a b : A) :
    rate (D:=D) j x (a+b) = rate (D:=D) j x a + rate (D:=D) j x b := by
  simp [rate,dotProduct,map_add,add_mul,Finset.sum_add_distrib]

theorem rate_mul (a b : A) :
    rate (D:=D) j x (a*b) = j a * rate (D:=D) j x b + j b * rate (D:=D) j x a := by
  simp only [rate,dotProduct,Derivation.leibniz,smul_eq_mul,map_add,map_mul,
    add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]

def still (D : Fin (2*(d-1)) → Derivation ℚ A A) (j : A →+* F)
    (P : Coord (2*(d-1)) F →ₗ[F] Coord d F) : Subring A where
  carrier := {z | ∀ x, P x = 0 → rate (D:=D) j x z = 0}
  zero_mem' := by intro x _; simp [rate,dotProduct]
  one_mem' := by intro x _; simp [rate,dotProduct]
  add_mem' := by intro a b ha hb y hy; rw [rate_add,ha y hy,hb y hy,add_zero]
  neg_mem' := by
    intro a ha y hy
    have h := ha y hy
    simp only [rate,dotProduct,map_neg,neg_mul,Finset.sum_neg_distrib] at h ⊢
    rw [h,neg_zero]
  mul_mem' := by intro a b ha hb y hy; rw [rate_mul,ha y hy,hb y hy]; ring

end Path
end Weyl.Jet.Infinite
