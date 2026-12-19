module
public import TwoTermWeylLawLean.R9Ivrii.PolynomialPencil

/-! ## The pencil derivative of a monic minimal polynomial has a scalar cofactor -/

@[expose] public section
noncomputable section
open Polynomial
namespace Ivrii.Formal

variable {K L : Type} [Field K] [Field L] {d e : Derivation ℤ K K}
    {A B : Derivation ℤ L L}

def pencilPolynomial (d e : Derivation ℤ K K) (p : K[X]) :=
  polyOp (fun _ : Unit => d) (fun _ => e) () p

theorem pencilPolynomial_degree (d e : Derivation ℤ K K) {p : K[X]} (hp : p.Monic) :
    (pencilPolynomial d e p).natDegree ≤ p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  rintro (_|i) hi
  · exact (Nat.not_lt_zero _ hi).elim
  rw [pencilPolynomial,polyOp,coeff_sub,coeffMap_coeff,coeff_X_mul,coeffMap_coeff,
    coeff_eq_zero_of_natDegree_lt hi,map_zero]
  change 0 - e (p.coeff i) = 0
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with h|h
  · rw [← h,coeff_natDegree,hp,Derivation.map_one_eq_zero,sub_zero]
  · rw [coeff_eq_zero_of_natDegree_lt h,map_zero,sub_zero]

theorem pencilPolynomial_map (f : K →+* L)
    (ha : ∀ x, A (f x) = f (d x)) (hb : ∀ x, B (f x) = f (e x)) (p : K[X]) :
    (pencilPolynomial d e p).map f = pencilPolynomial A B (p.map f) := by
  ext i
  cases i with
  | zero =>
    rw [coeff_map,pencilPolynomial,pencilPolynomial,polyOp_zero,polyOp_zero,coeff_map,ha]
  | succ i =>
    simp only [pencilPolynomial,polyOp,coeff_map,coeff_sub,coeff_X_mul,coeffMap_coeff,
      map_sub]
    exact congrArg₂ (· - ·) (ha _).symm (hb _).symm

theorem pencilPolynomial_eval {z : L} (hz : A z - z * B z = 0) (p : L[X]) :
    A (p.eval z) - z * B (p.eval z) = (pencilPolynomial A B p).eval z :=
  polyOp_eval (A := fun _ : Unit => A) (B := fun _ => B) (i := ()) (y := z) hz p

theorem pencil_minpoly [Algebra K L]
    (ha : ∀ x, A (algebraMap K L x) = algebraMap K L (d x))
    (hb : ∀ x, B (algebraMap K L x) = algebraMap K L (e x))
    {z : L} (hz : A z - z * B z = 0) (hm : IsAlgebraic K z) :
    ∃ c : K, pencilPolynomial d e (minpoly K z) = C c * minpoly K z := by
  let p := minpoly K z
  have hv : aeval z (pencilPolynomial d e p) = 0 := by
    have h : (p.map (algebraMap K L)).eval z = 0 := by
      rw [eval_map,← aeval_def]
      exact minpoly.aeval _ _
    rw [aeval_def,← eval_map,pencilPolynomial_map _ ha hb,← pencilPolynomial_eval hz,
      h,map_zero,map_zero,mul_zero,sub_zero]
  obtain ⟨q,hq⟩ := minpoly.dvd K z hv
  have h0 : p.Monic := minpoly.monic hm.isIntegral
  have he : pencilPolynomial d e p = p * q := hq
  have hl := pencilPolynomial_degree d e h0
  have hq0 : q.natDegree = 0 := by
    by_cases h : q = 0
    · rw [h,natDegree_zero]
    rw [he,natDegree_mul h0.ne_zero h] at hl
    omega
  exact ⟨q.coeff 0,he.trans ((mul_comm _ _).trans
    (congrArg (· * p) (eq_C_of_natDegree_eq_zero hq0)))⟩

end Ivrii.Formal
