module
public import TwoTermWeylLawLean.R9Ivrii.ArcTransverse

/-! ## Restriction of a real polynomial to a line over an auxiliary ring

Both the value and first derivative formulas commute with specialization
of the base ring. This includes the residue homomorphism. -/

@[expose] public section
noncomputable section
open Polynomial
namespace Ivrii.Formal.NullArc

variable {I S A : Type} [CommRing S] [Algebra ℝ S] [CommRing A] [Algebra ℝ A]

def gradient (P : MvPolynomial I ℝ) (q : I → A) (i : I) : A :=
  MvPolynomial.aeval q (MvPolynomial.pderiv i P)

def restrict (x v : I → S) : MvPolynomial I ℝ →ₐ[ℝ] S[X] :=
  MvPolynomial.aeval fun i => C (x i) + X * C (v i)

theorem restrict_X (x v : I → S) (i : I) :
    restrict x v (MvPolynomial.X i) = C (x i) + X * C (v i) :=
  MvPolynomial.aeval_X _ _

theorem restrict_C (x v : I → S) (c : ℝ) :
    restrict x v (MvPolynomial.C c) = C (algebraMap ℝ S c) := by
  rw [restrict,MvPolynomial.aeval_C]
  rfl

variable {f : S →+* A} (hf : ∀ r, f (algebraMap ℝ S r) = algebraMap ℝ A r)
    {x v : I → S} {q w : I → A} {y : A}
    (hx : ∀ i, f (x i) + y * f (v i) = q i)
    (hv : ∀ i, f (v i) = w i)

include hf hx

theorem restrict_eval (P : MvPolynomial I ℝ) :
    eval₂ f y (restrict x v P) = MvPolynomial.aeval q P := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [restrict_C,eval₂_C,hf,MvPolynomial.aeval_C]
  | add p t hp ht => rw [map_add,eval₂_add,hp,ht,map_add]
  | mul_X p i hp =>
    rw [map_mul,eval₂_mul,hp,restrict_X,eval₂_add,eval₂_mul,eval₂_C,eval₂_C,
      eval₂_X,hx,map_mul,MvPolynomial.aeval_X]

include hv

theorem restrict_deriv [Fintype I] (P : MvPolynomial I ℝ) :
    eval₂ f y (derivative (restrict x v P)) = gradient P q ⬝ᵥ w := by
  classical
  induction P using MvPolynomial.induction_on with
  | C r => simp [gradient,dotProduct]
  | add p t hp ht =>
    rw [map_add,map_add,eval₂_add,hp,ht,← add_dotProduct]
    congr 1
    funext j
    simp [gradient]
  | mul_X p i hp =>
    rw [map_mul,derivative_mul,eval₂_add,eval₂_mul,eval₂_mul,hp,restrict_eval hf hx,
      restrict_eval hf hx,MvPolynomial.aeval_X,restrict_X,map_add,derivative_C,
      derivative_mul,derivative_C,derivative_X,one_mul,mul_zero,add_zero,zero_add,
      eval₂_C,hv]
    have he : gradient (p * MvPolynomial.X i) q =
        q i • gradient p q + MvPolynomial.aeval q p • Pi.single i (1 : A) := by
      funext j
      simp only [gradient,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_X,map_add,map_mul,
        MvPolynomial.aeval_X,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
      simp [eq_comm,mul_comm]
    rw [he,add_dotProduct,smul_dotProduct,smul_dotProduct,single_dotProduct,
      smul_eq_mul,smul_eq_mul,one_mul,mul_comm (q i)]

end Ivrii.Formal.NullArc
