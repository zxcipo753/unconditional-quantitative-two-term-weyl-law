module
public import TwoTermWeylLawLean.R9Ivrii.SeriesDifferential
import Mathlib.Tactic.Ring

/-! ## Formal transport in a second parameter

Commuting source derivatives ensure compatibility of the two chain rules.
The initial parameter derivative is retained under the transport. -/

public section
noncomputable section
open PowerSeries
namespace Ivrii.Formal.Transport

variable {K L : Type} [Field K] [CharZero K] [Field L]
    {f : L →+* K} {A B : Derivation ℤ L L} {D : Derivation ℤ K K}

theorem parameter_rule (hc : ∀ x, A (B x) = B (A x)) (a b : PowerSeries K)
    (h : ∀ x, D (f x) = D (constantCoeff a) * f (A x) + D (constantCoeff b) * f (B x)) :
    let F := lift f A B (d⁄dX a) (d⁄dX b)
    ∀ x, horizontal D (F x) = horizontal D a * F (A x) + horizontal D b * F (B x) := by
  intro F
  let P := fun x => horizontal D a * F (A x) + horizontal D b * F (B x)
  have he (x : L) : d⁄dX (F x) = d⁄dX a * F (A x) + d⁄dX b * F (B x) :=
    lift_equation _ _ _ _ _ x
  apply derivative_induction
  · intro x
    simp only [F,center_horizontal,lift_initial,map_add,map_mul,h]
  intro n ih x
  let v := horizontal D (d⁄dX a) * F (A x) + horizontal D (d⁄dX b) * F (B x)
  have ht := (jet.refl n v).add
    (((jet.refl n (d⁄dX a)).mul (ih (A x))).add ((jet.refl n (d⁄dX b)).mul (ih (B x))))
  rw [horizontal_commute,he,map_add,Derivation.leibniz,Derivation.leibniz]
  convert ht using 1
  · simp only [v,smul_eq_mul]
    ring
  · simp only [v,map_add,Derivation.leibniz,smul_eq_mul,horizontal_commute,he,hc]
    ring

theorem transport_coords {a b : PowerSeries K} {x y : L}
    (h1 : A x = 1) (h2 : B y = 1) (h3 : A y = 0) (h4 : B x = 0)
    (hx : f x = constantCoeff a) (hy : f y = constantCoeff b) :
    let F := lift f A B (d⁄dX a) (d⁄dX b)
    F x = a ∧ F y = b := by
  intro F
  constructor
  · apply derivative.ext
    · simp only [F,lift_equation,h1,h4,map_one,map_zero,mul_one,mul_zero,add_zero]
    · exact (lift_initial _ _ _ _ _ _).trans hx
  · apply derivative.ext
    · simp only [F,lift_equation,h2,h3,map_one,map_zero,mul_one,mul_zero,zero_add]
    · exact (lift_initial _ _ _ _ _ _).trans hy

end Ivrii.Formal.Transport
