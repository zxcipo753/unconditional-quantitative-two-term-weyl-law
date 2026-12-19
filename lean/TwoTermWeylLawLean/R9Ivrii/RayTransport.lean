module
public import TwoTermWeylLawLean.R9Ivrii.RayODE
import Mathlib.Tactic.Ring

/-! ## The formal solution transports all field operations -/

@[expose] public section
noncomputable section
open PowerSeries
namespace Ivrii.Formal.Transport

variable {K L : Type} [Field K] [CharZero K] [Field L]
    (f : L →+* K) (A B : Derivation ℤ L L) (p q : PowerSeries K)

theorem solve_add (a b : L) :
    solve f A B p q (a+b) = solve f A B p q a + solve f A B p q b := by
  let F := solve f A B p q
  refine derivative_induction (f := fun z : L × L => F (z.1 + z.2))
    (g := fun z => F z.1 + F z.2) ?_ ?_ (a,b)
  · intro z
    simp only [F,initial,map_add]
  intro n ih z
  simp only [F,equation,map_add]
  have ha := (jet.refl n p).mul (ih (A z.1,A z.2))
  have hb := (jet.refl n q).mul (ih (B z.1,B z.2))
  simp only [F,mul_add] at ha hb
  rw [add_add_add_comm (p * _)]
  exact ha.add hb

theorem solve_mul (a b : L) :
    solve f A B p q (a*b) = solve f A B p q a * solve f A B p q b := by
  let F := solve f A B p q
  refine derivative_induction (f := fun z : L × L => F (z.1 * z.2))
    (g := fun z => F z.1 * F z.2) ?_ ?_ (a,b)
  · intro z
    simp only [F,initial,map_mul]
  intro n ih z
  have ha := (jet.refl n p).mul ((ih (z.1,A z.2)).add (ih (z.2,A z.1)))
  have hb := (jet.refl n q).mul ((ih (z.1,B z.2)).add (ih (z.2,B z.1)))
  simp only [F,Derivation.leibniz,smul_eq_mul,equation,solve_add]
  convert ha.add hb using 1
  unfold F
  ring

theorem solve_constant (a : L) (ha : A a = 0) (hb : B a = 0) :
    solve f A B p q a = C (f a) := by
  have h0 : solve f A B p q 0 = 0 := by
    have he := solve_add f A B p q 0 0
    rw [add_zero] at he
    exact (add_left_cancel (show solve f A B p q 0 + solve f A B p q 0 =
      solve f A B p q 0 + 0 by rw [← he,add_zero]))
  apply derivative.ext
  · rw [equation,ha,hb,h0,mul_zero,mul_zero,add_zero,derivative_C]
  · rw [initial,constantCoeff_C]

def lift : L →+* PowerSeries K where
  toFun := solve f A B p q
  map_zero' := by rw [solve_constant f A B p q 0 (map_zero _) (map_zero _),map_zero,map_zero]
  map_one' := by rw [solve_constant f A B p q 1 (Derivation.map_one_eq_zero _)
    (Derivation.map_one_eq_zero _),map_one,map_one]
  map_add' := solve_add f A B p q
  map_mul' := solve_mul f A B p q

theorem lift_initial (x : L) : constantCoeff (lift f A B p q x) = f x :=
  initial f A B p q x

theorem lift_equation (x : L) :
    d⁄dX (lift f A B p q x) = p * lift f A B p q (A x) + q * lift f A B p q (B x) :=
  equation f A B p q x

theorem lift_unique (g : L → PowerSeries K)
    (h0 : ∀ x, constantCoeff (g x) = f x)
    (he : ∀ x, d⁄dX (g x) = p * g (A x) + q * g (B x)) :
    ∀ x, g x = lift f A B p q x := by
  apply derivative_induction
  · intro x
    rw [h0,lift_initial]
  intro n ih x
  rw [he,lift_equation]
  exact ((jet.refl n p).mul (ih _)).add ((jet.refl n q).mul (ih _))

end Ivrii.Formal.Transport
