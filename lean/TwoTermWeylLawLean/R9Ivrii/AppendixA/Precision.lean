module
public import TwoTermWeylLawLean.R9Ivrii.AppendixA.ScaleSection

/-! # Multiplication error and detection by powers of the series parameter -/
@[expose] public section
noncomputable section
open Polynomial Filter Set
namespace Ivrii.AppendixA.Diff
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {A : Type} [Field A]

theorem precision (p q : PowerSeries A) (n : ℕ) :
    X ^ n ∣ PowerSeries.trunc n (p*q) - PowerSeries.trunc n p * PowerSeries.trunc n q := by
  rw [X_pow_dvd_iff]
  intro d hd
  rw [coeff_sub,PowerSeries.coeff_trunc,ite_eq_left hd,sub_eq_zero,
    PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc p q hd]
  rw [← Polynomial.coe_mul,Polynomial.coeff_coe]

theorem parameter_test (s : Scale K) (f : PowerSeries A → K)
    (hb : ∀ x, f x ∈ s.modr)
    (hm : ∀ x y, s.Tiny (f (x*y) - f x * f y))
    (ht : ∀ n : ℕ, ¬ s.Tiny (f (PowerSeries.X ^ n))) :
    ∀ x, s.Tiny (f x) → x = 0 := by
  intro x hx
  by_contra hn
  have he : x * PowerSeries.Inv_divided_by_X_pow_order hn =
      PowerSeries.X ^ x.order.toNat := by
    calc
      _ = (PowerSeries.X ^ x.order.toNat * PowerSeries.divXPowOrder x) *
          PowerSeries.Inv_divided_by_X_pow_order hn := by rw [PowerSeries.X_pow_order_mul_divXPowOrder]
      _ = _ := by rw [mul_assoc,PowerSeries.Inv_divided_by_X_pow_order_rightInv,mul_one]
  apply ht x.order.toNat
  rw [← he]
  simpa using (hm x (PowerSeries.Inv_divided_by_X_pow_order hn)).add (hx.mul (hb (PowerSeries.Inv_divided_by_X_pow_order hn)))

end Ivrii.AppendixA.Diff
