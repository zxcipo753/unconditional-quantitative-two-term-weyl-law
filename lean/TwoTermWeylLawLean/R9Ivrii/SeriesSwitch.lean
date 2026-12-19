module
public import TwoTermWeylLawLean.R9Ivrii.TransportParameter
import Mathlib.Tactic.Ring

/-! ## Switching the two arguments of a centered chord -/

@[expose] public section
noncomputable section
open PowerSeries
namespace Ivrii.Formal.Transport
variable {K L : Type} [Field K] [Field L]

def rev : PowerSeries K →+* PowerSeries K := rescale (-1)

theorem rev_zero (f : PowerSeries K) : constantCoeff (rev f) = constantCoeff f := by
  simp only [← coeff_zero_eq_constantCoeff_apply,rev,coeff_rescale,pow_zero,one_mul]

theorem rev_invol (f : PowerSeries K) : rev (rev f) = f := by
  rw [rev,rescale_rescale,neg_mul_neg,one_mul,rescale_one,RingHom.id_apply]

theorem rev_C (a : K) : rev (C a) = C a := by
  ext n
  rw [rev,coeff_rescale,coeff_C]
  split
  · next h => rw [h,pow_zero,one_mul]
  · rw [mul_zero]

theorem rev_X : rev (X : PowerSeries K) = -X := rescale_neg_one_X

theorem rev_derivative (f : PowerSeries K) : d⁄dX (rev f) = -rev (d⁄dX f) := by
  ext n
  rw [coeff_derivative,rev,coeff_rescale,map_neg,coeff_rescale,coeff_derivative,pow_succ]
  ring

theorem rev_horizontal (D : Derivation ℤ K K) (f : PowerSeries K) :
    horizontal D (rev f) = rev (horizontal D f) := by
  ext n
  rw [coeff_horizontal,rev,coeff_rescale,coeff_rescale,coeff_horizontal,Derivation.leibniz,
    Derivation.leibniz_pow,map_neg,Derivation.map_one_eq_zero,neg_zero,smul_zero,smul_zero,
    smul_zero,add_zero,smul_eq_mul]

variable [CharZero K] (f : L →+* K) (A B : Derivation ℤ L L)

theorem lift_even (a b : PowerSeries K) (ha : rev a = a) (hb : rev b = b) :
    let F := lift f A B (d⁄dX a) (d⁄dX b)
    ∀ z, rev (F z) = F z := by
  intro F
  have ha' : rev (d⁄dX a) = -d⁄dX a := by rw [← neg_eq_iff_eq_neg,← rev_derivative,ha]
  have hb' : rev (d⁄dX b) = -d⁄dX b := by rw [← neg_eq_iff_eq_neg,← rev_derivative,hb]
  apply lift_unique
  · intro z
    rw [rev_zero,lift_initial]
  · intro z
    simp only [F,rev_derivative,lift_equation,map_add,map_mul,ha',hb',neg_mul,neg_add,neg_neg]

def flow : L →+* PowerSeries K := lift f A 0 1 0

theorem flow_initial (z : L) : constantCoeff (flow f A z) = f z :=
  lift_initial _ _ _ _ _ z

theorem flow_vertical (z : L) : d⁄dX (flow f A z) = flow f A (A z) := by
  rw [flow,lift_equation,one_mul,zero_mul,add_zero]

theorem flow_linear {z : L} (h : A z = 1) : flow f A z = C (f z) + X := by
  apply derivative.ext
  · rw [flow_vertical,h,map_one,map_add,derivative_C,derivative_X,zero_add]
  · rw [flow_initial,map_add,constantCoeff_X,add_zero,constantCoeff_C]

theorem flow_horizontal (D : Derivation ℤ K K) (h : ∀ z, D (f z) = f (A z)) :
    ∀ z, horizontal D (flow f A z) = flow f A (A z) := by
  apply derivative_induction
  · intro z
    rw [center_horizontal,flow_initial,flow_initial,h]
  · intro n ih z
    rw [horizontal_commute,flow_vertical,flow_vertical]
    exact ih _

theorem flow_constant {z : L} (h : A z = 0) : flow f A z = C (f z) :=
  solve_constant f A 0 1 0 z h rfl

end Ivrii.Formal.Transport
