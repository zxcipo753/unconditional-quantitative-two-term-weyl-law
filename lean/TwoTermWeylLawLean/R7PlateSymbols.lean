module
public import TwoTermWeylLawLean.R7ClampedFace

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal ComplexConjugate

namespace Weyl.HalfSpace

variable {d p : ℕ}

/-- Normal symbols for the natural plate moment and shear, at
tangential frequency t and normal exponent z. -/
def moment (α t : ℝ) (z : ℂ) := z^2 - α * (t:ℂ)^2
def force (α t : ℝ) (z : ℂ) := z * (z^2 - (2-α) * (t:ℂ)^2)

def lower (α t : ℝ) := 1 - (1-α)*t^2
def upper (α t : ℝ) := 1 + (1-α)*t^2
def wave (t : ℝ) := Real.sqrt (1-t^2)
def evanescent (t : ℝ) := Real.sqrt (1+t^2)

open Complex

def total (f : ℂ → ℂ) (t : ℝ) (R c : ℂ) :=
  f (-(wave t * I)) + R * f (wave t * I) + c * f (-evanescent t)

theorem moment_eq (α : ℝ) {t : ℝ} (ht : t^2 < 1) (R c : ℂ) :
    total (moment α t) t R c =
      -(lower α t:ℂ) * (1+R) + c * upper α t := by
  have ha : (wave t : ℂ)^2 = 1 - (t:ℂ)^2 := by
    exact_mod_cast (Real.sq_sqrt (sub_nonneg.mpr ht.le))
  have hb : (evanescent t : ℂ)^2 = 1 + (t:ℂ)^2 := by
    exact_mod_cast (Real.sq_sqrt (by positivity : 0 ≤ 1+t^2))
  simp only [total,moment,neg_sq,mul_pow,ha,hb,I_sq,lower,upper]
  push_cast
  ring

theorem force_eq (α : ℝ) {t : ℝ} (ht : t^2 < 1) (R c : ℂ) :
    total (force α t) t R c =
      wave t * I * upper α t * (1-R) - c * evanescent t * lower α t := by
  have ha : (wave t : ℂ)^2 = 1 - (t:ℂ)^2 := by
    exact_mod_cast (Real.sq_sqrt (sub_nonneg.mpr ht.le))
  have hb : (evanescent t : ℂ)^2 = 1 + (t:ℂ)^2 := by
    exact_mod_cast (Real.sq_sqrt (by positivity : 0 ≤ 1+t^2))
  simp only [total,force,neg_sq,mul_pow,ha,hb,I_sq,lower,upper]
  push_cast
  ring

end Weyl.HalfSpace
