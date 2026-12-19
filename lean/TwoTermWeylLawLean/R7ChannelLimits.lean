module
public import TwoTermWeylLawLean.R7Polarizations

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal ComplexConjugate

namespace Weyl.HalfSpace

variable {d p : ℕ}

/-- For the full form symbol take all tangential directions. At a
nonzero tangential covector the coclosed channel excludes that direction. -/
def forms (w : Wall) (d p : ℕ) (co : Bool) (N : ℝ) :=
  trace w (if co then d-2 else d-1) p * face d N

theorem forms_limit (hd : 2 ≤ d) (w : Wall) (p : ℕ) (co : Bool) :
    Tendsto (forms w d p co) atTop
      (𝓝 (w.sign * diffChoose (if co then d-2 else d-1) p * b d)) := by
  unfold forms
  rw [trace_eq]
  exact (face_limit hd).const_mul _

theorem trace_split (hd : 2 ≤ d) (w : Wall) (p : ℕ) (N : ℝ) :
    forms w d (p+1) false N = forms w d (p+1) true N + forms w d p true N := by
  simp only [forms,trace_eq,Bool.false_eq_true,ite_false,ite_true]
  rw [show d-1=d-2+1 by omega,diffChoose_pascal]
  ring

def shear (w : Wall) (d : ℕ) (c N : ℝ) :=
  forms w d 1 true N * speedFactor (d-1) c

def elastic (w : Wall) (d : ℕ) (cs cp N : ℝ) :=
  shear w d cs N + scalar w d N * speedFactor (d-1) cp

theorem shear_limit (hd : 2 ≤ d) (w : Wall) (cs : ℝ) :
    Tendsto (shear w d cs) atTop
      (𝓝 (w.sign * ((d:ℝ)-3) * b d * speedFactor (d-1) cs)) := by
  have h := forms_limit hd w 1 true
  rw [ite_eq_left rfl,degree_one_surface hd] at h
  exact h.mul_const _

theorem elastic_limit (hd : 2 ≤ d) (w : Wall) (cs cp : ℝ) :
    Tendsto (elastic w d cs cp) atTop
      (𝓝 (w.sign * b d * (((d:ℝ)-3) * speedFactor (d-1) cs + speedFactor (d-1) cp))) := by
  have h := (shear_limit hd w cs).add ((scalar_limit hd w).mul_const (speedFactor (d-1) cp))
  unfold elastic
  convert h using 2
  ring

theorem slip_limit (hd : 2 ≤ d) (cs : ℝ) :
    Tendsto (shear .neumann d cs) atTop
      (𝓝 (((d:ℝ)-3) * b d * speedFactor (d-1) cs)) := by
  simpa only [Wall.sign,one_mul] using shear_limit hd .neumann cs

theorem maxwell_zero (w : Wall) (N : ℝ) : forms w 3 1 true N = 0 := by
  norm_num [forms,trace_eq,diffChoose]

end Weyl.HalfSpace
