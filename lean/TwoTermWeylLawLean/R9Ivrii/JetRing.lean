module
public import TwoTermWeylLawLean.R9Ivrii.CutTable
import Mathlib.Tactic.LinearCombination
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! ## The real jet ring and differentiation between successive orders -/

@[expose] public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n k : ℕ} {s t : R n}

def jetIdeal (n k : ℕ) : Ideal (R n) where
  carrier := {a | AgreeThrough k a 0}
  zero_mem' := AgreeThrough.refl 0 k
  add_mem' := by
    intro a b ha hb
    change AgreeThrough k (a+b) 0
    simpa only [add_zero] using (show AgreeThrough k a 0 from ha).add hb
  smul_mem' := by
    intro r a ha
    change AgreeThrough k (r*a) 0
    simpa only [mul_zero] using (AgreeThrough.refl r k).mul (show AgreeThrough k a 0 from ha)

abbrev JetRing (n k : ℕ) := R n ⧸ jetIdeal n k
def jet (k : ℕ) : R n →+* JetRing n k := Ideal.Quotient.mk _

theorem jet_eq_iff : jet k s = jet k t ↔ AgreeThrough k s t := by
  rw [jet,Ideal.Quotient.eq]
  change AgreeThrough k (s-t) 0 ↔ _
  simp only [AgreeThrough,map_sub,map_zero,sub_eq_zero]

theorem jet_center (he : jet k s = jet k t) : constantCoeff s = constantCoeff t := by
  simpa only [coeff_zero_eq_constantCoeff] using jet_eq_iff.mp he 0 (by simp)

theorem jet_down (he : jet (k+1) s = jet (k+1) t) : jet k s = jet k t :=
  jet_eq_iff.mpr fun i hi => jet_eq_iff.mp he i (Nat.le_succ_of_le hi)

theorem jet_partial (he : jet (k+1) s = jet (k+1) t) (i : Vars n) :
    jet k (pderiv i s) = jet k (pderiv i t) := by
  apply jet_eq_iff.mpr
  intro j hj
  rw [coeff_pderiv,coeff_pderiv,jet_eq_iff.mp he _ (by rw [map_add,Finsupp.degree_single]; omega)]

theorem jet_vary (he : jet (k+1) s = jet (k+1) t) (w : Weights n) :
    jet k (vary w s) = jet k (vary w t) := by
  rw [vary_apply,vary_apply,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul,map_mul,jet_partial he]

theorem jet_constant (he : ∀ w, jet k (vary w s) = 0) :
    jet (k+1) s = jet (k+1) (C (constantCoeff s)) := by
  apply jet_eq_iff.mpr
  apply AgreeThrough.succ (by simp)
  intro i
  apply jet_eq_iff.mp
  simpa [vary_apply,Pi.single_apply] using he (Pi.single i 1)

theorem jet_cancel {a b : JetRing n k} (hs : constantCoeff s ≠ 0)
    (he : jet k s * a = jet k s * b) : a = b := by
  have h := congrArg (jet k s⁻¹ * ·) he
  rwa [← mul_assoc,← mul_assoc,← map_mul,MvPowerSeries.inv_mul_cancel _ hs,map_one,
    one_mul,one_mul] at h

end Ivrii.Formal
