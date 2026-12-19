module
public import TwoTermWeylLawLean.R9Ivrii.PathReduction
public import TwoTermWeylLawLean.R9Ivrii.FullItinerary
public import TwoTermWeylLawLean.R9Ivrii.LieVariation
public import TwoTermWeylLawLean.R9Ivrii.AppendixA.RealSpecialization

/-! # Functions independent of the second group of coordinates -/
@[expose] public section
noncomputable section
open Set MvPowerSeries
namespace Ivrii.AppendixA.Diff
open Formal
open Transfer
variable {n q : ℕ}

def trim (n : ℕ) : Vars n → R n := Sum.elim (fun i => X (.inl i)) (fun _ => 0)

theorem trim_center (i : Vars n) : constantCoeff (trim n i) = 0 := by
  cases i <;> simp [trim]

theorem trim_left (f : R n) (i : Fin n) :
    pderiv (.inl i) (subst (trim n) f) = subst (trim n) (pderiv (.inl i) f) := by
  rw [subst_partial (hasSubst_of_constantCoeff_zero trim_center),Fintype.sum_sum_type]
  simp only [trim,Sum.elim_inl,Sum.elim_inr,map_zero,mul_zero,Finset.sum_const_zero,add_zero]
  rw [Finset.sum_eq_single i]
  · rw [pderiv_X_self,mul_one]
  · intro j _ h
    rw [pderiv_X_of_ne (show (Sum.inl j : Vars n) ≠ .inl i by simp [h]),mul_zero]
  · simp

theorem trim_fixed (f : R n) (h : ∀ i, pderiv (.inr i) f = 0) :
    subst (trim n) f = f := by
  apply eq_of_agreeThrough
  intro k
  induction k generalizing f with
  | zero => exact AgreeThrough.center (subst_center trim_center _)
  | succ k ih =>
    apply AgreeThrough.succ (subst_center trim_center _)
    rintro (i|i)
    · rw [trim_left]
      exact ih _ (fun j => by rw [partial_comm (.inr j),h,map_zero])
    · rw [subst_partial (hasSubst_of_constantCoeff_zero trim_center),h,Fintype.sum_sum_type]
      have hz (j : Fin n) : pderiv (.inr i) (X (.inl j) : R n) = 0 := pderiv_X_of_ne (by simp)
      simp only [trim,Sum.elim_inl,Sum.elim_inr,hz,map_zero,mul_zero,Finset.sum_const_zero,add_zero]
      exact AgreeThrough.refl _ _

end Ivrii.AppendixA.Diff
