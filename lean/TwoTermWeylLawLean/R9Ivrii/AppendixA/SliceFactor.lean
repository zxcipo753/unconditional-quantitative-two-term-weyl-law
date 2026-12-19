module
public import TwoTermWeylLawLean.R9Ivrii.AppendixA.GraphSlice

/-! # Factorization through horizontal coordinates with prescribed derivatives -/
@[expose] public section
noncomputable section
open Set MvPowerSeries
namespace Ivrii.AppendixA.Diff
open Formal
open Transfer
variable {n q : ℕ}

def embedX (n : ℕ) : Fin n → R n := fun i => X (.inl i)
theorem embedX_center (i : Fin n) : constantCoeff (embedX n i) = 0 := constantCoeff_X _

theorem factor_horizontal (f : R n) (h : ∀ i, pderiv (.inr i) f = 0) :
    ∃ H : MvPowerSeries (Fin n) ℝ, f = subst (embedX n) H ∧
      ∀ i, pderiv (.inl i) f = subst (embedX n) (pderiv i H) := by
  let s : Vars n → MvPowerSeries (Fin n) ℝ := Sum.elim X (fun _ => 0)
  have hs (i) : constantCoeff (s i) = 0 := by cases i <;> simp [s]
  let H := subst s f
  have hX := hasSubst_of_constantCoeff_zero (embedX_center (n := n))
  have hf : f = subst (embedX n) H := by
    have he : (fun i => subst (embedX n) (s i)) = trim n := by
      funext i
      cases i with
      | inl i => exact subst_X hX i
      | inr i => exact (substAlgHom_apply hX 0).symm.trans (map_zero _)
    unfold H
    rw [Formal.subst_subst hs embedX_center,he,trim_fixed _ h]
  refine ⟨H,hf,fun i => ?_⟩
  rw [hf,subst_partial hX,Finset.sum_eq_single i]
  · rw [embedX,pderiv_X_self,mul_one]
  · intro j _ hj
    rw [embedX,pderiv_X_of_ne (show (Sum.inl j : Vars n) ≠ .inl i by simp [hj]),mul_zero]
  · simp

variable {x l : Fin n → R n} {y : R n}

def Tangent (x l : Fin n → R n) (y : R n) : Prop :=
  ∀ j, pderiv j y = ∑ i, l i * pderiv j (x i)

theorem Tangent.substitute (h : Tangent x l y) {ψ : Vars n → R n}
    (hψ : ∀ i, constantCoeff (ψ i) = 0) :
    Tangent (subst ψ ∘ x) (subst ψ ∘ l) (subst ψ y) := by
  have hs := hasSubst_of_constantCoeff_zero hψ
  intro j
  simp only [Function.comp_apply,subst_partial hs,h _]
  simp only [← substAlgHom_apply hs,
    map_sum,map_mul,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

end Ivrii.AppendixA.Diff
