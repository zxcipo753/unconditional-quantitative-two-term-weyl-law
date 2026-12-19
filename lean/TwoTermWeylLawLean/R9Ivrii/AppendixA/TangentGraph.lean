module
public import TwoTermWeylLawLean.R9Ivrii.AppendixA.SliceFactor

/-! # Recovering a graph by a formal change of coordinates -/
@[expose] public section
noncomputable section
open Set MvPowerSeries
namespace Ivrii.AppendixA.Diff
open Formal
open Transfer
variable {n q : ℕ}

variable {x l : Fin n → R n} {y : R n}

theorem Tangent.graph (h : Tangent x l y) (c : Fin n → R n)
    (hc : ∀ i, constantCoeff (Sum.elim x c i) = 0)
    (hd : (centralMatrix (Sum.elim x c)).det ≠ 0) :
    ∃ H : MvPowerSeries (Fin n) ℝ, y = subst x H ∧ ∀ i, l i = subst x (pderiv i H) := by
  let φ := Sum.elim x c
  obtain ⟨ψ,hψ,h1,h2⟩ := mvPowerSeries_formal_inverse hc hd
  have he : subst ψ ∘ x = embedX n := funext fun i => h1 (.inl i)
  have ht := h.substitute hψ
  rw [he] at ht
  have hv (i : Fin n) : pderiv (.inr i) (subst ψ y) = 0 := by
    rw [ht _]
    exact Finset.sum_eq_zero fun j _ => by
      rw [embedX,pderiv_X_of_ne (by simp),mul_zero]
  obtain ⟨H,hH,hL⟩ := factor_horizontal _ hv
  have pull (f : R n) (g : MvPowerSeries (Fin n) ℝ)
      (hf : subst ψ f = subst (embedX n) g) : f = subst x g := by
    have hr := congrArg (subst φ) hf
    have hm : (fun i => subst φ (ψ i)) = X := funext h2
    have hx : (fun i => subst φ (embedX n i)) = x :=
      funext fun i => subst_X (hasSubst_of_constantCoeff_zero hc) (.inl i)
    rw [Formal.subst_subst hψ hc,hm,subst_self,Formal.subst_subst embedX_center hc,hx] at hr
    exact hr
  refine ⟨H,pull _ _ hH,fun i => pull _ _ ?_⟩
  rw [← hL,ht _,Finset.sum_eq_single i]
  · rw [embedX,pderiv_X_self,mul_one,Function.comp_apply]
  · intro j _ hj
    rw [embedX,pderiv_X_of_ne (show (Sum.inl j : Vars n) ≠ .inl i by simp [hj]),mul_zero]
  · simp

end Ivrii.AppendixA.Diff
