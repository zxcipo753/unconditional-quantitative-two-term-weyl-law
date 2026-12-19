module
public import TwoTermWeylLawLean.R9Ivrii.MixedInfinite
public import TwoTermWeylLawLean.R9Ivrii.PlanePatches

/-! ## Substitution by horizontal impact coordinates is injective -/

public section
noncomputable section
open MvPowerSeries Set
namespace Ivrii.Formal

variable {n : ℕ} {G : Graph n} {p u : V n}

theorem graph_derivative_lift (hf : Full p u) (hu : u ⬝ᵥ u = 1)
    (hg : G.Incident p) (ht : constantCoeff (u ⬝ᵥ G.normal p) ≠ 0) (j : Fin n) :
    ∃ w : Weights n, ∀ f : MvPowerSeries (Fin n) ℝ,
      vary w (subst (G.arg p) f) = subst (G.arg p) (pderiv j f) := by
  let i := G.axes (some j)
  let N := G.normal p
  let X : V n := Pi.single i 1 - N i • Pi.single (G.axes none) 1
  have hx : N ⬝ᵥ X = 0 := by
    rw [show X = _ - _ from rfl,dotProduct_sub,dotProduct_single_one,
      dotProduct_smul,dotProduct_single_one,smul_eq_mul]
    simp [N,Graph.normal]
  obtain ⟨w,hw,_⟩ := lift_motion hf hu hg ht hx (Y := 0) (dotProduct_zero _)
  have ha (k : Fin n) : vary w (G.arg p k) = if k = j then 1 else 0 := by
    rw [Graph.arg,map_sub,vary_const,sub_zero,
      show vary w (p (G.axes (some k))) = X (G.axes (some k)) from congrFun hw _]
    simp [X,i,Pi.single_apply]
  refine ⟨w,fun f => ?_⟩
  have he : vary w (subst (G.arg p) f) =
      ∑ k, subst (G.arg p) (pderiv k f) * vary w (G.arg p k) := by
    rw [vary_apply]
    simp_rw [subst_partial (Graph.admissible hg),Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [vary_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  simp [he,ha]

theorem graph_subst_injective (hf : Full p u) (hu : u ⬝ᵥ u = 1)
    (hg : G.Incident p) (ht : constantCoeff (u ⬝ᵥ G.normal p) ≠ 0) :
    Function.Injective (substAlgHom (Graph.admissible hg) :
      MvPowerSeries (Fin n) ℝ →ₐ[ℝ] R n) := by
  intro f g he
  rw [substAlgHom_apply,substAlgHom_apply] at he
  apply eq_of_agreeThrough
  intro k
  induction k generalizing f g with
  | zero =>
    apply AgreeThrough.center
    rw [← subst_center hg.1 f,← subst_center hg.1 g,he]
  | succ k ih =>
    apply AgreeThrough.succ
    · rw [← subst_center hg.1 f,← subst_center hg.1 g,he]
    intro j
    obtain ⟨w,hw⟩ := graph_derivative_lift hf hu hg ht j
    apply ih
    rw [← hw,← hw,he]

end Ivrii.Formal
