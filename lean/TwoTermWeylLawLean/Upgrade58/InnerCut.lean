module
public import TwoTermWeylLawLean.Upgrade58.WeightProfile
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet Real Asymptotics

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}


open Metric

theorem inner_cut (hΩ : Domain Ω) :
    ∃ L : ℝ, 0 < L ∧ ∀ t : ℝ, 0 < t → ∃ j : V d → ℝ, ContDiff ℝ ∞ j ∧
      (∀ x, |j x| ≤ 1) ∧ (∀ y ∈ frontier Ω, j y = 0) ∧
      (∀ x ∈ Ω, t ≤ sd Ω x → j x = 1) ∧ ∀ i x, |slope j i x| ≤ L/t := by
  let b : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  have h : ContDiff ℝ ∞ (⇑b) := b.contDiff
  obtain ⟨A,hA⟩ := (h.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (b.hasCompactSupport.fderiv ℝ)
  refine ⟨4*(|A|+1),by positivity,fun t ht => ?_⟩
  obtain ⟨f,hf,he,hd⟩ := distance_smooth Ω (show 0 < t/4 by positivity)
  let g := fun x => (4/t)*f x
  have hg : ContDiff ℝ ∞ g := contDiff_const.mul hf
  refine ⟨fun x => 1-b (g x),contDiff_const.sub (h.comp hg),?_,?_,?_,?_⟩
  · intro x
    rw [abs_of_nonneg (sub_nonneg.mpr b.le_one)]
    exact sub_le_self _ b.nonneg
  · intro y hy
    have he' := he y
    rw [infDist_zero_of_mem (outside_frontier hΩ.2.2.1 hy),sub_zero] at he'
    change 1 - b (g y) = 0
    rw [b.one_of_mem_closedBall,sub_self]
    rw [mem_closedBall_zero_iff,Real.norm_eq_abs]
    change |4/t*f y| ≤ 1
    rw [abs_mul,abs_of_pos (by positivity : 0 < 4/t)]
    exact (mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ 4/t)).trans_eq (by field_simp)
  · intro x hx hx'
    rw [sd_inside hx] at hx'
    have hh : g x ∉ Function.support (⇑b) := by
      rw [b.support_eq,mem_ball_zero_iff,Real.norm_eq_abs]
      apply not_lt_of_ge
      refine le_trans (b := g x) ?_ (le_abs_self _)
      change 2 ≤ 4/t*f x
      rw [div_mul_eq_mul_div,le_div_iff₀ ht]
      linarith [(abs_le.mp (he x)).1]
    change 1 - b (g x) = 1
    rw [Function.notMem_support.mp hh,sub_zero]
  · intro i x
    have h₁ : HasFDerivAt g ((4/t) • fderiv ℝ f x) x :=
      (hf.differentiable (by simp) x).hasFDerivAt.const_smul (4/t)
    have h₂ := ((h.differentiable (by simp) (g x)).hasFDerivAt.comp x h₁).const_sub 1
    unfold slope
    change |fderiv ℝ (fun z => 1 - (⇑b ∘ g) z) x (axis i)| ≤ _
    rw [h₂.fderiv]
    change |-(fderiv ℝ (⇑b) (g x) ((4/t) • fderiv ℝ f x (axis i)))| ≤ _
    rw [abs_neg,← Real.norm_eq_abs]
    refine ((fderiv ℝ (⇑b) (g x)).le_opNorm _).trans ?_
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 4/t)]
    have hm : ‖fderiv ℝ f x (axis i)‖ ≤ 1 := by
      simpa [axis] using ((fderiv ℝ f x).le_opNorm (axis i)).trans
        (mul_le_mul_of_nonneg_right (hd x) (norm_nonneg _))
    exact (mul_le_mul ((hA _).trans (show A ≤ |A|+1 by linarith [le_abs_self A]))
      (mul_le_of_le_one_right (by positivity) hm) (by positivity) (by positivity)).trans_eq (by ring)

end Weyl.Upgrade58.NonlocalRobinTraceNorm

