module
public import TwoTermWeylLawLean.R9Wavelength
public import TwoTermWeylLawLean.R7InteriorMean
public import TwoTermWeylLawLean.R5ScalarForms

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Riesz
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Packets
variable {d : ℕ} {Ω D : Set (V d)} {T : Operator Ω} {S : Spectrum d}
  {w k : V d → ℝ} {r : ℝ}

structure Screen (Ω : Set (V d)) (k w : V d → ℝ) (r L : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ w
  bounded : ∀ x, |w x| ≤ 1
  zero : ∀ y ∈ frontier Ω, w y = 0
  loss : ∀ x, 1-w x^2 ≤ 4*k x^2
  cost : ∀ i x, |Upgrade58.NonlocalRobinTraceNorm.slope w i x| ≤ L*r*k x

open Upgrade58.NonlocalRobinTraceNorm in
theorem screens (Ω : Set (V d)) :
    ∃ L : ℝ, 0 < L ∧ ∀ (r : ℝ) (k : V d → ℝ), 0 < r → ContDiff ℝ ∞ k →
      (∀ x, 0 ≤ k x) → (∀ y ∈ frontier Ω, 1 ≤ k y) →
      (∀ i x, |Upgrade58.NonlocalRobinTraceNorm.slope k i x| ≤ r*k x) →
      ∃ w, Screen Ω k w r L := by
  let b : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  have h : ContDiff ℝ ∞ (⇑b) := b.contDiff
  obtain ⟨A,hA⟩ := (h.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (b.hasCompactSupport.fderiv ℝ)
  refine ⟨2*(|A|+1),by positivity,?_⟩
  intro r k hr hk hn hz hs
  let g := fun x => 2*k x
  refine ⟨(⇑b) ∘ g,h.comp (contDiff_const.mul hk),fun x => (abs_of_nonneg b.nonneg).le.trans
    b.le_one,?_,?_,?_⟩
  · intro y hy
    change b (g y) = 0
    apply Function.notMem_support.mp
    rw [b.support_eq,mem_ball_zero_iff,Real.norm_eq_abs]
    exact not_lt.mpr (le_trans (show (2:ℝ) ≤ g y by unfold g; linarith [hz y hy]) (le_abs_self _))
  · intro x
    by_cases hx : 2*k x ≤ 1
    · have he : g x ∈ closedBall (0:ℝ) b.rIn := by
        rw [mem_closedBall_zero_iff,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ g x from
          mul_nonneg (by norm_num) (hn x))]
        exact hx
      rw [Function.comp_apply,b.one_of_mem_closedBall he,one_pow,sub_self]
      positivity
    nlinarith [sq_nonneg (((⇑b) ∘ g) x)]
  · intro i x
    have h₁ : HasFDerivAt g ((2:ℝ) • fderiv ℝ k x) x :=
      (hk.differentiable (by simp) x).hasFDerivAt.const_smul (2:ℝ)
    have h₂ := (h.differentiable (by simp) (g x)).hasFDerivAt.comp x h₁
    unfold Upgrade58.NonlocalRobinTraceNorm.slope
    rw [h₂.fderiv,← Real.norm_eq_abs]
    refine ((fderiv ℝ (⇑b) (g x)).le_opNorm ((2:ℝ) • fderiv ℝ k x (axis i))).trans ?_
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),Real.norm_eq_abs]
    exact (mul_le_mul ((hA _).trans (show A ≤ |A|+1 by linarith [le_abs_self A]))
      (mul_le_mul_of_nonneg_left (hs i x) (by norm_num)) (by positivity)
      (by positivity)).trans_eq (by ring)

end Weyl.Riesz
