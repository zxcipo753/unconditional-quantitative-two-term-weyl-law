module
public import TwoTermWeylLawLean.Upgrade58.WeightProfile
public import TwoTermWeylLawLean.Upgrade58.InnerCut
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet Real Asymptotics

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}


theorem matched_cuts (hΩ : Domain Ω) {a : ℝ} (ha : 0 < a) :
    ∃ A L : ℝ, 0 ≤ A ∧ ∀ r : ℝ, 0 < r → ∃ k w : V d → ℝ,
      ContDiff ℝ ∞ k ∧ ContDiff ℝ ∞ w ∧ (∀ x, 0 ≤ k x) ∧
      (∀ y ∈ frontier Ω, 1 ≤ k y) ∧ (∀ i x, |slope k i x| ≤ r*k x) ∧
      (∀ x, |w x| ≤ k x) ∧ (∀ i x, |slope w i x| ≤ L*r*k x) ∧
      (∀ y ∈ frontier Ω, w y = 0) ∧ (∀ x ∈ Ω, a/r ≤ sd Ω x → w x = k x) ∧
      (∫ x, w x^2 ∂dx Ω) ≤ A/r := by
  obtain ⟨A,hA,h⟩ := profile hΩ
  obtain ⟨L,hL,g⟩ := inner_cut hΩ
  refine ⟨A,1+L/a,hA,fun r hr => ?_⟩
  obtain ⟨k,hk,hn,hb,hs,hi⟩ := h r hr
  obtain ⟨j,hj,hj₁,hj₂,hj₃,hj₄⟩ := g (a/r) (by positivity)
  have hle (x) : |(j*k) x| ≤ k x := by
    rw [Pi.mul_apply,abs_mul,abs_of_nonneg (hn x)]
    exact mul_le_of_le_one_left (hn x) (hj₁ x)
  refine ⟨k,j*k,hk,hj.mul hk,hn,hb,hs,hle,?_,fun y hy => by simp [hj₂ y hy],
    fun x hx ht => by simp [hj₃ x hx ht],?_⟩
  · intro i x
    unfold slope
    rw [((hj.differentiable (by simp) x).hasFDerivAt.mul
      (hk.differentiable (by simp) x).hasFDerivAt).fderiv]
    change |j x*slope k i x + k x*slope j i x| ≤ _
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (hn x)]
    refine (add_le_add (mul_le_mul (hj₁ x) (hs i x) (abs_nonneg _) zero_le_one)
      (mul_le_mul_of_nonneg_left (hj₄ i x) (hn x))).trans_eq ?_
    field_simp
  · have hi' : Integrable (fun x => k x^2) (dx Ω) := by
      have hm := bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 (Complex.continuous_ofReal.comp hk.continuous)
      exact hm.norm.integrable_sq.congr (Eventually.of_forall fun x => by simp [sq_abs])
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) hi'
      (Eventually.of_forall fun x => ?_)).trans hi
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hle x) 2

end Weyl.Upgrade58.NonlocalRobinTraceNorm

