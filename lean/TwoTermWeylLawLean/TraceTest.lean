module

public import TwoTermWeylLawLean.TraceStrip

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Boundary
open Dirichlet

variable {n : ℕ} {Ω K : Set (V (n+1))} {i : Fin (n+1)} {y : V (n+1)}

theorem smooth_cut {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {x : E} (b : ContDiffBump x) :
    ∃ (k : E → ℂ) (C : ℝ), 0 < C ∧ ContDiff ℝ ∞ k ∧
      tsupport k ⊆ closedBall x b.rOut ∧
      (∀ z ∈ closedBall x b.rIn, k z = 1) ∧
      (∀ z, ‖k z‖ ≤ 1) ∧ ∀ z, ‖fderiv ℝ k z‖ ≤ C := by
  let k := fun z => (b z : ℂ)
  have hs : ContDiff ℝ ∞ k := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hc : HasCompactSupport k := b.hasCompactSupport.comp_left
    (show Complex.ofReal 0 = 0 from rfl)
  obtain ⟨A,hA⟩ := (hs.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hc.fderiv ℝ)
  refine ⟨k,max 1 A,zero_lt_one.trans_le (le_max_left _ _),hs,?_,?_,?_,
    fun z => (hA z).trans (le_max_right _ _)⟩
  · exact (tsupport_comp_subset (g := Complex.ofReal) rfl (⇑b)).trans b.tsupport_eq.subset
  · intro z hz
    simp [k,b.one_of_mem_closedBall hz]
  · intro z
    simpa [k,abs_of_nonneg b.nonneg] using b.le_one (x := z)

theorem thin_cut (i : Fin (n+1)) (hk : IsCompact K) (hj : InjOn (proj i) K) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → ∃ (H : Plane n → ℝ) (b : Func (n+1)),
      Continuous H ∧ ContDiff ℝ ∞ b ∧ (∀ x ∈ K, b x = 1) ∧ (∀ x, ‖b x‖ ≤ 1) ∧
      (∀ x, r * ‖partialAt i b x‖ ≤ C) ∧
      ∀ x ∈ tsupport b, |x i - H (proj i x)| ≤ 2*r := by
  let B : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  obtain ⟨k,C,hC,hd,hs,h1,hn,hD⟩ := smooth_cut B
  refine ⟨C,hC,fun r hr => ?_⟩
  obtain ⟨H,hH,hx⟩ := smooth_height hk hj hr
  let F := fun x : V (n+1) => (x i - H (proj i x)) / r
  have hf : ContDiff ℝ ∞ F := by unfold F; fun_prop
  refine ⟨H,k ∘ F,hH.continuous,hd.comp hf,fun x h => h1 _ ?_,fun x => hn _,?_,?_⟩
  · rw [mem_closedBall_zero_iff,Real.norm_eq_abs]
    change |(x i - H (proj i x)) / r| ≤ 1
    rw [abs_div,abs_of_pos hr,div_le_one hr]
    exact hx x h
  · intro x
    have he : fderiv ℝ F x (axis i) = r⁻¹ := by
      have ht := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := x)).sub
        (((hH.differentiable (by simp) (proj i x)).hasFDerivAt).comp x
          (proj i).hasFDerivAt)
      rw [show F = r⁻¹ • (⇑(EuclideanSpace.proj (𝕜 := ℝ) i) - H ∘ ⇑(proj i)) by
        ext; simp [F,div_eq_inv_mul,EuclideanSpace.proj],(ht.const_smul r⁻¹).fderiv]
      change r⁻¹ * (axis i i - fderiv ℝ H (proj i x) (proj i (axis i))) = _
      rw [proj_axis,map_zero]; simp [axis]
    rw [partialAt,fderiv_comp x (hd.differentiable (by simp) _)
      (hf.differentiable (by simp) _),ContinuousLinearMap.comp_apply,he]
    refine (mul_le_mul_of_nonneg_left ((fderiv ℝ k (F x)).le_opNorm _) hr.le).trans ?_
    rw [norm_inv,Real.norm_of_nonneg hr.le,mul_left_comm,mul_inv_cancel₀ hr.ne',mul_one]
    exact hD _
  · intro x h
    have hsub : tsupport (k ∘ F) ⊆ F ⁻¹' closedBall 0 2 := by
      apply closure_minimal _ (isClosed_closedBall.preimage hf.continuous)
      exact fun z hz => hs (subset_tsupport k (show k (F z) ≠ 0 from hz))
    have hh : |(x i - H (proj i x)) / r| ≤ 2 := by
      simpa [F,mem_closedBall_zero_iff,abs_div] using (show F x ∈ closedBall 0 2 from hsub h)
    rwa [abs_div,abs_of_pos hr,div_le_iff₀ hr] at hh

end Weyl.Boundary
