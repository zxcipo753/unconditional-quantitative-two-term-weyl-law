module
public import TwoTermWeylLawLean.Upgrade58.ShiftSqueeze
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet Real Asymptotics

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}


theorem Realization.ordered (h : Realization Ω D T S) (x : V d) :
    CutOrdered (fun c t => diagonal S c t x) := by
  intro c c' s t hs hst
  change diagonal S c s x ≤ diagonal S c' t x
  rw [diagonal_finite c s x (h.finite c s),diagonal_finite c' t x (h.finite c' t)]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j hj
    exact (h.finite c' t).mem_toFinset.mpr
      (below_subset S c c' hs hst ((h.finite c s).mem_toFinset.mp hj))
  · exact fun j _ _ => sq_nonneg _

/-- The exceptional set and subsequence are independent of the offset and cut. -/
theorem local_profile (hΩ : Domain Ω) (hD : MeasurableSet D)
    (hS : Realization Ω D (constantOp Ω 0) S)
    (hc : mixedRemainder Ω D S .closed =o[atTop] (fun t : ℝ => t^(d-1)))
    (hl : ∀ᵐ x ∂dx Ω, LocalLaw S .closed x)
    (ht : U.IsSymmetric) (hR : Realization Ω D U R)
    {u : ℕ → ℝ} (hu : Tendsto u atTop atTop) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ᵐ x ∂dx Ω,
      ∀ (c : Cut) (s : ℝ) (v : ℕ → ℝ), Tendsto v atTop (𝓝 s) →
        Tendsto (fun j => (diagonal R c (u (n j) + v j) x - a d * u (n j)^d) /
          u (n j)^(d-1)) atTop (𝓝 (a d * (d*s))) := by
  obtain ⟨n,hn,he⟩ := common_shifts (fun _ hε =>
    trace_of_local hΩ hD hS hc hl ht hR .closed hε) hu
  let t := u ∘ n
  have ht' : Tendsto t atTop atTop := hu.comp hn.tendsto_atTop
  refine ⟨n,hn,?_⟩
  filter_upwards [he,hl] with x hx hy
  intro c s v hv
  refine shift_squeeze ht' (hR.ordered x) (A:=a d) (d:=d) ?_ c hv
  intro q
  have hq := tendsto_atTop_add_const_right atTop (q:ℝ) ht'
  have h₀ : twoTerms d (fun r => diagonal S .closed r x) (a d) 0 := by
    simpa only [twoTerms,LocalLaw,zero_mul,sub_zero] using hy
  have h₁ := (h₀.translate (le_trans (by decide) hΩ.1) q).comp ht'
  have h₂ := hy.tendsto_div_nhds_zero.comp ht'
  have h₃ := (hx q).mul (((fixed_ratio q).pow (d-1)).comp ht')
  have hh := (h₃.add h₁).add h₂
  simp only [zero_mul,zero_add,add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [ht'.eventually (eventually_gt_atTop 0),hq.eventually (eventually_gt_atTop 0)]
    with j hj hj'
  change 0 < t j + q at hj'
  simp only [diagGap,Function.comp_apply,div_pow,t]
  unfold t at hj hj'
  simp only [Function.comp_apply] at hj hj'
  field_simp
  ring

end Weyl.Upgrade58.NonlocalRobinTraceNorm

