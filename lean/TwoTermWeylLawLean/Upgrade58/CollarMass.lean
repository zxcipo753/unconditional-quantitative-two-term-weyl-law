module
public import TwoTermWeylLawLean.Upgrade58.CollarGraph
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet Real Asymptotics

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}


def cutMass (Ω : Set (V d)) (k : Func d) (S : Spectrum d) (i : ℕ) : ℝ :=
  ∫ x, ‖k x‖^2 * ‖(S.φ i).f x‖^2 ∂dx Ω

theorem cut_nonneg (k : Func d) (i : ℕ) : 0 ≤ cutMass Ω k S i :=
  integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem small_collar (hΩ : Domain Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : V d → ℝ, ContDiff ℝ ∞ k ∧ (∀ y ∈ frontier Ω, k y = 1) ∧
      (∀ y, |k y| ≤ 1) ∧ (∫ x, k x ^ 2 ∂dx Ω) < ε := by
  have := finite_dx hΩ.2.2.2.1
  have hz : dx Ω (frontier Ω) = 0 := by
    rw [dx,Measure.restrict_apply isClosed_frontier.measurableSet,
      Set.disjoint_iff_inter_eq_empty.mp (show Disjoint (frontier Ω) Ω from Set.disjoint_left.mpr (fun _ hy => outside_frontier hΩ.2.2.1 hy)),measure_empty]
  obtain ⟨W,hw,ho,hm⟩ := (frontier Ω).exists_isOpen_lt_of_lt (μ := dx Ω)
    (ENNReal.ofReal ε) (by rw [hz]; exact ENNReal.ofReal_pos.mpr hε)
  obtain ⟨k,hk,hb,hs,he⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) ho
    isClosed_frontier hw
  have hn (y) : |k y| ≤ 1 := by
    have hy := hb (mem_range_self y)
    rw [abs_of_nonneg hy.1]; exact hy.2
  refine ⟨k,hk,fun y hy => (he y).mp hy,hn,?_⟩
  have hi : Integrable (fun y => k y ^ 2) (dx Ω) :=
    (bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1
      (Complex.ofRealCLM.continuous.comp hk.continuous)).norm.integrable_sq.congr
      (Eventually.of_forall fun y => by simp [sq_abs])
  have ht : (∫ x, k x^2 ∂dx Ω) ≤ ∫ x, W.indicator (fun _ => (1:ℝ)) x ∂dx Ω := by
    apply integral_mono hi ((integrable_const _).indicator ho.measurableSet)
    intro x
    by_cases hx : x ∈ W
    · rw [indicator_of_mem hx]
      simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hn x) 2
    · rw [indicator_of_notMem hx]
      change k x ^ 2 ≤ 0
      rw [Function.notMem_support.mp
        (show x ∉ Function.support k by rwa [hs])]
      norm_num
  rw [integral_indicator ho.measurableSet,setIntegral_const,smul_eq_mul,mul_one] at ht
  exact ht.trans_lt ((ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr
    hm |>.trans_eq (ENNReal.toReal_ofReal hε.le))

theorem mode_local_trace (hΩ : Domain Ω) (hS : Realization Ω D (constantOp Ω 0) S) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : Func d, ContDiff ℝ ∞ k → (∀ y ∈ frontier Ω, k y = 1) →
      (∀ y, ‖k y‖ ≤ 1) → ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ∀ t : ℝ, 1 ≤ t →
        ‖wallVector hS i‖^2 ≤ C * ((2*(S.μ i+1)+B)/t + t*cutMass Ω k S i) := by
  obtain ⟨C,hC,h⟩ := trace_bound hΩ
  obtain ⟨G,hg⟩ := bounded_trace hΩ
  have hs := hS.decomposition hΩ hg
    (show MixedForm G D (constantOp Ω 0) 1 (ContinuousLinearMap.id ℂ _) from by
      intro x y; simp [constantOp])
  refine ⟨C,hC,fun k hk h1 hb => ?_⟩
  obtain ⟨B,hB,he⟩ := cut_graph hΩ hk h1 hb
  refine ⟨B,hB,fun i t ht => ?_⟩
  let hv := (hS.1 i).1.choose
  let u : traceGraph Ω := ⟨_,mem_traceGraph hΩ hv.1⟩
  have hun : ‖u.val.1 none‖ = 1 := hs.orth.1 i
  have hug : ‖u.val.1‖^2 = S.μ i+1 := by
    have hz : ⟪u.val.1,u.val.1⟫ = ((S.μ i+1:ℝ):ℂ) * ⟪u.val.1 none,u.val.1 none⟫ :=
      hs.eigen i (insertField hΩ hg hv)
    rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,hun,
      ← RCLike.ofReal_pow] at hz
    rw [RCLike.ofReal_one,one_pow,mul_one] at hz
    exact Complex.ofReal_injective hz
  obtain ⟨w,hw,hw',hg'⟩ := he u
  have hn : ‖w.val.1 none‖^2 = cutMass Ω k S i := by
    rw [← L2_sq,cutMass]
    apply integral_congr_ae
    have hu : ⇑(u.val.1 none) =ᵐ[dx Ω] (S.φ i).f := hv.1.1.coeFn_toLp
    filter_upwards [hw',hu] with x hx hx'
    rw [hx,Pi.mul_apply,hx',norm_mul,mul_pow]
  rw [hun,one_pow,mul_one,hug] at hg'
  have hh := h w t ht
  rw [hw,hn] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (div_le_div_of_nonneg_right hg' (by linarith)) _) hC.le)

end Weyl.Upgrade58.NonlocalRobinTraceNorm

