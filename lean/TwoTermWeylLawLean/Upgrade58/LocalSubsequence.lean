module
public import TwoTermWeylLawLean.Upgrade58.DiagonalTransfer
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet Real Asymptotics

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}


def diagGap (R S : Spectrum d) (c : Cut) (r : ℝ) (x : V d) :=
  (diagonal R c r x - diagonal S c r x)/r^(d-1)

theorem gap_l1 {hS : Realization Ω D T S} {hR : Realization Ω D U R}
    {c : Cut} (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in atTop, traceClose hS hR c r ε) :
    Tendsto (fun r => ∫ x, ‖diagGap R S c r x‖ ∂dx Ω) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h (ε/2) (half_pos hε),eventually_gt_atTop 0] with r hr hp
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun x => norm_nonneg _)]
  simp only [diagGap,norm_div,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < r^(d-1)),
    integral_div]
  exact lt_of_le_of_lt ((div_le_iff₀ (by positivity)).mpr (hr.l1 hp.le (half_pos hε).le))
    (half_lt_self hε)

theorem gap_in_measure {hS : Realization Ω D T S} {hR : Realization Ω D U R}
    {c : Cut} (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in atTop, traceClose hS hR c r ε)
    {ι : Type} {l : Filter ι} {u : ι → ℝ} (hu : Tendsto u l atTop) :
    TendstoInMeasure (dx Ω) (fun n => diagGap R S c (u n)) l 0 := by
  apply tendstoInMeasure_of_tendsto_eLpNorm (p:=1) one_ne_zero
  have hi (r) : Integrable (diagGap R S c r) (dx Ω) :=
    ((hR.integrable c r).sub (hS.integrable c r)).div_const _
  have he := ENNReal.tendsto_ofReal ((gap_l1 h).comp hu)
  rw [ENNReal.ofReal_zero] at he
  refine he.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [Function.comp_apply]
  rw [sub_zero,eLpNorm_one_eq_lintegral_eNorm (hi _).aestronglyMeasurable]
  exact ofReal_integral_norm_eq_lintegral_eNorm (hi _)

theorem local_subsequence (hΩ : Domain Ω) (hD : MeasurableSet D)
    (hS : Realization Ω D (constantOp Ω 0) S)
    (hc : mixedRemainder Ω D S .closed =o[atTop] (fun t : ℝ => t^(d-1)))
    (hl : ∀ᵐ x ∂dx Ω, LocalLaw S .closed x)
    (ht : U.IsSymmetric) (hR : Realization Ω D U R) (c : Cut)
    {u : ℕ → ℝ} (hu : Tendsto u atTop atTop) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ᵐ x ∂dx Ω,
      Tendsto (fun j => (diagonal R c (u (n j)) x - a d * u (n j)^d) /
        u (n j)^(d-1)) atTop (𝓝 0) := by
  have hg := gap_in_measure (fun _ hε => trace_of_local hΩ hD hS hc hl ht hR c hε) hu
  obtain ⟨n,hn,he⟩ := hg.exists_seq_tendsto_ae
  refine ⟨n,hn,?_⟩
  filter_upwards [he,hl] with x hx hy
  have hb := (constantOp_iff hD 0).mp hS
  have hh : LocalLaw S c x := (ordered_diagonal hb x).transfer (P := fun t => a d * t^d)
    (Q := fun t => t^(d-1)) (c := .closed) (by fun_prop) (by fun_prop) hy c
  have h₁ := hh.tendsto_div_nhds_zero.comp (hu.comp hn.tendsto_atTop)
  have h₂ := hx.add h₁
  simp only [Pi.zero_apply,zero_add] at h₂
  refine h₂.congr' (Eventually.of_forall fun i => ?_)
  simp only [diagGap,Function.comp_apply,← add_div,sub_add_sub_cancel]

end Weyl.Upgrade58.NonlocalRobinTraceNorm

