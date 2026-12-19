module
public import TwoTermWeylLawLean.R7TruncatedL1
public import TwoTermWeylLawLean.R5Shared

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ ψ : Func d}

open Windows

variable {w : V d → ℝ}

theorem sharp_interior_L1 (hΩ : Domain Ω) (h : BasisFor Ω D σ S)
    (hl : LocalBlocks Ω S) (hw : ContDiff ℝ ∞ w) (hs : tsupport w ⊆ Ω) (c : Cut) :
    Tendsto (fun t => ∫ x, |w x * residual S c t x / t^(d-1)| ∂dx Ω) atTop (𝓝 0) := by
  have := finite_dx hΩ.2.2.2.1
  obtain ⟨B,hB,hb⟩ := local_L2 hΩ h hw hs
  refine truncation (C:=B^2) ?_ ?_ ?_ ?_
  · intro t
    exact square_int hΩ ((localized hΩ h hw hs c t).continuous.div_const _)
  · intro t
    exact (((localized hΩ h hw hs c t).continuous.div_const _).continuousOn.integrableOn_compact
      hΩ.2.2.2.1.isCompact_closure).mono_set subset_closure
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    have ht' := zero_lt_one.trans_le ht
    have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hb c t ht) 2
    rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),mul_pow] at hh
    simp only [div_pow,integral_div]
    exact (div_le_iff₀ (by positivity)).mpr hh
  filter_upwards [hl.full hΩ (ordered_diagonal h)] with x hx
  simpa only [residual,mul_zero,← mul_div_assoc] using
    ((hx c).tendsto_div_nhds_zero.const_mul (w x))

theorem sharp_interior_test (hΩ : Domain Ω) (h : BasisFor Ω D σ S)
    (hl : LocalBlocks Ω S) (hw : ContDiff ℝ ∞ w) (hs : tsupport w ⊆ Ω) :
    RealTests Ω D S w := by
  have hz (A : Set (V d)) : (∫ x in A, w x ∂area Ω) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_of_ae (wall_ae Ω)] with x hx
    exact image_eq_zero_of_notMem_tsupport (fun he => hx.2
      (hΩ.2.2.1.interior_eq.symm ▸ hs he))
  rw [RealTests,hz,hz,sub_zero,mul_zero]
  apply (isLittleO_iff_tendsto' (by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    exact fun h => False.elim ((show r^(d-1) ≠ 0 by positivity) h))).mpr
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ (sharp_interior_L1 hΩ h hl hw hs .closed)
  intro t
  have hi : Integrable w (dx Ω) := (hw.continuous.continuousOn.integrableOn_compact
    hΩ.2.2.2.1.isCompact_closure).mono_set subset_closure
  refine le_trans (le_of_eq ?_) (abs_integral_le_integral_abs
    (f:=fun x => w x * residual S .closed t x / t^(d-1)))
  simp only [residual,mul_sub,integral_div,integral_sub (real_int hΩ h hw.continuous t)
    (hi.mul_const _),integral_mul_const,bulkTest,Real.norm_eq_abs,zero_mul,sub_zero]
  ring_nf

end Weyl.Packets
