module
public import TwoTermWeylLawLean.R5Gate

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}


open Windows
variable {r : ℕ → ℝ} {N M : ℝ → ℝ}

def vanishes (d : ℕ) (r : ℕ → ℝ) (N : ℝ → ℝ) :=
  ∀ s ∈ ({-1,2} : Set ℝ), Tendsto (fun n => r n * sample d N (a d) n s) atTop (𝓝 0)

theorem span_zero (hn : MonotoneOn N (Ioi 0)) (hm : MonotoneOn M (Ioi 0))
    (hr : ∀ i, 0 ≤ r i) (ha : vanishes d r N) (hb : vanishes d r M) :
    Tendsto (fun n => r n * spanError d N M n) atTop (𝓝 0) := by
  have hl := ((ha (-1) (by simp)).sub (hb 2 (by simp))).abs
  have hu := ((ha 2 (by simp)).sub (hb (-1) (by simp))).abs
  have ht := (hl.add hu).const_mul (2-(-1:ℝ))
  simp only [sub_zero,abs_zero,add_zero,mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · exact Eventually.of_forall fun n => mul_nonneg (hr n) (integral_nonneg fun x =>
      div_nonneg (abs_nonneg _) (by positivity))
  filter_upwards [sample_mono hn (a d) d (-1) 2,sample_mono hm (a d) d (-1) 2] with n h₁ h₂
  have hc (z : ℝ) : (∫ _ in Icc (-1:ℝ) 2, z) = (2-(-1:ℝ))*z := by
    rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le (by norm_num)]
  unfold spanError
  rw [← integral_const_mul,← hc]
  have hi : IntegrableOn (discrepancy d N M n) (Icc (-1:ℝ) 2) := by
    rw [show discrepancy d N M n = fun s => |sample d N (a d) n s - sample d M (a d) n s| from
      funext (discrepancy_eq _ n)]
    exact ((h₁.integrableOn_isCompact isCompact_Icc).sub
      (h₂.integrableOn_isCompact isCompact_Icc)).abs
  refine setIntegral_mono_on (hi.const_mul _) (continuous_const.continuousOn.integrableOn_compact
    isCompact_Icc) measurableSet_Icc ?_
  intro s hs
  have hL : (-1:ℝ) ∈ Icc (-1:ℝ) 2 := by norm_num
  have hR : (2:ℝ) ∈ Icc (-1:ℝ) 2 := by norm_num
  rw [discrepancy_eq (a d),show r n * |sample d N (a d) n s - sample d M (a d) n s| =
      |r n * sample d N (a d) n s - r n * sample d M (a d) n s| by
        rw [← mul_sub,abs_mul,abs_of_nonneg (hr n)]]
  refine abs_le.mpr ⟨?_,?_⟩
  · exact le_trans (neg_le_neg (le_add_of_nonneg_right (abs_nonneg _)))
      ((neg_abs_le _).trans (sub_le_sub (mul_le_mul_of_nonneg_left (h₁ hL hs hs.1) (hr n))
        (mul_le_mul_of_nonneg_left (h₂ hs hR hs.2) (hr n))))
  exact (sub_le_sub (mul_le_mul_of_nonneg_left (h₁ hs hR hs.2) (hr n))
    (mul_le_mul_of_nonneg_left (h₂ hL hs hs.1) (hr n))).trans
      ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))

end Weyl.Packets
