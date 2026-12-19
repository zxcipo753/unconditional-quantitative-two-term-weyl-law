module
public import TwoTermWeylLawLean.R5Distance

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Windows
open Upgrade58.NonlocalRobinTraceNorm
variable {d : ℕ} {N : ℝ → ℝ} {A B : ℝ}
variable {Ω D : Set (V d)} {σ : V d → ℝ} {S R : Spectrum d}

variable {M : ℝ → ℝ}

theorem NearCounts.symm (h : NearCounts d N M) : NearCounts d M N := by
  unfold NearCounts discrepancy at *
  simpa only [abs_sub_comm (M _) (N _)] using h

theorem gap_strip (hn : MonotoneOn N (Ioi 0)) (hm : MonotoneOn M (Ioi 0))
    {p q : ℝ} (hl : -1 ≤ p) (hr : q ≤ 2) (hpq : p < q) (A : ℝ) (d : ℕ) :
    ∀ᶠ n in atTop, (q-p)*(sample d N A n p - sample d M A n q) ≤
      ∫ s in Icc (-1:ℝ) 2, discrepancy d N M n s := by
  filter_upwards [sample_mono hn A d (-1) 2,sample_mono hm A d (-1) 2] with n h₁ h₂
  have hs := Icc_subset_Icc hl hr
  have hi : IntegrableOn (discrepancy d N M n) (Icc (-1:ℝ) 2) := by
    simp_rw [show discrepancy d N M n = fun s => |sample d N A n s - sample d M A n s| from
      funext (discrepancy_eq A n)]
    exact ((h₁.integrableOn_isCompact isCompact_Icc).sub
      (h₂.integrableOn_isCompact isCompact_Icc)).abs
  have hc (z : ℝ) : (∫ _ in Icc p q, z) = (q-p)*z := by
    rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le hpq.le]
  rw [← hc]
  refine le_trans (setIntegral_mono_on
    (continuous_const.continuousOn.integrableOn_compact isCompact_Icc) (hi.mono_set hs)
    measurableSet_Icc ?_) (setIntegral_mono_set hi (Eventually.of_forall fun _ =>
      div_nonneg (abs_nonneg _) (by positivity)) (Eventually.of_forall fun _ h => hs h))
  intro s h
  rw [discrepancy_eq A]
  exact (sub_le_sub (h₁ ⟨hl,hpq.le.trans hr⟩ (hs h) h.1)
    (h₂ (hs h) ⟨hl.trans hpq.le,hr⟩ h.2)).trans (le_abs_self _)

theorem NearCounts.inside (h : NearCounts d N M)
    (hn : MonotoneOn N (Ioi 0)) (hm : MonotoneOn M (Ioi 0))
    (ht : Samples d M A B) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    Tendsto (fun n => sample d N A n s) atTop (𝓝 (model d A B s)) := by
  have hv (q : ℝ) : Tendsto (fun n => sample d M A n q) atTop (𝓝 (model d A B q)) :=
    ht.moving hm tendsto_id tendsto_const_nhds
  have hc : Continuous (model d A B) := by unfold model; fun_prop
  have hl := hs.1
  have hr := hs.2
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have hh := ((hc.tendsto s).eventually (lt_mem_nhds hb)).and
      (lt_mem_nhds (show (-1:ℝ) < s by linarith))
    obtain ⟨q,⟨hq,hl'⟩,hq'⟩ := (show ∀ᶠ q in 𝓝[<] s, (b < model d A B q ∧ -1 < q) ∧ q < s from
      (hh.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin).exists
    have he := (hv q).sub (h.symm.div_const (s-q))
    rw [zero_div,sub_zero] at he
    filter_upwards [he.eventually (lt_mem_nhds hq),gap_strip hm hn hl'.le
      (by linarith : s ≤ 2) hq' A d] with n h₁ h₂
    linarith only [h₁,(le_div_iff₀' (sub_pos.mpr hq')).mpr h₂]
  · intro b hb
    have hh := ((hc.tendsto s).eventually (gt_mem_nhds hb)).and
      (gt_mem_nhds (show s < (2:ℝ) by linarith))
    obtain ⟨q,⟨hq,hr'⟩,hq'⟩ := (show ∀ᶠ q in 𝓝[>] s, (model d A B q < b ∧ q < 2) ∧ s < q from
      (hh.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin).exists
    have he := (hv q).add (h.div_const (q-s))
    rw [zero_div,add_zero] at he
    filter_upwards [he.eventually (gt_mem_nhds hq),gap_strip hn hm
      (by linarith : -1 ≤ s) hr'.le hq' A d] with n h₁ h₂
    linarith only [h₁,(le_div_iff₀' (sub_pos.mpr hq')).mpr h₂]


end Weyl.Windows
