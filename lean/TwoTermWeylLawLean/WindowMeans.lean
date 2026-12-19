module
public import TwoTermWeylLawLean.WindowFull

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Windows
open Upgrade58.NonlocalRobinTraceNorm
variable {d : ℕ} {N : ℝ → ℝ} {A B : ℝ}

def model (d : ℕ) (A B s : ℝ) := A*(d*s)+B

def Means (d : ℕ) (N : ℝ → ℝ) (A B : ℝ) : Prop :=
  ∀ p q : ℚ, p < q →
    Tendsto (fun n => ∫ s in Icc (p:ℝ) (q:ℝ), sample d N A n s)
      atTop (𝓝 (∫ s in Icc (p:ℝ) (q:ℝ), model d A B s))

theorem sample_mono (hm : MonotoneOn N (Ioi 0)) (A : ℝ) (d : ℕ) (p q : ℝ) :
    ∀ᶠ n in atTop, MonotoneOn (sample d N A n) (Icc p q) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (-p))]
    with n hn
  intro x hx y hy he
  refine div_le_div_of_nonneg_right (sub_le_sub ?_ le_rfl) (by positivity)
  exact hm (show 0 < (n:ℝ)+x by linarith [hx.1]) (show 0 < (n:ℝ)+y by linarith [hy.1])
    (by linarith)

theorem Samples.means (h : Samples d N A B) (hm : MonotoneOn N (Ioi 0)) : Means d N A B := by
  intro p q hpq
  let L := model d A B
  let C := |L p| + |L q| + 1
  have h₁ : -C < A*(d*(p:ℝ))+B := by
    change -C < L p
    unfold C
    linarith [neg_le_abs (L p),abs_nonneg (L q)]
  have h₂ : A*(d*(q:ℝ))+B < C := by
    change L q < C
    unfold C
    linarith [le_abs_self (L q),abs_nonneg (L p)]
  have he := sample_mono hm A d p q
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (he.mono fun n hn => (hn.integrableOn_isCompact isCompact_Icc).aestronglyMeasurable)
    ?_ (continuous_const.continuousOn.integrableOn_compact isCompact_Icc) ?_
  · filter_upwards [he,(h p).eventually (lt_mem_nhds h₁),(h q).eventually (gt_mem_nhds h₂)]
      with n hn hl hu
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨hl.le.trans (hn (left_mem_Icc.mpr (hs.1.trans hs.2)) hs hs.1),
      (hn hs (right_mem_Icc.mpr (hs.1.trans hs.2)) hs.2).trans hu.le⟩
  · exact Eventually.of_forall fun s => h.moving hm tendsto_id (tendsto_const_nhds (x:=s))

theorem model_integral (p q : ℝ) (hpq : p ≤ q) :
    (∫ s in Icc p q, model d A B s) = (q-p) * model d A B ((p+q)/2) := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hpq]
  unfold model
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,integral_id,intervalIntegral.integral_const,smul_eq_mul]
  ring

end Weyl.Windows
