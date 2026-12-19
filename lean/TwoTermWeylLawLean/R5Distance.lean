module
public import TwoTermWeylLawLean.R5Weights
public import TwoTermWeylLawLean.WindowSystems

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Windows
open Upgrade58.NonlocalRobinTraceNorm
variable {d : ℕ} {N : ℝ → ℝ} {A B : ℝ}
variable {Ω D : Set (V d)} {σ : V d → ℝ} {S R : Spectrum d}

variable {M : ℝ → ℝ}

def discrepancy (d : ℕ) (N M : ℝ → ℝ) (n : ℕ) (s : ℝ) :=
  |N (n+s) - M (n+s)| / (n:ℝ)^(d-1)

def NearCounts (d : ℕ) (N M : ℝ → ℝ) :=
  Tendsto (fun n => ∫ s in Icc (-1:ℝ) 2, discrepancy d N M n s) atTop (𝓝 0)

theorem discrepancy_eq (A : ℝ) (n : ℕ) (s : ℝ) :
    discrepancy d N M n s = |sample d N A n s - sample d M A n s| := by
  simp only [sample,← sub_div,sub_sub_sub_cancel_right,abs_div,discrepancy,
    abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^(d-1))]

theorem near_of_laws (hd : 1 ≤ d) (hn : MonotoneOn N (Ioi 0)) (hm : MonotoneOn M (Ioi 0))
    (hN : twoTerms d N A B) (hM : twoTerms d M A B) : NearCounts d N M := by
  have hs := samples hd hN
  have ht := samples hd hM
  let u := fun n => sample d N A n
  let v := fun n => sample d M A n
  let D := Icc (-1:ℝ) 2
  have hu (s : ℝ) : Tendsto (fun n => u n s) atTop (𝓝 (model d A B s)) :=
    hs.moving hn tendsto_id tendsto_const_nhds
  have hv (s : ℝ) : Tendsto (fun n => v n s) atTop (𝓝 (model d A B s)) :=
    ht.moving hm tendsto_id tendsto_const_nhds
  have hi := (sample_mono hn A d (-1) 2).and (sample_mono hm A d (-1) 2)
  have hh : ∀ᶠ n in atTop, ∀ s ∈ D, |u n s - v n s| ≤ |model d A B 2 - model d A B (-1)| + 1 := by
    have ha := (hu 2).sub (hv (-1))
    have hb := (hv 2).sub (hu (-1))
    have hc : model d A B 2 - model d A B (-1) < |model d A B 2 - model d A B (-1)| + 1 :=
      lt_add_of_le_of_pos (le_abs_self _) one_pos
    filter_upwards [hi,ha.eventually (gt_mem_nhds hc),hb.eventually (gt_mem_nhds hc)]
      with n h h₁ h₂
    intro s hs'
    have he : (-1:ℝ) ≤ 2 := by norm_num
    have hl : (-1:ℝ) ∈ D := left_mem_Icc.mpr he
    have hr : (2:ℝ) ∈ D := right_mem_Icc.mpr he
    unfold u v at *
    rw [abs_le]
    constructor <;> linarith [h.1 hl hs' hs'.1,h.2 hl hs' hs'.1,h.1 hs' hr hs'.2,h.2 hs' hr hs'.2]
  unfold NearCounts
  simp_rw [discrepancy_eq A]
  rw [← integral_zero (μ:=volume.restrict D) (G:=ℝ)]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ => |model d A B 2 - model d A B (-1)| + 1) ?_ ?_
    (continuous_const.continuousOn.integrableOn_compact isCompact_Icc) ?_
  · filter_upwards [hi] with n h
    exact (((h.1.integrableOn_isCompact isCompact_Icc).sub
      (h.2.integrableOn_isCompact isCompact_Icc)).abs).aestronglyMeasurable
  · filter_upwards [hh] with n h
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs'
    rw [Real.norm_eq_abs,abs_abs]
    exact h s hs'
  exact Eventually.of_forall fun s => by
    simpa only [sub_self,abs_zero] using ((hu s).sub (hv s)).abs


end Weyl.Windows
