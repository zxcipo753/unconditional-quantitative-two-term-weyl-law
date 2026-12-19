module
public import TwoTermWeylLawLean.Upgrade58.ProfileMeasure

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Windows
open Upgrade58.NonlocalRobinTraceNorm
variable {d : ℕ} {N : ℝ → ℝ} {A B : ℝ}

def sample (d : ℕ) (N : ℝ → ℝ) (A : ℝ) (n : ℕ) (s : ℝ) :=
  (N (n+s) - A*(n:ℝ)^d)/(n:ℝ)^(d-1)

def Samples (d : ℕ) (N : ℝ → ℝ) (A B : ℝ) : Prop :=
  ∀ q : ℚ, Tendsto (fun n => sample d N A n q) atTop (𝓝 (A*(d*(q:ℝ))+B))

theorem samples (hd : 1 ≤ d) (h : twoTerms d N A B) : Samples d N A B := by
  intro q
  have ht := ((h.translate hd q).add h.tendsto_div_nhds_zero).add_const B
  rw [add_zero] at ht
  refine (ht.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp only [sample,Function.comp_apply]
  field_simp
  ring

theorem moving_ratio {r v : ℕ → ℝ} {s : ℝ} (hr : Tendsto r atTop atTop)
    (hv : Tendsto v atTop (𝓝 s)) :
    Tendsto (fun n => (r n+v n)/r n) atTop (𝓝 1) := by
  have h := (hv.div_atTop hr).const_add 1
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [hr.eventually (eventually_gt_atTop 0)] with i hi
  rw [add_div,div_self hi.ne']

theorem moving_power {r v : ℕ → ℝ} {s : ℝ} (hr : Tendsto r atTop atTop)
    (hv : Tendsto v atTop (𝓝 s)) (m : ℕ) :
    Tendsto (fun i => r i * (((r i+v i)/r i)^m - 1)) atTop (𝓝 (m*s)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := ih.add (hv.mul ((moving_ratio hr hv).pow m))
    rw [Nat.cast_succ,add_mul,one_mul]
    simp only [one_pow,mul_one] at h
    refine h.congr' ?_
    filter_upwards [hr.eventually (eventually_gt_atTop 0)] with i hi
    rw [pow_succ]
    field_simp
    ring

theorem Samples.moving (h : Samples d N A B) (hm : MonotoneOn N (Ioi 0))
    {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) {s : ℝ} {v : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 s)) :
    Tendsto (fun i => sample d N A (r i) (v i)) atTop (𝓝 (A*(d*s)+B)) := by
  have ht : Tendsto (fun i => (r i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hr
  have hc : Continuous (fun y : ℝ => A*(d*y)+B) := by fun_prop
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have he : ∀ᶠ y : ℝ in 𝓝[<] s, b < A*(d*y)+B :=
      (hc.continuousWithinAt (s:=Iio s) (x:=s)).eventually (lt_mem_nhds hb)
    obtain ⟨a,ha,he'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp he
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show a < s from ha)
    have hb' : b < A*(d*(q:ℝ))+B := he' ⟨hq,hq'⟩
    filter_upwards [((h q).comp hr).eventually (lt_mem_nhds hb'),hv.eventually
      (lt_mem_nhds hq'),ht.eventually (eventually_gt_atTop (-(q:ℝ)))] with i hi hi' hp
    change (q:ℝ) < v i at hi'
    refine hi.trans_le (div_le_div_of_nonneg_right (sub_le_sub ?_ le_rfl) (by positivity))
    exact hm (show 0 < (r i:ℝ)+q by linarith) (show 0 < (r i:ℝ)+v i by linarith)
      (add_le_add_right hi'.le _)
  · intro b hb
    have he : ∀ᶠ y : ℝ in 𝓝[>] s, A*(d*y)+B < b :=
      (hc.continuousWithinAt (s:=Ioi s) (x:=s)).eventually (gt_mem_nhds hb)
    obtain ⟨a,ha,he'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show s < a from ha)
    have hb' : A*(d*(q:ℝ))+B < b := he' ⟨hq,hq'⟩
    filter_upwards [((h q).comp hr).eventually (gt_mem_nhds hb'),hv.eventually
      (gt_mem_nhds hq),(ht.atTop_add hv).eventually (eventually_gt_atTop 0)] with i hi hi' hp
    change v i < (q:ℝ) at hi'
    change 0 < (r i:ℝ)+v i at hp
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right (sub_le_sub ?_ le_rfl)
      (by positivity)) hi
    exact hm hp (show 0 < (r i:ℝ)+q by linarith) (add_le_add_right hi'.le _)

end Weyl.Windows
