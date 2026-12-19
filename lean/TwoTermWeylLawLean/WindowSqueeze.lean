module
public import TwoTermWeylLawLean.WindowMeans

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Windows
open Upgrade58.NonlocalRobinTraceNorm
variable {d : ℕ} {N : ℝ → ℝ} {A B : ℝ}

theorem mean_bracket {p q : ℝ} (hpq : p < q) {f : ℝ → ℝ} (hf : MonotoneOn f (Icc p q)) :
    (q-p)*f p ≤ (∫ s in Icc p q, f s) ∧ (∫ s in Icc p q, f s) ≤ (q-p)*f q := by
  have hi := hf.integrableOn_isCompact (μ:=volume) isCompact_Icc
  have he (y : ℝ) : (∫ _ in Icc p q, y) = (q-p)*y := by
    rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le hpq.le]
  rw [← he,← he]
  exact ⟨setIntegral_mono_on (continuous_const.continuousOn.integrableOn_compact isCompact_Icc) hi
    measurableSet_Icc (fun x hx => hf (left_mem_Icc.mpr hpq.le) hx hx.1),
    setIntegral_mono_on hi (continuous_const.continuousOn.integrableOn_compact isCompact_Icc)
      measurableSet_Icc (fun x hx => hf hx (right_mem_Icc.mpr hpq.le) hx.2)⟩

theorem Means.samples (h : Means d N A B) (hm : MonotoneOn N (Ioi 0)) : Samples d N A B := by
  intro q
  let y := (q:ℝ)
  let L := model d A B
  have hc : Tendsto (fun t : ℝ => L ((t+y)/2)) (𝓝 y) (𝓝 (L y)) := by
    have ht : Continuous (fun t : ℝ => L ((t+y)/2)) := by unfold L model; fun_prop
    simpa only [show (y+y)/2 = y by ring] using ht.tendsto y
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have hh := (hc.eventually (lt_mem_nhds hb)).filter_mono
      (nhdsWithin_le_nhds (s:=Iio y))
    obtain ⟨a,ha,ha'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hh
    obtain ⟨p,hp,hq⟩ := exists_rat_btwn (show a < y from ha)
    have hl : ((q:ℝ)-p)*b < (∫ s in Icc (p:ℝ) y, model d A B s) := by
      rw [model_integral _ _ hq.le]
      exact mul_lt_mul_of_pos_left (ha' ⟨hp,hq⟩) (sub_pos.mpr hq)
    have hq' : p < q := by exact_mod_cast (show (p:ℝ) < q from hq)
    filter_upwards [(h p q hq').eventually (lt_mem_nhds hl),sample_mono hm A d p y]
      with n hn he
    exact lt_of_mul_lt_mul_left (hn.trans_le (mean_bracket hq he).2) (sub_nonneg.mpr hq.le)
  · intro b hb
    have hh := (hc.eventually (gt_mem_nhds hb)).filter_mono
      (nhdsWithin_le_nhds (s:=Ioi y))
    obtain ⟨a,ha,ha'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hh
    obtain ⟨p,hq,hp⟩ := exists_rat_btwn (show y < a from ha)
    have hl : (∫ s in Icc y (p:ℝ), model d A B s) < ((p:ℝ)-q)*b := by
      rw [model_integral _ _ hq.le,add_comm y]
      exact mul_lt_mul_of_pos_left (ha' ⟨hq,hp⟩) (sub_pos.mpr hq)
    have hq' : q < p := by exact_mod_cast (show (q:ℝ) < p from hq)
    filter_upwards [(h q p hq').eventually (gt_mem_nhds hl),sample_mono hm A d y p]
      with n hn he
    exact lt_of_mul_lt_mul_left ((mean_bracket hq he).1.trans_lt hn) (sub_nonneg.mpr hq.le)

theorem means_iff (hd : 1 ≤ d) (hm : MonotoneOn N (Ioi 0)) :
    Means d N A B ↔ twoTerms d N A B :=
  ⟨fun h => (h.samples hm).full hd hm,fun h => (samples hd h).means hm⟩

end Weyl.Windows
