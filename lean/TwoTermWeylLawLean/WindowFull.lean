module
public import TwoTermWeylLawLean.WindowSamples

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Windows
open Upgrade58.NonlocalRobinTraceNorm
variable {d : ℕ} {N : ℝ → ℝ} {A B : ℝ}

theorem Samples.full (h : Samples d N A B) (hd : 1 ≤ d) (hm : MonotoneOn N (Ioi 0)) :
    twoTerms d N A B := by
  apply (isLittleO_iff_tendsto' (by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    exact fun h => False.elim ((show r^(d-1) ≠ 0 by positivity) h))).mpr
  refine tendsto_of_subseq_tendsto fun t ht => ?_
  let n := fun i => ⌊t i⌋₊
  let f := fun i => t i - (n i:ℝ)
  have hf : ∀ᶠ i in atTop, f i ∈ Icc (0:ℝ) 1 := by
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi
    exact ⟨sub_nonneg.mpr (Nat.floor_le hi.le),by
      unfold f n; linarith [Nat.lt_floor_add_one (t i)]⟩
  obtain ⟨s,_,p,hp,hv⟩ := isCompact_Icc.tendsto_subseq' hf.frequently
  have hr : Tendsto (n ∘ p) atTop atTop :=
    (tendsto_nat_floor_atTop.comp ht).comp hp.tendsto_atTop
  let r := fun i => (n (p i):ℝ)
  have hu : Tendsto r atTop atTop := tendsto_natCast_atTop_atTop.comp hr
  have hh := ((h.moving hm hr hv).sub ((moving_power hu hv d).const_mul A)).div
    ((moving_ratio hu hv).pow (d-1)) (by simp)
  have hh' := hh.sub_const B
  simp only [one_pow,div_one,add_sub_cancel_left,sub_self] at hh'
  refine ⟨p,hh'.congr' ?_⟩
  filter_upwards [hu.eventually (eventually_gt_atTop 0),
    (ht.comp hp.tendsto_atTop).eventually (eventually_gt_atTop 0)] with i hi hi'
  change 0 < t (p i) at hi'
  change ((N (r i + (f ∘ p) i) - A * r i ^ d) / r i ^ (d-1) -
    A * (r i * (((r i + (f ∘ p) i) / r i)^d - 1))) /
    (((r i + (f ∘ p) i) / r i) ^ (d-1)) - B = _
  rw [show r i + (f ∘ p) i = t (p i) by unfold r f; simp,
    div_pow,div_pow,show r i ^ d = r i^(d-1)*r i by rw [← pow_succ,Nat.sub_add_cancel hd]]
  field_simp
  ring

theorem samples_iff (hd : 1 ≤ d) (hm : MonotoneOn N (Ioi 0)) :
    Samples d N A B ↔ twoTerms d N A B := ⟨fun h => h.full hd hm,samples hd⟩

end Weyl.Windows
