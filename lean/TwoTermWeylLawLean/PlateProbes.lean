module

public import TwoTermWeylLawLean.WeakRellich

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Plate
open Dirichlet Boundary

variable {d : ℕ} {Ω U : Set (V d)} {f : Func d}

/-- On the kernel of finitely many bulk moments, the gradient controls
the mass with an arbitrarily large prescribed constant. -/
theorem probes (hΩ : Domain Ω) {t : ℝ} (ht : 0 < t) :
    ∃ F : Finset (Space Ω), ∀ f : Func d, ContDiff ℝ ∞ f →
      (∀ g ∈ F, pair Ω f g = 0) → t * mass Ω f ≤ energy Ω 1 f := by
  obtain ⟨K,hK,hsub⟩ := (isCompactOperator_iff_image_closedBall_subset_compact _
    one_pos).mp (compact_value hΩ)
  let r := Real.sqrt (t+1)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨F,_,hf,hcover⟩ := finite_cover_balls_of_compact hK (inv_pos.mpr hr)
  refine ⟨hf.toFinset,fun f hs hz => ?_⟩
  obtain ⟨w,hw,he⟩ := smooth_data hΩ hs
  have hm := Clamped.mass_eq hw
  by_cases h : w = 0
  · rw [h,map_zero,norm_zero,zero_pow (by decide : 2 ≠ 0)] at hm
    rw [← hm,mul_zero]
    exact integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hn := norm_pos_iff.mpr h
  let a := ((‖w‖:ℝ):ℂ)⁻¹
  have ha : ‖a‖ = ‖w‖⁻¹ := by rw [show a = _ from rfl,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg hn.le]
  have hin : value Ω (a • w) ∈ K := hsub ⟨_,by
    rw [mem_closedBall_zero_iff,norm_smul,ha,inv_mul_cancel₀ hn.ne'],rfl⟩
  obtain ⟨g,hg,hg'⟩ := mem_iUnion₂.mp (hcover hin)
  have hz' : ⟪g,value Ω (a • w)⟫ = 0 := by
    rw [map_smul,inner_smul_right,inner_pair,pair_congr hw EventuallyEq.rfl,
      hz g (hf.mem_toFinset.mpr hg),mul_zero]
  have hb : ‖value Ω (a • w)‖ ≤ r⁻¹ := by
    rw [mem_ball,dist_comm,dist_eq_norm] at hg'
    apply le_of_sq_le_sq _ (by positivity)
    have hh := pow_le_pow_left₀ (norm_nonneg _) hg'.le 2
    rw [@norm_sub_sq ℂ _ _ _ _ _,hz',map_zero,mul_zero,sub_zero] at hh
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans hh
  rw [map_smul,norm_smul,ha,inv_mul_le_iff₀ hn,mul_comm,inv_mul_eq_div,
    le_div_iff₀ hr] at hb
  have hh := pow_le_pow_left₀ (by positivity) hb 2
  rw [mul_pow,hm,he,show r^2 = t+1 from Real.sq_sqrt (by positivity)] at hh
  linarith

end Weyl.Plate
