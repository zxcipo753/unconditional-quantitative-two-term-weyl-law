module
public import TwoTermWeylLawLean.R6Trial
public import TwoTermWeylLawLean.R6Moment

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}


variable {w : V d → ℝ}
theorem small_flat (hd : 0 < d) (m : ℝ) {t : ℝ} (ht : 0 < t) :
    Integrable (flat d m t) ∧ (∫ ξ, flat d m t ξ) = a d * m * t^d := by
  have h : 0 < radius t := div_pos (by linarith) (by positivity)
  unfold flat
  constructor
  · rw [integrable_indicator_iff measurableSet_ball]
    exact integrableOn_const measure_ball_lt_top.ne
  rw [integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul,measureReal_def,
    Measure.addHaar_ball_of_pos volume _ h,ENNReal.toReal_mul,finrank_euclideanSpace_fin,
    ENNReal.toReal_ofReal (by positivity),← measureReal_def,Windows.ball_unit hd]
  unfold a radius
  rw [div_pow]
  ring


theorem gradient_floor (hΩ : Domain Ω) (h : BasisFor Ω D σ S)
    (hw : ContDiff ℝ ∞ w) (hs : tsupport w ⊆ Ω) :
    ∃ b : ℝ, 0 < b ∧ ∀ (I : Finset ℕ) (z : Coefs I), ‖z‖ = 1 →
      1/2 ≤ mass Ω (trial S I w z) → b ≤ energy Ω 1 (trial S I w z) := by
  let M := mass Ω (fun x => (w x : ℂ))
  have hd : 0 < d := lt_of_lt_of_le (by decide) hΩ.1
  have ht : Tendsto (fun r : ℝ => a d * M * r^d) (𝓝[>] 0) (𝓝 0) := by
    have hz : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_pow hd.ne',mul_zero] using (hz.pow d).const_mul (a d * M)
  obtain ⟨r,hr,he⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
    (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)))).exists
  refine ⟨r^2/4,by positivity,fun I z hz hm => ?_⟩
  let f := trial S I w z
  have hf := clamped_trial hΩ h z hw hs 1
  obtain ⟨hi,hi'⟩ := Clamped.plancherel hΩ
    (bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 hf.1.continuous)
  obtain ⟨hj,hj'⟩ := Clamped.moment hΩ hf
  obtain ⟨hk,hk'⟩ := small_flat hd M hr
  have hl : r^2 * mass Ω f ≤ energy Ω 1 f + r^2 * (a d * M * r^d) := by
    rw [← hi',← hj',← hk',← integral_const_mul,← integral_const_mul,
      ← integral_add hj (hk.const_mul _)]
    refine integral_mono (hi.const_mul _) (hj.add (hk.const_mul _)) fun ξ => ?_
    dsimp only [Pi.add_apply]
    rw [frequency_eq,pow_one,flat]
    by_cases hb : ξ ∈ ball (0 : V d) (radius r)
    · rw [indicator_of_mem hb]
      exact (mul_le_mul_of_nonneg_left ((blend_estimate hΩ h z hz hw ξ).trans
        (power_le hΩ h (φ:=fun x => (w x : ℂ)) (Complex.ofRealCLM.contDiff.comp hw) ξ I))
        (sq_nonneg r)).trans (le_add_of_nonneg_left (by positivity))
    rw [indicator_of_notMem hb,mul_zero,add_zero]
    rw [mem_ball,dist_zero_right,not_lt] at hb
    have hu : r ≤ rho ξ := by
      simpa only [rho,radius_eq] using mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*Real.pi)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hu _) (by positivity)
  change 1/2 ≤ mass Ω f at hm
  change _ ≤ energy Ω 1 f
  linarith only [hl,mul_le_mul_of_nonneg_left hm (sq_nonneg r),mul_le_mul_of_nonneg_left he.le (sq_nonneg r)]

end Weyl.Packets
