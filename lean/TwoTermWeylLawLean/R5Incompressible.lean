module
public import TwoTermWeylLawLean.R5SlipShift

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Windows
open Upgrade58.NonlocalRobinTraceNorm
variable {d : ℕ} {N : ℝ → ℝ} {A B : ℝ}
variable {Ω D : Set (V d)} {σ : V d → ℝ} {S R : Spectrum d}

theorem slip_elastic (hΩ : Domain Ω) {l : ℝ} (hl : 0 < d*l+2) (t : ℝ) :
    slipCount Ω 0 t ≤ elasticCount Ω .neumann l t := by
  apply Nat.cast_le.mpr
  apply csSup_le_csSup' ((Strain.elastic hΩ .neumann hl).1 .closed _)
  rintro n ⟨u,hu⟩
  refine ⟨u,fun z hz => ?_⟩
  obtain ⟨ha,hm,he⟩ := hu z hz
  have hd : mass Ω (div (∑ i, z i • u i)) = 0 :=
    integral_eq_zero_of_ae (ha.2.mono fun _ hx => by simp [hx])
  refine ⟨ha.1,hm,?_⟩
  simpa only [Slip.constantEnergy,mul_one,zero_mul,hd,mul_zero,add_zero] using he

theorem leading (hd : 1 ≤ d) (h : twoTerms d N A B) (s : ℝ) :
    Tendsto (fun t : ℝ => N (t+s)/t^d) atTop (𝓝 A) := by
  have ht := ((h.translate hd s).add h.tendsto_div_nhds_zero).add_const B
  have hu := (ht.div_atTop tendsto_id).add_const A
  rw [zero_add] at hu
  refine hu.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht'
  simp only [id_eq]
  rw [show t^d = t^(d-1)*t by rw [← pow_succ,Nat.sub_add_cancel hd]]
  field_simp
  ring

/-- Incompressibility removes the longitudinal coefficient in the upper
bound, with no uniformity hypothesis in the Lamé parameter. -/
theorem slip_leading_upper (hΩ : Domain Ω) (he : ElasticMeans Ω)
    (r : ℝ) {b : ℝ} (hb : ((d:ℝ)-1)*a d*vol Ω < b) :
    ∀ᶠ t : ℝ in atTop, slipCount Ω r t / t^d < b := by
  have hd : 1 ≤ d := le_trans (by decide) hΩ.1
  have hh : Tendsto (fun l : ℝ => speedFactor d (Real.sqrt (l+2))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by omega : d ≠ 0)).comp
      (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_id)))
  have hlim := (((hh.const_add ((d:ℝ)-1)).const_mul (a d)).mul_const (vol Ω))
  rw [add_zero,mul_comm (a d)] at hlim
  obtain ⟨l,hp,hb'⟩ := ((eventually_gt_atTop 0).and (hlim.eventually (gt_mem_nhds hb))).exists
  have hl : 0 < d*l+2 := by positivity
  obtain ⟨K,_,hk⟩ := slip_shift hΩ
  have hx := ((((elastic_means hΩ).mp he) .neumann l hl) .closed).2
  have hh' := leading (N:=elasticCount Ω .neumann l)
    (A:=a d * (((d:ℝ)-1)+speedFactor d (Real.sqrt (l+2))) * vol Ω)
    (B:=Wall.neumann.sign*Weyl.b d * (((d:ℝ)-3)+speedFactor (d-1) (Real.sqrt (l+2))) * surf Ω)
    hd hx (K*|0-r|)
  filter_upwards [hk r,eventually_gt_atTop (0:ℝ),hh'.eventually (gt_mem_nhds hb')] with t ht hp' ht'
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    ((ht 0).trans (slip_elastic hΩ hl _)) (by positivity)) ht'


end Weyl.Windows
