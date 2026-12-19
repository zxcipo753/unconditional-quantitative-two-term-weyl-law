module
public import TwoTermWeylLawLean.R6Planar

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}

open Windows
variable {U : Set (V 2)} {f g : Func 2}


theorem buckling_attained (hU : Domain U) {t : ℝ} (ht : 0 < t) :
    ∃ n ∈ dimensions (clamped U 2) (energy U 1) (energy U 2) .closed (t^2),
      bucklingN U t = n := by
  have hh := (Clamped.bounded hU le_rfl .closed _).mono (buckling_subset hU ht)
  exact ⟨_,Nat.sSup_mem ⟨0,0,fun z hz => (hz (Subsingleton.elim _ _)).elim⟩ hh,rfl⟩

theorem planar_speeds (hU : Domain U) (w : Wall) {l : ℝ} (hl : 0 < (2:ℕ)*l+2)
    {t : ℝ} (ht : 0 < t) :
    bucklingN U (t/Real.sqrt (l+2)) + bucklingN U t ≤ elasticCount U w l t := by
  obtain ⟨n,hn,he⟩ := buckling_attained hU
    (div_pos ht (Real.sqrt_pos.mpr (longitudinal_speed hU hl)))
  obtain ⟨m,hm,he'⟩ := buckling_attained hU ht
  rw [he,he']
  exact planar_rank hU w hl t hn hm

theorem planar_elastic_floor (hU : Domain U) (w : Wall) {l : ℝ} (hl : 0 < (2:ℕ)*l+2)
    {b : ℝ} (hb : b < a 2 * (1 + speedFactor 2 (Real.sqrt (l+2))) * vol U) :
    ∀ᶠ t : ℝ in atTop, b < elasticCount U w l t / t^2 := by
  let s := Real.sqrt (l+2)
  have hs : 0 < s := Real.sqrt_pos.mpr (longitudinal_speed hU hl)
  have ht : Tendsto (fun t : ℝ => t/s) atTop atTop := tendsto_id.atTop_div_const hs
  have hh := (((buckling_limit hU).comp ht).div_const (s^2)).add (buckling_limit hU)
  rw [show a 2 * vol U / s^2 + a 2 * vol U =
    a 2 * (1 + speedFactor 2 (Real.sqrt (l+2))) * vol U by unfold s speedFactor; ring] at hh
  filter_upwards [hh.eventually (lt_mem_nhds hb),eventually_gt_atTop 0] with t hu hp
  refine lt_of_lt_of_le hu (le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
    (planar_speeds hU w hl hp) (by positivity)))
  simp only [Function.comp_apply,div_pow]
  change bucklingN U (t/s) / (t^2/s^2) / s^2 + bucklingN U t / t^2 =
    (bucklingN U (t/s) + bucklingN U t) / t^2
  field_simp

end Weyl.Packets
