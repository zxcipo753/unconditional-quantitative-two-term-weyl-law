module
public import TwoTermWeylLawLean.R6Rows
public import TwoTermWeylLawLean.R6Strain

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}


open Windows
variable {l : ℝ}

theorem longitudinal_speed (hΩ : Domain Ω) (hl : 0 < d*l+2) : 0 < l+2 := by
  have hd : (2:ℝ) ≤ d := by exact_mod_cast hΩ.1
  nlinarith

theorem copies_rank (hΩ : Domain Ω) (w : Wall) (hl : 0 < d*l+2) (t : ℝ) {n : ℕ}
    (hn : n ∈ dimensions (clamped Ω 1) (mass Ω) (energy Ω 1) .closed
      ((t/Real.sqrt (l+2))^(2*1))) :
    d*n ∈ dimensions (mixed Ω w) (velocityMass Ω)
      (fun u => 2*strain Ω u + l*mass Ω (div u)) .closed (t^2) := by
  obtain ⟨v,hv⟩ := hn
  have hh : low Ω ((t/Real.sqrt (l+2))^2) v := hv
  refine ⟨copies v,fun z hz => ?_⟩
  dsimp only
  rw [copies_sum (row_smooth hh)]
  obtain ⟨hu,hm,he⟩ := row_bounds hΩ hh hz
  have hp := longitudinal_speed hΩ hl
  refine ⟨field_mixed hΩ hu w,hm,(elastic_upper hΩ hu hl).trans ?_⟩
  refine (mul_le_mul_of_nonneg_left he hp.le).trans_eq ?_
  rw [div_pow,Real.sq_sqrt hp.le,← mul_assoc,mul_div_cancel₀ _ hp.ne']

/-- Both mixed boundary conditions contain d independent copies of the
scalar clamped trials at the longitudinal speed. -/
theorem elastic_floor (hΩ : Domain Ω) (w : Wall) (hl : 0 < d*l+2) (t : ℝ) :
    (d:ℝ) * clampN Ω 1 .closed (t / Real.sqrt (l+2)) ≤ elasticCount Ω w l t := by
  let I := dimensions (clamped Ω 1) (mass Ω) (energy Ω 1) .closed ((t/Real.sqrt (l+2))^(2*1))
  have hi : 0 ∈ I := ⟨0,fun z hz => (hz (Subsingleton.elim _ _)).elim⟩
  have hh := Nat.sSup_mem (show I.Nonempty from ⟨0,hi⟩) (Clamped.bounded hΩ le_rfl .closed _)
  unfold clampN
  rw [← Nat.cast_mul]
  exact Nat.cast_le.mpr (le_csSup ((Strain.elastic hΩ w hl).1 .closed _) (copies_rank hΩ w hl t hh))

/-- A dimension-independent construction. The separate planar estimate
below uses two speeds and improves this coefficient when d = 2. -/
theorem elastic_lower (hΩ : Domain Ω) (w : Wall) (hl : 0 < d*l+2) {b : ℝ}
    (hb : b < (d:ℝ) * (a d * vol Ω) / (Real.sqrt (l+2))^d) :
    ∀ᶠ t : ℝ in atTop, b < elasticCount Ω w l t / t^d := by
  let s := Real.sqrt (l+2)
  have hs : 0 < s := Real.sqrt_pos.mpr (longitudinal_speed hΩ hl)
  have ht : Tendsto (fun t : ℝ => t/s) atTop atTop := tendsto_id.atTop_div_const hs
  have hh := (((clamped_limit hΩ le_rfl .closed).comp ht).const_mul (d:ℝ)).div_const (s^d)
  filter_upwards [hh.eventually (lt_mem_nhds hb),eventually_gt_atTop 0] with t hu hp
  refine lt_of_lt_of_le hu (le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
    (elastic_floor hΩ w hl t) (by positivity)))
  simp only [Function.comp_apply,div_pow]
  change (d:ℝ) * (clampN Ω 1 .closed (t/s) / (t^d / s^d)) / s^d =
    (d:ℝ) * clampN Ω 1 .closed (t/s) / t^d
  field_simp

end Weyl.Packets
