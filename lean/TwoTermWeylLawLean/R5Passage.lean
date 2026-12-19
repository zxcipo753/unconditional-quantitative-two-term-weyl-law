module
public import TwoTermWeylLawLean.R5Integrated
public import TwoTermWeylLawLean.R5SingleBlock

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Windows
open Upgrade58.NonlocalRobinTraceNorm
variable {d : ℕ} {N : ℝ → ℝ} {A B : ℝ}
variable {Ω D : Set (V d)} {σ : V d → ℝ} {S R : Spectrum d}

variable {τ : V d → ℝ}
open Boundary Dirichlet

theorem smooth_top (hΩ : Domain Ω) (hσ : ContDiff ℝ ∞ σ) : MemLp σ ⊤ (area Ω) := by
  obtain ⟨C,hC⟩ := hΩ.2.2.2.1.isCompact_closure.exists_bound_of_continuousOn
    hσ.continuous.continuousOn
  exact memLp_top_of_bound hσ.continuous.aestronglyMeasurable C
    ((wall_ae Ω).mono fun y hy => hC y (frontier_subset_closure hy))

theorem gap_profile (hΩ : Domain Ω) (hd : Partition Ω D)
    (hs : BasisFor Ω D 0 S) (hw : UnitWeights Ω D S) (hb : LocalBlocks Ω S)
    (hσ : ContDiff ℝ ∞ σ) (hr : BasisFor Ω D σ R) :
    Tendsto (fun n => ∫ x, ‖spanGap R S n x‖ ∂dx Ω) atTop (𝓝 0) := by
  have hD := hd.2.1.measurableSet
  obtain ⟨U,ht,_,hu⟩ := multiplier (smooth_top hΩ hσ)
  have hc := natural_count hs ((hw.positive hΩ hs hb).complex hΩ hs contDiff_const)
  exact span_l1 hΩ hs hr (fun _ he => trace_of_local hΩ hD
    ((constantOp_iff hD 0).mpr hs) hc ((localBlocks_iff hΩ hs).mp hb) ht
    ((multiplier_iff hD hu).mpr hr) .closed he)

theorem integrated_stops (hΩ : Domain Ω) (hd : Partition Ω D)
    (hs : BasisFor Ω D 0 S) (hw : UnitWeights Ω D S) (hb : LocalBlocks Ω S)
    (hσ : ContDiff ℝ ∞ σ) (hr : BasisFor Ω D σ R) :
    Stops (dx Ω) (spanGap R S) ↔ NoReentry Ω S R := by
  have hl := (localBlocks_iff hΩ hs).mp hb
  have hi (n) : Integrable (spanGap R S n) (dx Ω) :=
    (span_gap_integrable hΩ hs hr n).integral_prod_left
  constructor
  · intro h
    have hm : TendstoInMeasure (dx Ω) (spanGap R S) atTop 0 := by
      apply tendstoInMeasure_of_tendsto_eLpNorm (p:=1) one_ne_zero
      have he := ENNReal.tendsto_ofReal (gap_profile hΩ hd hs hw hb hσ hr)
      rw [ENNReal.ofReal_zero] at he
      refine he.congr fun n => ?_
      rw [sub_zero,eLpNorm_one_eq_lintegral_eNorm (hi n).aestronglyMeasurable]
      exact ofReal_integral_norm_eq_lintegral_eNorm (hi n)
    obtain ⟨p,hp,he⟩ := hm.exists_seq_tendsto_ae
    apply noReentry_of_local hl
    filter_upwards [hl,h.limit hp.tendsto_atTop he] with x hx hx'
    exact (relative_limit hΩ hs hr hx).mp hx'
  intro h
  have hD := hd.2.1.measurableSet
  obtain ⟨U,ht,_,hu⟩ := multiplier (smooth_top hΩ hσ)
  have hc := natural_count hs ((hw.positive hΩ hs hb).complex hΩ hs contDiff_const)
  have ht' := h.full hΩ hD ((constantOp_iff hD 0).mpr hs) hc hl ht ((multiplier_iff hD hu).mpr hr)
  apply stops_of_limit
  filter_upwards [hl,ht'] with x hx hx'
  exact (relative_limit hΩ hs hr hx).mpr (hx' .closed)


end Weyl.Windows
