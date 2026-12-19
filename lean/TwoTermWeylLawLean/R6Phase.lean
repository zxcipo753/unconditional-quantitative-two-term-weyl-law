module
public import TwoTermWeylLawLean.R6Leakage
public import TwoTermWeylLawLean.R6Collar

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}


theorem leakage_limit (hΩ : Domain Ω) (hD : MeasurableSet D) (hσ : MemLp σ ⊤ (area Ω))
    (h : BasisFor Ω D σ S) (c : Cut) :
    Tendsto (fun t => leakage h c t / t^d) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact hb.trans_le (div_nonneg (integral_nonneg fun _ => abs_nonneg _) (by positivity))
  intro b hb
  have hp := coefficient_pos d
  obtain ⟨φ,ψ,hp',hs,hq,he,hm⟩ := small_packet hΩ (show 0 < b/(2*a d) by positivity)
  obtain ⟨B,hb'⟩ := leakage_bound hΩ h hp' hs hq he
  have hz : Tendsto (fun t : ℝ => B/t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have ha := ((robin_count hΩ hD hσ h c).sub_const (a d * vol Ω)).add
    ((hz.add_const (a d * mass Ω (φ-ψ))).const_mul 2)
  rw [sub_self,zero_add,zero_add] at ha
  have hd : 1 ≤ d := le_trans (by decide) hΩ.1
  filter_upwards [eventually_ge_atTop (1:ℝ),ha.eventually (gt_mem_nhds
    (show 2 * (a d * mass Ω (φ-ψ)) < b from by linarith [(lt_div_iff₀ (by positivity)).mp hm]))]
    with t ht hu
  have ht' := zero_lt_one.trans_le ht
  refine lt_of_le_of_lt ((div_le_div_of_nonneg_right (hb' c t ht) (by positivity)).trans_eq ?_) hu
  rw [show t^d = t^(d-1) * t by rw [← pow_succ,Nat.sub_add_cancel hd]]
  field_simp

end Weyl.Packets
