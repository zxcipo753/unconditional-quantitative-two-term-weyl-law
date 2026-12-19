module
public import TwoTermWeylLawLean.R10Adaptive
public import TwoTermWeylLawLean.R6Split

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Fringe
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Packets
variable {d : ℕ} {Ω D : Set (V d)} {S : Spectrum d} {φ : Func d}


theorem symbol_defect (hΩ : Domain Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {D : Set (V d)} {S : Spectrum d} (h : BasisFor Ω D 0 S)
      (c : Cut) (t : ℝ), 1 ≤ t → ∀ ξ : V d,
      |defect h 1 c t ξ| ≤ C / (1 + |‖ξ‖-radius t|) := by
  obtain ⟨C,hC,hc⟩ := tail hΩ
  refine ⟨C,hC,?_⟩
  intro D S h c t ht ξ
  unfold defect
  let L := (finite_below h c t).toFinset
  by_cases hi : ξ ∈ ball (0 : V d) (radius t)
  · rw [Packets.density,flat,indicator_of_mem hi,abs_of_nonpos (sub_nonpos.mpr (power_le hΩ h (φ:=1) contDiff_const ξ L)),
      neg_sub]
    rw [mem_ball,dist_zero_right] at hi
    have hr : rho ξ ≤ t := by
      simpa only [rho,radius_eq] using mul_le_mul_of_nonneg_left hi.le
        (by positivity : 0 ≤ 2*Real.pi)
    have ha : Tendsto (power h 1 ξ) atTop (𝓝 (mass Ω 1)) := packet_sum hΩ h (φ:=1) contDiff_const ξ
    refine le_of_tendsto (ha.sub_const (power h 1 ξ L)) ?_
    filter_upwards [eventually_ge_atTop L] with I hI
    have hf := Finset.sum_sdiff (show L ⊆ I from hI)
      (f:=fun j => ‖locF (vec h j) 1 ξ‖^2)
    change power h 1 ξ (I \ L) + power h 1 ξ L = power h 1 ξ I at hf
    rw [← hf,add_sub_cancel_right]
    apply hc h t ht
    intro j hj
    have hn := (Finset.mem_sdiff.mp hj).2
    refine Or.inr ⟨?_,hr⟩
    cases c <;> simp only [L,Set.Finite.mem_toFinset,below,mem_ofPred_eq,Cut.test] at hn <;> linarith
  rw [flat,indicator_of_notMem hi,sub_zero,abs_of_nonneg (show 0 ≤ Packets.density h 1 c t ξ from
    Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [mem_ball,dist_zero_right,not_lt] at hi
  have hr : t ≤ rho ξ := by
    simpa only [rho,radius_eq] using mul_le_mul_of_nonneg_left hi
      (by positivity : 0 ≤ 2*Real.pi)
  apply hc h t ht
  intro j hj
  refine Or.inl ⟨?_,hr⟩
  have hj' := (finite_below h c t).mem_toFinset.mp hj
  cases c <;> simp only [below,mem_ofPred_eq,Cut.test] at hj' <;> linarith

end Weyl.Fringe
