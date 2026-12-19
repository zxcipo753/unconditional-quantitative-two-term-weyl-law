module
public import TwoTermWeylLawLean.Upgrade58.MatchedCuts
public import TwoTermWeylLawLean.Upgrade58.CollarAbsorb
public import TwoTermWeylLawLean.Upgrade58.WallBudget
public import TwoTermWeylLawLean.Upgrade58.TailAbsorb
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet Real Asymptotics

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}


/-- Uniform cumulative trace estimate for the natural mixed realization. -/
theorem natural_mass (hΩ : Domain Ω) (hD : MeasurableSet D)
    (hS : Realization Ω D (constantOp Ω 0) S) : Cumulative hS := by
  have hs := (constantOp_iff hD 0).mp hS
  obtain ⟨C,a,hC,ha,hc⟩ := collar_absorb hΩ
  obtain ⟨A,L,hA,h⟩ := matched_cuts hΩ ha
  obtain ⟨B,hB,hb⟩ := wall_budget hΩ
  let H := 2+d*L^2
  have hH : 0 < H := by unfold H; positivity
  let F := C*H+1
  have hF : 0 < F := by unfold F; positivity
  have hf : 2*C*H ≤ F^2 := by unfold F; nlinarith [sq_nonneg (C*H)]
  have hu : 0 ≤ unitVolume d := measureReal_nonneg
  refine ⟨B*(2*C*F^d*unitVolume d*A),by positivity,?_⟩
  filter_upwards [hc,eventually_ge_atTop 1] with r hc' hr
  have hp := lt_of_lt_of_le zero_lt_one hr
  obtain ⟨k,w,hk,hw,hn,hk₁,hk₂,hw₁,hw₂,hz,he,hi⟩ := h r hp
  have hg (i) : Essential Ω (frontier Ω) (scaleField w (S.φ i)) := by
    refine ⟨(scaled hΩ hw (hs.1 i).1).1,?_⟩
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with y hy
    simp [scaleField,hz y hy]
  let v := fun i => liftField hΩ.2.2.1 hΩ.2.2.2.1 (hg i)
  have hv (i) : ⇑(incl Ω (v i)) =ᵐ[dx Ω] (scaleField w (S.φ i)).f :=
    incl_lift _ _ (hg i)
  let I := lowSet hS .closed r
  have hm (i) (hi : i ∈ I) := in_low hS .closed r hi
  let m := fun i => mass Ω (scaleField k (S.φ i)).f
  have h₁ : (∑ i ∈ I, m i) ≤ C*(∑ i ∈ I, ‖incl Ω (v i)‖^2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => hc' (hs.1 i) (hm i hi) hk hn hk₂ _ ?_
    filter_upwards [hv i,ae_restrict_mem hΩ.2.2.1.measurableSet] with x hx hx' ht
    rw [hx]
    simp only [scaleField,he x hx' ht]
  have h₂ : (∑ i ∈ I, ‖v i‖^2) ≤ H*r^2*(∑ i ∈ I, m i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi =>
      energy_budget hΩ (hs.1 i) hr (hm i hi) hk.continuous hw hw₁ hw₂
  have h₃ : bandMass hS I ≤ B*r*(∑ i ∈ I, m i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => hb (hs.1 i) hr (hm i hi) hk hn hk₁ hk₂
  have h₀ : 0 ≤ ∑ i ∈ I, m i :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _
  have ht := tail_absorb hC hF hp hf h₀ h₁ h₂ hi (columns hΩ hS hw.continuous v hv I
    (mul_pos hF hp))
  rw [mul_assoc] at h₃
  exact (h₃.trans (mul_le_mul_of_nonneg_left ht hB.le)).trans_eq (mul_assoc _ _ _).symm

end Weyl.Upgrade58.NonlocalRobinTraceNorm

