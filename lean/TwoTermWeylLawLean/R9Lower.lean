module
public import TwoTermWeylLawLean.R9Trial
public import TwoTermWeylLawLean.R9PhaseEnergy

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Riesz
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Packets
variable {d : ℕ} {Ω D : Set (V d)} {T : Operator Ω} {S : Spectrum d}
  {w k : V d → ℝ} {r : ℝ}

variable {L : ℝ}
theorem mixed_lower (hΩ : Domain Ω) (hD : MeasurableSet D)
    (hS : Realization Ω D (constantOp Ω 0) S) (hr : 1 ≤ r)
    (hk : Continuous k) (hw : Screen Ω k w r L) :
    bulk d (∫ x, w x^2 ∂dx Ω) r - a d * dirCost Ω w * r^d ≤ total hS r := by
  have hs := (constantOp_iff hD 0).mp hS
  have hf : ContDiff ℝ ∞ (realCut w) := Complex.ofRealCLM.contDiff.comp hw.smooth
  have hd : 0 < d := lt_of_lt_of_le (by decide) hΩ.1
  let m := ∫ x, w x^2 ∂dx Ω
  obtain ⟨hi,he⟩ := riesz_flat hd m hr
  obtain ⟨hj,hj'⟩ := flat_integral hd (dirCost Ω w) hr
  obtain ⟨hp,hp'⟩ := mean_energy hΩ hs hf .closed r
  refine le_trans (b:=localMean hs (realCut w) .closed r) ?_ ?_
  · unfold bulk
    rw [← he,← hj',← hp',← integral_sub hi hj]
    apply integral_mono (hi.sub hj) hp
    intro ξ
    simp only [Pi.sub_apply]
    by_cases hh : ξ ∈ ball (0 : V d) (radius r)
    · rw [flat,flat,indicator_of_mem hh,indicator_of_mem hh]
      have ht := trial_bound (f:=realCut w * phase ξ) hΩ hD hS (hf.mul (phase_smooth ξ))
        (fun y hy => by simp [realCut,hw.zero y hy]) r
      rw [phase_mass,phase_energy hΩ hw.smooth] at ht
      exact le_trans (le_of_eq (by dsimp [m]; ring)) ht
    rw [flat,flat,indicator_of_notMem hh,indicator_of_notMem hh,mul_zero,sub_zero]
    exact Finset.sum_nonneg fun i hi' => mul_nonneg (sub_nonneg.mpr (in_low hS .closed r hi'))
      (sq_nonneg _)
  · unfold total localMean
    refine Finset.sum_le_sum fun i hi' => ?_
    have h₁ := (charge hΩ hk hw (hs.1 i).1.1.1).1
    rw [(normalized hs i).1] at h₁
    exact mul_le_of_le_one_right (sub_nonneg.mpr (in_low hS .closed r hi')) h₁

end Weyl.Riesz
