module
public import TwoTermWeylLawLean.R5Systems

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Windows
open Upgrade58.NonlocalRobinTraceNorm
variable {d : ℕ} {N : ℝ → ℝ} {A B : ℝ}
variable {Ω D : Set (V d)} {σ : V d → ℝ} {S R : Spectrum d}

/-- A change of friction costs a frequency shift proportional to its size.
The dilation constant is independent of both coefficients. -/
theorem slip_shift (hΩ : Domain Ω) :
    ∃ K : ℝ, 0 < K ∧ ∀ r : ℝ, ∀ᶠ t : ℝ in atTop, ∀ s : ℝ,
      slipCount Ω r t ≤ slipCount Ω s (t+K*|s-r|) := by
  obtain ⟨C,hC,h⟩ := Strain.trace hΩ
  refine ⟨2*C,by positivity,fun r => ?_⟩
  obtain ⟨b,hb⟩ := Strain.friction_lower hΩ one_pos r
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop b] with t ht ht'
  intro s
  apply Nat.cast_le.mpr
  apply csSup_le_csSup' ((Strain.slip hΩ one_pos s).1 .closed _)
  rintro n ⟨v,hv⟩
  refine ⟨v,fun z hz => ?_⟩
  obtain ⟨hu,hm,he⟩ := hv z hz
  refine ⟨hu,hm,?_⟩
  let u := ∑ i, z i • v i
  let M := velocityMass Ω u
  have hp : 0 < t := by linarith
  have hM : 0 < M := hm
  change Slip.constantEnergy Ω 1 r u ≤ t^2 * M at he
  have hs : strain Ω u ≤ 2*t^2*M := by
    have hh := hb u hu.1.1
    rw [one_mul] at hh
    have hx := ht'.trans (le_self_pow₀ ht (by decide : 2 ≠ 0))
    unfold M at *
    linarith only [hh,he,mul_le_mul_of_nonneg_right hx hM.le]
  let W := ∫ x, Slip.wallMass u x ∂area Ω
  have hw : W ≤ C * (3*t*M) := by
    refine (h u hu.1.1 t ht).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    change strain Ω u / t + t*M ≤ _
    rw [← le_sub_iff_add_le,div_le_iff₀ hp]
    linarith
  have hw' : 0 ≤ W := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  change Slip.constantEnergy Ω 1 s u ≤ (t+2*C*|s-r|)^2*M
  calc
    _ = Slip.constantEnergy Ω 1 r u + (s-r)*W := by unfold Slip.constantEnergy W; ring
    _ ≤ t^2*M + |s-r| *(C*(3*t*M)) :=
      add_le_add he (mul_le_mul (le_abs_self _) hw hw' (abs_nonneg _))
    _ ≤ _ := by
      linarith only [show 0 ≤ C*|s-r| *t*M by positivity,
        show 0 ≤ C^2*|s-r|^2*M by positivity]

theorem slip_bracket (hΩ : Domain Ω) :
    ∃ K : ℝ, 0 < K ∧ ∀ r s : ℝ, ∀ᶠ t : ℝ in atTop,
      slipCount Ω s (t-K*|s-r|) ≤ slipCount Ω r t ∧
      slipCount Ω r t ≤ slipCount Ω s (t+K*|s-r|) := by
  obtain ⟨K,hK,h⟩ := slip_shift hΩ
  refine ⟨K,hK,fun r s => ?_⟩
  have ht : Tendsto (fun t : ℝ => t-K*|s-r|) atTop atTop :=
    by simpa only [sub_eq_add_neg,id_eq] using
      (tendsto_atTop_add_const_right atTop (-(K*|s-r|)) (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop))
  filter_upwards [ht.eventually (h s),h r] with t hs hr
  refine ⟨?_,hr s⟩
  simpa only [abs_sub_comm r s,sub_add_cancel] using hs r


end Weyl.Windows
