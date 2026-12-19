module
public import TwoTermWeylLawLean.R8PhaseGap
public import TwoTermWeylLawLean.R8FormCount
public import TwoTermWeylLawLean.R8PlateLaw

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Phase
open Windows Packets HalfSpace Upgrade58.NonlocalRobinTraceNorm
variable {d p m : ℕ} {Ω : Set (V d)} {N M : ℝ → ℝ} {A B C : ℝ}

variable {R : Wall → ℝ → ℝ}

def ClampGaps (Ω : Set (V d)) (R : Wall → ℝ → ℝ) :=
  ∀ m : ℕ, 2 ≤ m → Gap Ω (clampN Ω m .closed) (R .dirichlet) (fun _ => -penalty m d)

theorem clamp_law (hΩ : Domain Ω) (hR : reference Ω R) (hm : 2 ≤ m) :
    Gap Ω (clampN Ω m .closed) (R .dirichlet) (fun _ => -penalty m d) ↔
      Law Ω (clampN Ω m .closed) (a d) (clampCoeff m d) := by
  apply gap_iff (hR .dirichlet)
  rw [coefficient_eq hΩ.1 hm,Wall.sign,neg_one_mul,sub_right_comm,
    sub_self,zero_sub]
  exact tendsto_const_nhds

theorem clamp_iff (hΩ : Domain Ω) (hR : reference Ω R) :
    ClampGaps Ω R ↔ ∀ m : ℕ, 2 ≤ m →
      TrialMeans Ω (clamped Ω m) (mass Ω) (energy Ω m) m (a d) (clampCoeff m d) := by
  refine forall_congr' fun m => forall_congr' fun hm => ?_
  have hm' : 1 ≤ m := by omega
  have hb := Clamped.bounded hΩ hm' .closed
  rw [trial_iff hΩ hm' hb,variational_iff_closed hm',and_iff_right hb]
  exact clamp_law hΩ hR hm

theorem plate_gap (hΩ : Domain Ω)
    (hc : Law Ω (clampN Ω 2 .closed) (a d) (clampCoeff 2 d))
    {α : ℝ} (ha : -1 / ((d:ℝ)-1) < α) (hb : α < 1)
    {P : Func d → Prop} (hp : ∀ f, P f → ContDiff ℝ ∞ f)
    {phase : ℝ → ℝ} (h : Tendsto phase atTop (𝓝 (B - clampCoeff 2 d))) :
    Gap Ω (plateN Ω P α .closed) (clampN Ω 2 .closed) phase ↔
      TrialMeans Ω P (mass Ω) (plateEnergy Ω α) 2 (a d) B := by
  have hi := fun E => Plate.bounded hΩ E ha hb hp .closed
  rw [trial_iff hΩ (by decide : 1 ≤ 2) hi,variational_iff_closed (by decide : 1 ≤ 2),
    and_iff_right hi]
  exact gap_iff hc h

/-- These gaps have a sign and their volume term already cancels. -/
theorem plate_gap_volume (hΩ : Domain Ω)
    {α : ℝ} (ha : -1 / ((d:ℝ)-1) < α) (hb : α < 1)
    {P : Func d → Prop} (hp : ∀ f, P f → ContDiff ℝ ∞ f)
    (hc : ∀ f, clamped Ω 2 f → P f) (c : Cut) :
    (∀ t, 0 ≤ plateN Ω P α c t - clampN Ω 2 c t) ∧
      Tendsto (fun t => (plateN Ω P α c t - clampN Ω 2 c t)/t^d) atTop (𝓝 0) := by
  refine ⟨fun t => sub_nonneg.mpr (plate_dominates hΩ ha hb hp hc c t),?_⟩
  simpa only [sub_div,sub_self] using (plate_limit hΩ ha hb hp hc c).sub
    (Packets.clamped_limit hΩ (by decide : 1 ≤ 2) c)
end Weyl.Phase
