module
public import TwoTermWeylLawLean.R8ClampGap

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Phase
open Windows Packets HalfSpace Upgrade58.NonlocalRobinTraceNorm
variable {d p m : ℕ} {Ω : Set (V d)} {N M : ℝ → ℝ} {A B C : ℝ}

variable {R : Wall → ℝ → ℝ}

def PlateGaps (Ω : Set (V d)) (τ : ℝ) :=
  ∀ α : ℝ, -1 / ((d:ℝ)-1) < α → α < 1 →
    let excess := fun P => Gap Ω (plateN Ω P α .closed) (clampN Ω 2 .closed)
    excess (fun u => ContDiff ℝ ∞ u ∧ ∀ y ∈ frontier Ω, u y = 0)
      (fun _ => penalty 2 d) ∧
    excess (fun u => ContDiff ℝ ∞ u ∧ ∀ y ∈ frontier Ω, fderiv ℝ u y (normal Ω y) = 0)
      (fun t => 2 * face d t + penalty 2 d) ∧
    excess (fun u => ContDiff ℝ ∞ u)
      (fun _ => freeFace d α τ - (-face d τ - penalty 2 d))

/-- The free excess can be read off at any single Abel time τ.
Only the zero-normal-derivative excess uses a moving phase. -/
theorem higher_iff (hΩ : Domain Ω) (hR : reference Ω R) (τ : ℝ) :
    ClampGaps Ω R ∧ PlateGaps Ω τ ↔ HigherTail Ω := by
  unfold HigherTail
  rw [← clamp_iff hΩ hR]
  apply and_congr_right
  · intro h
    have hc := (clamp_law hΩ hR (m:=2) le_rfl).mp (h 2 le_rfl)
    refine forall_congr' fun α => forall_congr' fun ha => forall_congr' fun hb => ?_
    dsimp only
    refine and_congr (plate_gap hΩ hc ha hb (fun _ h => h.1) ?_)
      (and_congr (plate_gap hΩ hc ha hb (fun _ h => h.1) ?_)
        (plate_gap hΩ hc ha hb (fun _ h => h) ?_))
    · rw [coefficient_eq hΩ.1 (by decide : 2 ≤ 2),sub_sub_cancel]
      exact tendsto_const_nhds
    · rw [coefficient_eq hΩ.1 (by decide : 2 ≤ 2)]
      convert ((face_limit hΩ.1).const_mul 2).add_const (penalty 2 d) using 2
      ring
    simp only [face_difference hΩ.1 (by decide : 2 ≤ 2) ha hb τ]
    exact tendsto_const_nhds
end Weyl.Phase
