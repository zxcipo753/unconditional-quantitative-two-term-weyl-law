module
public import TwoTermWeylLawLean.R5Trial
public import TwoTermWeylLawLean.R5ClampCoeff
public import TwoTermWeylLawLean.WindowMixed

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Windows
open Upgrade58.NonlocalRobinTraceNorm
variable {d : ℕ} {N : ℝ → ℝ} {A B : ℝ}
variable {Ω D : Set (V d)} {σ : V d → ℝ} {S R : Spectrum d}

theorem first_clamped (hΩ : Domain Ω) (hm : MixedTests Ω) (hf : FormMeans Ω) :
    TrialMeans Ω (clamped Ω 1) (mass Ω) (energy Ω 1) 1 (a d) (clampCoeff 1 d) := by
  have he := (local_iff_closed hΩ.2.2.1).mpr ((mixed_iff hΩ).mp hm)
  obtain ⟨⟨S,hS⟩,hc⟩ := smooth_scalar_of_local he .dirichlet (σ:=0) contDiff_const
  have hh := (hc S hS .closed 1 le_rfl)
  have hl := (((form_means hΩ).mp hf).1 0 (Nat.zero_le _) .dirichlet .closed).2
  simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,diffChoose_zero,Wall.sign,
    neg_one_mul,mul_one,div_one] at hl hh
  have hb := Clamped.bounded hΩ (m:=1) le_rfl .closed
  rw [clamp_one hΩ.1,trial_iff hΩ le_rfl hb,variational_iff_closed le_rfl]
  refine ⟨hb,law_sandwich hl hh ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact ⟨Nat.cast_le.mpr (csSup_le_csSup' (hb _) (forms_into_clamped hΩ _)),
    Clamped.count_le hΩ hS le_rfl .closed ht⟩

/-- The scalar first clamped problem is redundant in the joint test. -/
def HigherTail (Ω : Set (V d)) :=
  (∀ m : ℕ, 2 ≤ m → TrialMeans Ω (clamped Ω m) (mass Ω) (energy Ω m) m (a d) (clampCoeff m d)) ∧
  ∀ α : ℝ, -1 / ((d : ℝ) - 1) < α → α < 1 →
    let P := fun (T : Func d → Prop) =>
      TrialMeans Ω (fun u => ContDiff ℝ ∞ u ∧ T u) (mass Ω) (plateEnergy Ω α) 2 (a d)
    P (fun u => ∀ y ∈ frontier Ω, u y = 0) (-b d) ∧
    P (fun u => ∀ y ∈ frontier Ω, fderiv ℝ u y (normal Ω y) = 0) (b d) ∧
    TrialMeans Ω (fun u => ContDiff ℝ ∞ u) (mass Ω) (plateEnergy Ω α) 2 (a d) (freeCoeff d α)

theorem higher_tail (hΩ : Domain Ω) (hm : MixedTests Ω) (hf : FormMeans Ω) :
    HigherTail Ω ↔ HigherMeans Ω := by
  constructor
  · rintro ⟨h,hp⟩
    refine ⟨fun m h₁ => ?_,hp⟩
    rcases h₁.eq_or_lt with rfl|h₂
    · exact first_clamped hΩ hm hf
    exact h m h₂
  exact fun h => ⟨fun m h₂ => h.1 m (by omega),h.2⟩


end Weyl.Windows
