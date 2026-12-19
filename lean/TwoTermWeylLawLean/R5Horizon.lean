module
public import TwoTermWeylLawLean.ObservationInterpolation

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Windows
open Upgrade58.NonlocalRobinTraceNorm
variable {d : ℕ} {N : ℝ → ℝ} {A B : ℝ}
variable {Ω D : Set (V d)} {σ : V d → ℝ} {S R : Spectrum d}

/-- The largest admissible time at which the return mass is at most
the reciprocal time. The default time one needs no smallness estimate. -/
def times (Ω : Set (V d)) (β s : ℝ) :=
  insert 1 {k : ℕ | k ∈ admissibleTimes s ∧ dynamicCost Ω β s k ≤ 2/k}

def horizon (Ω : Set (V d)) (β s : ℝ) := sSup (times Ω β s)

theorem times_bdd (Ω : Set (V d)) (β s : ℝ) : BddAbove (times Ω β s) := by
  refine ⟨max 1 ⌊Real.log s⌋₊,?_⟩
  rintro k (rfl|h)
  · exact le_max_left _ _
  exact (Nat.le_floor h.1.2).trans (le_max_right _ _)

theorem horizon_pos (Ω : Set (V d)) (β s : ℝ) : 0 < horizon Ω β s :=
  le_csSup (times_bdd Ω β s) (Or.inl rfl)

theorem horizon_lower (hΩ : Domain Ω) {β s : ℝ} {L : ℕ}
    (hl : 0 < L) (hu : (L:ℝ) ≤ Real.log s) :
    1 / (horizon Ω β s : ℝ) ≤ 2 * dynamicCost Ω β s L := by
  let k := horizon Ω β s
  have hk : 0 < k := horizon_pos _ _ _
  have hk' : 0 < (k:ℝ) := by positivity
  have hi : 0 ≤ ∫ z, W Ω L (s^(-β)) z ∂liouville Ω := integral_nonneg fun _ => W_nonneg
  change 1/(k:ℝ) ≤ _
  rcases le_or_gt L k with h|h
  · have hr : 1/(k:ℝ) ≤ 1/(L:ℝ) := by gcongr
    unfold dynamicCost
    linarith [show 0 < 1/(L:ℝ) by positivity]
  have h₁ : ¬ dynamicCost Ω β s (k+1) ≤ 2/((k+1:ℕ):ℝ) := by
    intro he
    exact (Nat.lt_succ_self k).not_ge (le_csSup (times_bdd Ω β s)
      (Or.inr ⟨⟨by omega,(Nat.cast_le.mpr h).trans hu⟩,he⟩))
  have h₂ := W_integral_mono hΩ (measurable_W hΩ.2.2.1 _ (s^(-β))) h
  have h₃ : 1/(k:ℝ) ≤ 2/((k+1:ℕ):ℝ) := by
    rw [div_le_div_iff₀ hk' (by positivity)]
    push_cast
    linarith [show (1:ℝ) ≤ k by exact_mod_cast hk]
  unfold dynamicCost at *
  rw [show 2/((k+1:ℕ):ℝ) = 1/((k+1:ℕ):ℝ) + 1/((k+1:ℕ):ℝ) by ring] at h₁ h₃
  linarith [show 0 < 1/(L:ℝ) by positivity]

theorem horizon_range {β γ : ℝ} (hb : 0 < β) (hg : β < γ) :
    ∀ᶠ t : ℝ in atTop, ∀ s : ℝ, t ≤ 2*s →
      Real.log t / 2 ≤ Real.log s ∧ s^(-γ) ≤ t^(-β) := by
  filter_upwards [eventually_ge_atTop 4,Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (γ * Real.log 2 / (γ-β)))] with t ht h
  intro s hs
  have ht' : 0 < t := by linarith
  have hs' : 0 < s := by linarith
  have hl := Real.log_le_log (by positivity : 0 < t/2) (show t/2 ≤ s by linarith)
  rw [Real.log_div ht'.ne' (by norm_num)] at hl
  constructor
  · have hh := Real.log_le_log (by norm_num : (0:ℝ) < 2^2) (show (2:ℝ)^2 ≤ t by linarith)
    rw [Real.log_pow] at hh
    push_cast at hh
    linarith
  rw [Real.rpow_def_of_pos hs',Real.rpow_def_of_pos ht',Real.exp_le_exp]
  linarith only [(div_le_iff₀ (sub_pos.mpr hg)).mp h,
    mul_le_mul_of_nonneg_left hl (hb.trans hg).le]


end Weyl.Windows
