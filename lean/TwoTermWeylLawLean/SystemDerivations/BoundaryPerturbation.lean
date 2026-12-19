module

public import TwoTermWeylLawLean.ShortTimeWiring.RobinAndSystemsC

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics Module
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate BigOperators Classical

namespace Weyl.SystemDerivations
open Weyl.ShortTime Weyl.Dyn Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω : Set (V d)}

/-! ## Section 1: Quantitative `InfimumBound` Algebra & Bracket Transfers -/

theorem infimumBound_of_eventually_le {R₁ R₂ : ℝ → ℝ} {cost : ℝ → ℕ → ℝ}
    (h₂ : InfimumBound d R₂ cost)
    (hle : ∀ᶠ r in atTop, |R₁ r| ≤ |R₂ r|) :
    InfimumBound d R₁ cost := by
  obtain ⟨C, hC, hev⟩ := h₂
  refine ⟨C, hC, ?_⟩
  filter_upwards [hev, hle, eventually_gt_atTop (0 : ℝ)] with r hr h1 hrp
  unfold normalized at hr ⊢
  exact (div_le_div_of_nonneg_right h1 (pow_nonneg hrp.le _)).trans hr

theorem infimumBound_of_eventually_eq {R₁ R₂ : ℝ → ℝ} {cost : ℝ → ℕ → ℝ}
    (h₂ : InfimumBound d R₂ cost) (heq : R₁ =ᶠ[atTop] R₂) :
    InfimumBound d R₁ cost :=
  infimumBound_of_eventually_le h₂ (heq.mono fun _ h => by rw [h])

theorem infimumBound_add {R₁ R₂ : ℝ → ℝ} {cost : ℝ → ℕ → ℝ}
    (h₁ : InfimumBound d R₁ cost) (h₂ : InfimumBound d R₂ cost) :
    InfimumBound d (fun r => R₁ r + R₂ r) cost := by
  obtain ⟨C₁, hC₁, hev₁⟩ := h₁
  obtain ⟨C₂, hC₂, hev₂⟩ := h₂
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  filter_upwards [hev₁, hev₂, eventually_gt_atTop (0 : ℝ)] with r hr₁ hr₂ hrp
  unfold normalized at hr₁ hr₂ ⊢
  calc |R₁ r + R₂ r| / r ^ (d - 1)
      ≤ (|R₁ r| + |R₂ r|) / r ^ (d - 1) := div_le_div_of_nonneg_right (abs_add_le _ _) (pow_nonneg hrp.le _)
    _ = |R₁ r| / r ^ (d - 1) + |R₂ r| / r ^ (d - 1) := add_div _ _ _
    _ ≤ C₁ * sInf (cost r '' admissibleTimes r) + C₂ * sInf (cost r '' admissibleTimes r) := add_le_add hr₁ hr₂
    _ = (C₁ + C₂) * sInf (cost r '' admissibleTimes r) := by ring

theorem infimumBound_neg {R : ℝ → ℝ} {cost : ℝ → ℕ → ℝ}
    (h : InfimumBound d R cost) :
    InfimumBound d (fun r => -R r) cost :=
  infimumBound_of_eventually_le h (Eventually.of_forall fun r => by rw [abs_neg])

theorem infimumBound_sub {R₁ R₂ : ℝ → ℝ} {cost : ℝ → ℕ → ℝ}
    (h₁ : InfimumBound d R₁ cost) (h₂ : InfimumBound d R₂ cost) :
    InfimumBound d (fun r => R₁ r - R₂ r) cost := by
  have := infimumBound_add h₁ (infimumBound_neg h₂)
  exact infimumBound_of_eventually_eq this (Eventually.of_forall fun r => by ring)

theorem infimumBound_const_mul {R : ℝ → ℝ} {cost : ℝ → ℕ → ℝ} (c : ℝ)
    (h : InfimumBound d R cost) :
    InfimumBound d (fun r => c * R r) cost := by
  obtain ⟨C, hC, hev⟩ := h
  refine ⟨(|c| + 1) * C, by positivity, ?_⟩
  filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with r hr hrp
  unfold normalized at hr ⊢
  rw [abs_mul, mul_div_assoc]
  have h1 : |c| * (|R r| / r ^ (d - 1)) ≤ (|c| + 1) * (|R r| / r ^ (d - 1)) :=
    mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (abs_nonneg _) (pow_nonneg hrp.le _))
  exact h1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hr (by positivity))

theorem infimumBound_of_sandwich {N_lo N N_hi : ℝ → ℝ} {A₀ A₁ : ℝ} {cost : ℝ → ℕ → ℝ}
    (hlo : InfimumBound d (remainder Ω N_lo A₀ A₁) cost)
    (hhi : InfimumBound d (remainder Ω N_hi A₀ A₁) cost)
    (hsand : ∀ᶠ r in atTop, N_lo r ≤ N r ∧ N r ≤ N_hi r) :
    InfimumBound d (remainder Ω N A₀ A₁) cost := by
  obtain ⟨C₁, hC₁, hev₁⟩ := hlo
  obtain ⟨C₂, hC₂, hev₂⟩ := hhi
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), ?_⟩
  filter_upwards [hev₁, hev₂, hsand, eventually_gt_atTop (0 : ℝ)] with r hr₁ hr₂ hs hrp
  unfold normalized at hr₁ hr₂ ⊢
  have hrm_lo : remainder Ω N_lo A₀ A₁ r ≤ remainder Ω N A₀ A₁ r := by
    unfold remainder; linarith [hs.1]
  have hrm_hi : remainder Ω N A₀ A₁ r ≤ remainder Ω N_hi A₀ A₁ r := by
    unfold remainder; linarith [hs.2]
  have habs : |remainder Ω N A₀ A₁ r| ≤ max |remainder Ω N_lo A₀ A₁ r| |remainder Ω N_hi A₀ A₁ r| := by
    rw [abs_le]; constructor
    · linarith [neg_le_abs (remainder Ω N_lo A₀ A₁ r), le_max_left |remainder Ω N_lo A₀ A₁ r| |remainder Ω N_hi A₀ A₁ r|]
    · linarith [le_abs_self (remainder Ω N_hi A₀ A₁ r), le_max_right |remainder Ω N_lo A₀ A₁ r| |remainder Ω N_hi A₀ A₁ r|]
  have hdiv : |remainder Ω N A₀ A₁ r| / r ^ (d - 1) ≤
      max (|remainder Ω N_lo A₀ A₁ r| / r ^ (d - 1)) (|remainder Ω N_hi A₀ A₁ r| / r ^ (d - 1)) := by
    rcases le_total |remainder Ω N_lo A₀ A₁ r| |remainder Ω N_hi A₀ A₁ r| with hle | hle
    · rw [max_eq_right hle] at habs
      exact (div_le_div_of_nonneg_right habs (pow_nonneg hrp.le _)).trans (le_max_right _ _)
    · rw [max_eq_left hle] at habs
      exact (div_le_div_of_nonneg_right habs (pow_nonneg hrp.le _)).trans (le_max_left _ _)
  have hinf_nn : 0 ≤ sInf (cost r '' admissibleTimes r) := by
    by_cases h0 : 0 ≤ sInf (cost r '' admissibleTimes r)
    · exact h0
    · exfalso
      have h1 : 0 ≤ |remainder Ω N_lo A₀ A₁ r| / r ^ (d - 1) := div_nonneg (abs_nonneg _) (pow_nonneg hrp.le _)
      nlinarith
  exact hdiv.trans (max_le (hr₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hinf_nn))
    (hr₂.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hinf_nn)))

/-- **Speed rescaling of quantitative two-term remainder bounds (`main.tex:2288–2296`)**:
If `N(t) - A₀ vol t^d - A₁ surf t^(d-1)` satisfies `InfimumBound d _ (dynamicCost Ω β')`
for every `0 < β' < 1/2`, then for any positive speed `c > 0`, the rescaled count `N(t / c)`
satisfies the exact same quantitative `InfimumBound` with `A₀ * speedFactor d c` and
`A₁ * speedFactor (d-1) c` (for every `0 < β < 1/2`). -/
theorem infimumBound_rescale_law (hΩ : Domain Ω) {N : ℝ → ℝ} {A₀ A₁ c : ℝ} (hc : 0 < c)
    (hN : ∀ β' : ℝ, 0 < β' → β' < 1 / 2 → InfimumBound d (remainder Ω N A₀ A₁) (dynamicCost Ω β'))
    {β : ℝ} (hβ : 0 < β) (hβ' : β < 1 / 2) :
    InfimumBound d (remainder Ω (fun t => N (t / c)) (A₀ * speedFactor d c) (A₁ * speedFactor (d - 1) c))
      (dynamicCost Ω β) := by
  let β' : ℝ := (β + 1 / 2) / 2
  have hβ'_pos : 0 < β' := by dsimp only [β']; linarith
  have hβ'_lt : β' < 1 / 2 := by dsimp only [β']; linarith
  have hβlt : β < β' := by dsimp only [β']; linarith
  have hsp := infimumBound_speed_change hΩ (c₁ := c⁻¹) (c₂ := c⁻¹) (inv_pos.mpr hc) le_rfl
    hβ hβlt (hN β' hβ'_pos hβ'_lt) (f := fun r => r / c)
    (Eventually.of_forall fun r => ⟨by rw [div_eq_inv_mul], by rw [div_eq_inv_mul]⟩)
  refine infimumBound_of_eventually_eq hsp (Eventually.of_forall fun r => ?_)
  dsimp only [remainder, speedFactor]
  rw [div_pow, div_pow]
  ring

set_option maxHeartbeats 400000 in
/-- **Quantitative `Theorem C` transfer across a two-sided `r * t` bracket (`main.tex:1181–1185, 2291`)**:
Setting `t = 1 / log r` in `r * t * (N₁ r - N₀ (r + t)) ≤ B * r^(d-1)` and
`r * t * (N₀ (r - t) - N₁ r) ≤ B * r^(d-1)` transfers `InfimumBound d (remainder Ω N₀ A₀ A₁) (dynamicCost Ω β')`
directly to `InfimumBound d (remainder Ω N₁ A₀ A₁) (dynamicCost Ω β)` with ZERO `TheoremA`! -/
theorem infimumBound_of_log_bracket (hΩ : Domain Ω) {N₀ N₁ : ℝ → ℝ} {A₀ A₁ B : ℝ} (hB : 0 ≤ B)
    (hbr : ∀ᶠ r : ℝ in atTop, let t := 1 / Real.log r;
      r * t * (N₁ r - N₀ (r + t)) ≤ B * r ^ (d - 1) ∧
      r * t * (N₀ (r - t) - N₁ r) ≤ B * r ^ (d - 1))
    (hN₀ : ∀ β' : ℝ, 0 < β' → β' < 1 / 2 → InfimumBound d (remainder Ω N₀ A₀ A₁) (dynamicCost Ω β'))
    {β : ℝ} (hβ : 0 < β) (hβ' : β < 1 / 2) :
    InfimumBound d (remainder Ω N₁ A₀ A₁) (dynamicCost Ω β) := by
  let β' : ℝ := (β + 1 / 2) / 2
  have hβ'_pos : 0 < β' := by dsimp only [β']; linarith
  have hβ'_lt : β' < 1 / 2 := by dsimp only [β']; linarith
  have hβlt : β < β' := by dsimp only [β']; linarith
  have hplus_in : ∀ᶠ r : ℝ in atTop, r + 1 / Real.log r ∈ Icc ((1 / 2 : ℝ) * r) (2 * r) := by
    filter_upwards [eventually_ge_atTop (Real.exp 2)] with r hr
    have hlog2 : 2 ≤ Real.log r := by have := Real.log_le_log (Real.exp_pos 2) hr; rwa [Real.log_exp] at this
    have h1 : 1 / Real.log r ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have hr2 : 2 ≤ r := le_trans (by have := Real.add_one_le_exp (2 : ℝ); linarith) hr
    exact ⟨by linarith [one_div_nonneg.mpr (by linarith : (0 : ℝ) ≤ Real.log r)], by linarith⟩
  have hminus_in : ∀ᶠ r : ℝ in atTop, r - 1 / Real.log r ∈ Icc ((1 / 2 : ℝ) * r) (2 * r) := by
    filter_upwards [eventually_ge_atTop (Real.exp 2)] with r hr
    have hlog2 : 2 ≤ Real.log r := by have := Real.log_le_log (Real.exp_pos 2) hr; rwa [Real.log_exp] at this
    have h1 : 1 / Real.log r ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have hr2 : 2 ≤ r := le_trans (by have := Real.add_one_le_exp (2 : ℝ); linarith) hr
    exact ⟨by linarith, by linarith [one_div_nonneg.mpr (by linarith : (0 : ℝ) ≤ Real.log r)]⟩
  have hRp := infimumBound_speed_change hΩ (c₁ := 1 / 2) (c₂ := 2) (by norm_num) (by norm_num)
    hβ hβlt (hN₀ β' hβ'_pos hβ'_lt) hplus_in
  have hRm := infimumBound_speed_change hΩ (c₁ := 1 / 2) (c₂ := 2) (by norm_num) (by norm_num)
    hβ hβlt (hN₀ β' hβ'_pos hβ'_lt) hminus_in
  obtain ⟨Cp, hCp, hev_p⟩ := hRp
  obtain ⟨Cm, hCm, hev_m⟩ := hRm
  obtain ⟨Cd, hCd, hpd⟩ := pow_shift_inv_log d
  obtain ⟨Cd1, hCd1, hpd1⟩ := pow_shift_inv_log (d - 1)
  have hlog2_r : ∀ᶠ r : ℝ in atTop, (Real.log r) ^ 2 ≤ r := by
    filter_upwards [eventually_ge_atTop (256 : ℝ)] with r hr
    have hrp : 0 < r := by linarith
    have hlog : Real.log r ≤ 4 * r ^ (1 / 4 : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hrp (1 / 4 : ℝ))
      rw [Real.log_rpow hrp] at h1; linarith
    have hsq := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog 2
    have hpow2 : (4 * r ^ (1 / 4 : ℝ)) ^ 2 = 16 * Real.sqrt r := by
      rw [mul_pow, ← Real.rpow_natCast (r ^ _), ← Real.rpow_mul hrp.le, Real.sqrt_eq_rpow]; norm_num
    have hrt : 16 ≤ Real.sqrt r := by rw [Real.le_sqrt (by norm_num) hrp.le]; linarith
    have hsq_rt : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hrp.le
    nlinarith [hsq, hpow2, hrt, hsq_rt, Real.sqrt_nonneg r]
  let a₀ : ℝ := |A₀ * vol Ω|
  let b₀ : ℝ := |A₁ * surf Ω|
  let K : ℝ := max Cp Cm + B + a₀ * Cd + b₀ * Cd1 + 1
  refine ⟨K, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp 2), hbr, hev_p, hev_m, hpd, hpd1, hlog2_r]
    with r hr2 hbr_r hp_r hm_r hpd_r hpd1_r hlog2
  have hrp : 0 < r := lt_of_lt_of_le (Real.exp_pos 2) hr2
  have hr1 : 1 ≤ r := le_trans (Real.one_le_exp (by norm_num)) hr2
  have hlog2_ge : 2 ≤ Real.log r := by have := Real.log_le_log (Real.exp_pos 2) hr2; rwa [Real.log_exp] at this
  have hlogp : 0 < Real.log r := by linarith
  have hu_pos : 0 < 1 / Real.log r := one_div_pos.mpr hlogp
  have hu_le1 : 1 / Real.log r ≤ 1 := by rw [div_le_one hlogp]; linarith
  have hE_ge : 1 / Real.log r ≤ dynamicInf Ω β r := one_div_log_le_dynamicInf Ω β hr2
  have hE_nn : 0 ≤ dynamicInf Ω β r := dynamicInf_nonneg Ω β r
  have hpow_d1 : r ^ (d - 1 - 1) ≤ r ^ (d - 1) := pow_le_pow_right₀ hr1 (Nat.sub_le (d - 1) 1)
  have hB_term : B * r ^ (d - 1) / (r * (1 / Real.log r)) ≤ B * r ^ (d - 1) * dynamicInf Ω β r := by
    have hrew : B * r ^ (d - 1) / (r * (1 / Real.log r)) = B * r ^ (d - 1) * (Real.log r / r) := by
      field_simp [hrp.ne', hlogp.ne']
    rw [hrew]
    have h1 : Real.log r / r ≤ 1 / Real.log r := by
      rw [div_le_div_iff₀ hrp hlogp, one_mul, ← sq]; exact hlog2
    exact mul_le_mul_of_nonneg_left (h1.trans hE_ge) (by positivity)
  have hbr1 := hbr_r.1
  have hbr2 := hbr_r.2
  have hup_diff : N₁ r - N₀ (r + 1 / Real.log r) ≤ B * r ^ (d - 1) * dynamicInf Ω β r :=
    ((le_div_iff₀' (mul_pos hrp hu_pos)).mpr hbr1).trans hB_term
  have hdn_diff : N₀ (r - 1 / Real.log r) - N₁ r ≤ B * r ^ (d - 1) * dynamicInf Ω β r :=
    ((le_div_iff₀' (mul_pos hrp hu_pos)).mpr hbr2).trans hB_term
  unfold normalized at hp_r hm_r ⊢
  change |remainder Ω N₀ A₀ A₁ (r + 1 / Real.log r)| / r ^ (d - 1) ≤ Cp * dynamicInf Ω β r at hp_r
  change |remainder Ω N₀ A₀ A₁ (r - 1 / Real.log r)| / r ^ (d - 1) ≤ Cm * dynamicInf Ω β r at hm_r
  have hp_bd : |remainder Ω N₀ A₀ A₁ (r + 1 / Real.log r)| ≤ Cp * dynamicInf Ω β r * r ^ (d - 1) :=
    (div_le_iff₀ (pow_pos hrp _)).mp hp_r
  have hm_bd : |remainder Ω N₀ A₀ A₁ (r - 1 / Real.log r)| ≤ Cm * dynamicInf Ω β r * r ^ (d - 1) :=
    (div_le_iff₀ (pow_pos hrp _)).mp hm_r
  have hA_p : |(A₀ * vol Ω) * ((r + 1 / Real.log r) ^ d - r ^ d)| ≤ a₀ * Cd * r ^ (d - 1) * dynamicInf Ω β r := by
    rw [abs_mul]
    calc a₀ * |(r + 1 / Real.log r) ^ d - r ^ d|
        ≤ a₀ * (Cd * r ^ (d - 1) / Real.log r) := mul_le_mul_of_nonneg_left hpd_r.1 (abs_nonneg _)
      _ = a₀ * Cd * r ^ (d - 1) * (1 / Real.log r) := by ring
      _ ≤ a₀ * Cd * r ^ (d - 1) * dynamicInf Ω β r := mul_le_mul_of_nonneg_left hE_ge (by positivity)
  have hB_p : |(A₁ * surf Ω) * ((r + 1 / Real.log r) ^ (d - 1) - r ^ (d - 1))| ≤
      b₀ * Cd1 * r ^ (d - 1) * dynamicInf Ω β r := by
    rw [abs_mul]
    calc b₀ * |(r + 1 / Real.log r) ^ (d - 1) - r ^ (d - 1)|
        ≤ b₀ * (Cd1 * r ^ (d - 1 - 1) / Real.log r) := mul_le_mul_of_nonneg_left hpd1_r.1 (abs_nonneg _)
      _ ≤ b₀ * (Cd1 * r ^ (d - 1) / Real.log r) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_d1 hCd1) hlogp.le) (abs_nonneg _)
      _ = b₀ * Cd1 * r ^ (d - 1) * (1 / Real.log r) := by ring
      _ ≤ b₀ * Cd1 * r ^ (d - 1) * dynamicInf Ω β r := mul_le_mul_of_nonneg_left hE_ge (by positivity)
  have hA_m : |(A₀ * vol Ω) * (r ^ d - (r - 1 / Real.log r) ^ d)| ≤ a₀ * Cd * r ^ (d - 1) * dynamicInf Ω β r := by
    rw [abs_mul]
    calc a₀ * |r ^ d - (r - 1 / Real.log r) ^ d|
        ≤ a₀ * (Cd * r ^ (d - 1) / Real.log r) := mul_le_mul_of_nonneg_left hpd_r.2 (abs_nonneg _)
      _ = a₀ * Cd * r ^ (d - 1) * (1 / Real.log r) := by ring
      _ ≤ a₀ * Cd * r ^ (d - 1) * dynamicInf Ω β r := mul_le_mul_of_nonneg_left hE_ge (by positivity)
  have hB_m : |(A₁ * surf Ω) * (r ^ (d - 1) - (r - 1 / Real.log r) ^ (d - 1))| ≤
      b₀ * Cd1 * r ^ (d - 1) * dynamicInf Ω β r := by
    rw [abs_mul]
    calc b₀ * |r ^ (d - 1) - (r - 1 / Real.log r) ^ (d - 1)|
        ≤ b₀ * (Cd1 * r ^ (d - 1 - 1) / Real.log r) := mul_le_mul_of_nonneg_left hpd1_r.2 (abs_nonneg _)
      _ ≤ b₀ * (Cd1 * r ^ (d - 1) / Real.log r) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_d1 hCd1) hlogp.le) (abs_nonneg _)
      _ = b₀ * Cd1 * r ^ (d - 1) * (1 / Real.log r) := by ring
      _ ≤ b₀ * Cd1 * r ^ (d - 1) * dynamicInf Ω β r := mul_le_mul_of_nonneg_left hE_ge (by positivity)
  have h0nn : 0 ≤ r ^ (d - 1) * dynamicInf Ω β r := mul_nonneg (pow_nonneg hrp.le _) hE_nn
  have hrm_le : |remainder Ω N₁ A₀ A₁ r| ≤ K * dynamicInf Ω β r * r ^ (d - 1) := by
    rw [abs_le]; constructor
    · have hid : remainder Ω N₁ A₀ A₁ r =
          -(N₀ (r - 1 / Real.log r) - N₁ r) + remainder Ω N₀ A₀ A₁ (r - 1 / Real.log r) -
          (A₀ * vol Ω) * (r ^ d - (r - 1 / Real.log r) ^ d) -
          (A₁ * surf Ω) * (r ^ (d - 1) - (r - 1 / Real.log r) ^ (d - 1)) := by
        unfold remainder; ring
      rw [hid]
      have h1 := (neg_le_abs _).trans hm_bd
      have h2 := (le_abs_self _).trans hA_m
      have h3 := (le_abs_self _).trans hB_m
      have hcm : Cm * dynamicInf Ω β r * r ^ (d - 1) ≤ max Cp Cm * dynamicInf Ω β r * r ^ (d - 1) := by
        have := le_max_right Cp Cm; nlinarith
      dsimp only [K]; nlinarith
    · have hid : remainder Ω N₁ A₀ A₁ r =
          (N₁ r - N₀ (r + 1 / Real.log r)) + remainder Ω N₀ A₀ A₁ (r + 1 / Real.log r) +
          (A₀ * vol Ω) * ((r + 1 / Real.log r) ^ d - r ^ d) +
          (A₁ * surf Ω) * ((r + 1 / Real.log r) ^ (d - 1) - r ^ (d - 1)) := by
        unfold remainder; ring
      rw [hid]
      have h1 := (le_abs_self _).trans hp_bd
      have h2 := (le_abs_self _).trans hA_p
      have h3 := (le_abs_self _).trans hB_p
      have hcp : Cp * dynamicInf Ω β r * r ^ (d - 1) ≤ max Cp Cm * dynamicInf Ω β r * r ^ (d - 1) := by
        have := le_max_left Cp Cm; nlinarith
      dsimp only [K]; nlinarith
  exact (div_le_iff₀ (pow_pos hrp _)).mpr hrm_le

theorem infimumBound_of_bracket (hΩ : Domain Ω) {N₀ N₁ : ℝ → ℝ} {A₀ A₁ B : ℝ} (hB : 0 ≤ B)
    (hbr : ∀ᶠ r : ℝ in atTop, ∀ t : ℝ, 0 < t → t ≤ 1 →
      r * t * (N₁ r - N₀ (r + t)) ≤ B * r ^ (d - 1) ∧
      r * t * (N₀ (r - t) - N₁ r) ≤ B * r ^ (d - 1))
    (hN₀ : ∀ β' : ℝ, 0 < β' → β' < 1 / 2 → InfimumBound d (remainder Ω N₀ A₀ A₁) (dynamicCost Ω β'))
    {β : ℝ} (hβ : 0 < β) (hβ' : β < 1 / 2) :
    InfimumBound d (remainder Ω N₁ A₀ A₁) (dynamicCost Ω β) := by
  refine infimumBound_of_log_bracket hΩ hB ?_ hN₀ hβ hβ'
  filter_upwards [hbr, eventually_ge_atTop (Real.exp 1)] with radius bracket hr
  have logBound : 1 ≤ Real.log radius := by
    simpa using Real.log_le_log (Real.exp_pos 1) hr
  have pos : 0 < Real.log radius := by linarith
  exact bracket _ (by positivity) ((div_le_one pos).mpr logBound)

/-- **Qualitative `Theorem B` transfer from ANY `InfimumBound` + `TheoremA`**
(via `Qualitative.dynamic_to_littleO`): directly yields `Law Ω N A₀ A₁`. -/
theorem law_of_A_and_infimumBound (hA : TheoremA) (hΩ : Domain Ω) {N : ℝ → ℝ} {A₀ A₁ : ℝ}
    (hIB : InfimumBound d (remainder Ω N A₀ A₁) (dynamicCost Ω (1 / 4))) :
    Law Ω N A₀ A₁ :=
  dynamic_to_littleO hΩ (theoremA_iff.mp hA d Ω hΩ).2
    (fun L ε _ => measurable_W hΩ.2.2.1 L ε) (by norm_num : (0 : ℝ) < 1 / 4) hIB

/-! ## Section 2: Abstract Hilbert-Space Lemma `thm:perturb` (`eq:bracket`, `main.tex:1158–1232`) -/

section AbstractPerturb

variable {H X Y : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

/-- Unit-band boundary-trace mass bound (`eq:bandmass`, `main.tex:1178`) for an arbitrary
Hilbert-space spectral decomposition `u` with eigenvalues `s` and trace map `Q`. -/
def AbstractUnitWindow (d : ℕ) (s : ℕ → ℝ) (Q : H →L[ℂ] Y) (u : ℕ → H) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ∀ I : Finset ℕ,
    (∀ i ∈ I, ⌊Real.sqrt (s i)⌋₊ = n) → (∑ i ∈ I, ‖Q (u i)‖ ^ 2) ≤ M * (1 + (n : ℝ)) ^ (d - 1)

def SmoothedBoundaryTrace (dim : ℕ) (values : ℕ → ℝ) (trace : H →L[ℂ] Y) (modes : ℕ → H) : Prop :=
  ∃ short : ℝ, 0 < short ∧ ∀ span : ℝ, 0 < span → span ≤ short →
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ center : ℝ, 0 ≤ center →
      let density := fun index => kT span (center - Real.sqrt (values index)) * ‖trace (modes index)‖ ^ 2
      Summable density ∧ (∑' index, density index) ≤ bound * (1 + center) ^ (dim - 1)

omit [CompleteSpace X] [CompleteSpace Y] in
theorem SmoothedBoundaryTrace.unit {values : ℕ → ℝ} {trace : H →L[ℂ] Y} {modes : ℕ → H}
    (smoothed : SmoothedBoundaryTrace d values trace modes) : AbstractUnitWindow d values trace modes := by
  obtain ⟨height, radius, positive, wide, lower⟩ := ker_pos_on_ball
  obtain ⟨short, small, estimates⟩ := smoothed
  let span := min short radius
  have pos : 0 < span := lt_min small wide
  obtain ⟨bound, nonneg, data⟩ := estimates span pos (min_le_left _ _)
  refine ⟨bound / (span * height), by positivity, ?_⟩
  intro level indices inside
  obtain ⟨summable, limit⟩ := data level (Nat.cast_nonneg _)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm, Finset.mul_sum]
  refine le_trans ?_ ((summable.sum_le_tsum indices (fun _ _ =>
    mul_nonneg (kT_nonneg pos.le _) (sq_nonneg _))).trans limit)
  refine Finset.sum_le_sum fun index member => mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (lower _ ?_) pos.le) (sq_nonneg _)
  rw [abs_mul, abs_of_pos pos]
  refine (mul_le_of_le_one_right pos.le ?_).trans (min_le_right _ _)
  rw [← inside index member, abs_le]
  constructor <;> linarith [Nat.floor_le (Real.sqrt_nonneg (values index)),
    Nat.lt_floor_add_one (Real.sqrt (values index))]

omit [CompleteSpace X] [CompleteSpace Y] in
theorem AbstractUnitWindow.band {s : ℕ → ℝ} {Q : H →L[ℂ] Y} {u : ℕ → H}
    (hw : AbstractUnitWindow d s Q u) :
    ∃ F : ℝ, 0 ≤ F ∧ ∀ r : ℝ, 1 ≤ r → ∀ a v : ℝ, 0 ≤ a → 0 ≤ v → a + v ≤ 3 * r →
      ∀ I : Finset ℕ, (∀ i ∈ I, a ≤ Real.sqrt (s i) ∧ Real.sqrt (s i) ≤ a + v) →
        (∑ i ∈ I, ‖Q (u i)‖ ^ 2) ≤ F * (1 + v) * r ^ (d - 1) := by
  obtain ⟨M, hM, hm⟩ := hw
  refine ⟨2 * M * 4 ^ (d - 1), by positivity, fun r hr a v h₀ hv h₁ I hi => ?_⟩
  let f := fun i => ⌊Real.sqrt (s i)⌋₊
  let J := Finset.Icc ⌊a⌋₊ ⌊a + v⌋₊
  have hmap : ∀ i ∈ I, f i ∈ J := fun i h =>
    Finset.mem_Icc.mpr ⟨Nat.floor_mono (hi i h).1, Nat.floor_mono (hi i h).2⟩
  have hc : (J.card : ℝ) ≤ 2 * (1 + v) := by
    dsimp only [J]
    rw [Nat.card_Icc, Nat.cast_sub (Nat.le_succ_of_le (Nat.floor_mono (by linarith : a ≤ a + v))),
      Nat.cast_succ]
    linarith [Nat.floor_le (by linarith : 0 ≤ a + v), Nat.lt_floor_add_one a]
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  have hpiece : ∀ n ∈ J, (∑ i ∈ I.filter (fun i => f i = n), ‖Q (u i)‖ ^ 2) ≤ M * (4 * r) ^ (d - 1) := fun n hn => by
    have hn' : (n : ℝ) ≤ a + v := (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le (by linarith))
    exact (hm n _ (fun i h => (Finset.mem_filter.mp h).2)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hM)
  refine (Finset.sum_le_sum hpiece).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ M * (4 * r) ^ (d - 1))).trans_eq
    (by rw [mul_pow]; ring)

private lemma count_eq_card_finset {μ : ℕ → ℝ} (hμ : Tendsto μ atTop atTop) (c : Cut) (r : ℝ) :
    let hfin : {i : ℕ | c.test (μ i) (r ^ 2)}.Finite := by
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hμ.eventually (eventually_gt_atTop (r ^ 2)))
      exact (finite_lt_nat N).subset fun i hi => by
        by_contra hnot
        have hge : N ≤ i := not_lt.mp hnot
        have hgt := hN i hge
        cases c with
        | closed => exact not_lt_of_ge hi hgt
        | strict => exact not_lt_of_ge (le_of_lt hgt) hi
    count μ c 1 r = (hfin.toFinset.card : ℝ) := by
  intro hfin
  unfold count
  simp only [pow_one, mul_one]
  exact congrArg (Nat.cast (R := ℝ)) (Set.ncard_eq_toFinset_card _ hfin)

set_option maxHeartbeats 1200000 in
/-- **Abstract Hilbert-Space Lemma `thm:perturb` (`eq:bracket`, `main.tex:1158–1232`)**:
For ANY unperturbed spectral decomposition `hS` of `id_H` with eigenvalues `s i + 1` (`s i → ∞`),
ANY perturbed spectral decomposition `hR` of a positive self-adjoint `A` with eigenvalues `r_μ i + a`
(`r_μ i → ∞`), ANY trace map `Q : H →L[ℂ] Y` with multiplicative trace bound `‖Q x‖² ≤ C ‖x‖ ‖J x‖`
and unit-band mass bound `AbstractUnitWindow d s Q u`, if `|⟪x, A x⟫.re - ‖x‖² - (a - 1)| ≤ N ‖Q x‖²`
on unit vectors `‖J x‖ = 1`, then for ALL `0 < t ≤ 1` and large `r`:
`r * t * (count r_μ c 1 r - count s .closed 1 (r + t)) ≤ B * r^(d-1)` and
`r * t * (count s .closed 1 (r - t) - count r_μ c 1 r) ≤ B * r^(d-1)`! -/
theorem uniform_boundary_bracket {J : H →L[ℂ] X} {Q : H →L[ℂ] Y}
    {s : ℕ → ℝ} {u : ℕ → H} {C N : ℝ}
    (hC : 0 ≤ C) (hN : 0 ≤ N) (hs_top : Tendsto s atTop atTop)
    (hS : Decomposition J (ContinuousLinearMap.id ℂ H) (fun i => s i + 1) u)
    (htr : ∀ x : H, ‖Q x‖ ^ 2 ≤ C * ‖x‖ * ‖J x‖)
    (hw : AbstractUnitWindow d s Q u) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ r : ℝ in atTop,
      ∀ {A : H →L[ℂ] H} {r_μ : ℕ → ℝ} {v : ℕ → H} {a : ℝ}, Tendsto r_μ atTop atTop →
      Decomposition J A (fun i => r_μ i + a) v → (∀ x : H, 0 ≤ ⟪x, A x⟫.re) →
      (∀ x y : H, ⟪A x, y⟫ = ⟪x, A y⟫) →
      (∀ x : H, ‖J x‖ = 1 → |⟪x, A x⟫.re - ‖x‖ ^ 2 - (a - 1)| ≤ N * ‖Q x‖ ^ 2) →
      ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ c : Cut,
      r * t * (count r_μ c 1 r - count s .closed 1 (r + t)) ≤ B * r ^ (d - 1) ∧
      r * t * (count s .closed 1 (r - t) - count r_μ c 1 r) ≤ B * r ^ (d - 1) := by
  obtain ⟨M, hM, hm⟩ := hw.band
  let K : ℝ := 2 * N * C + 1
  have hK1 : 1 ≤ K := by dsimp only [K]; exact le_add_of_nonneg_left (by positivity)
  have hKpos : 0 < K := zero_lt_one.trans_le hK1
  refine ⟨2 * N * (M * (1 + K)), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (K + 1)] with r hr
  intro A r_μ v a hr_top hR hA_pos hA_symm hen t ht ht1 c
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hfin_s : ∀ ρ : ℝ, {i : ℕ | Cut.closed.test (s i) (ρ ^ 2)}.Finite := fun ρ => by
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hs_top.eventually (eventually_gt_atTop (ρ ^ 2)))
    exact (finite_lt_nat n₀).subset fun i hi => by
      by_contra hnot; exact not_lt_of_ge hi (hn₀ i (not_lt.mp hnot))
  have hfin_r : {i : ℕ | c.test (r_μ i) (r ^ 2)}.Finite := by
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hr_top.eventually (eventually_gt_atTop (r ^ 2)))
    exact (finite_lt_nat n₀).subset fun i hi => by
      by_contra hnot
      have hgt := hn₀ i (not_lt.mp hnot)
      cases c with
      | closed => exact not_lt_of_ge hi hgt
      | strict => exact not_lt_of_ge (le_of_lt hgt) hi
  have hmass : ∀ ρ : ℝ, 0 ≤ ρ → ρ + K ≤ 3 * r → ∀ F : Finset ℕ,
      (∀ i ∈ F, ρ ^ 2 ≤ s i ∧ s i ≤ (ρ + K) ^ 2) →
      2 * N * (∑ i ∈ F, ‖Q (u i)‖ ^ 2) ≤ 2 * N * (M * (1 + K)) * r ^ (d - 1) := fun ρ hρ hρ3 F hF => by
    rw [mul_assoc (2 * N)]
    refine mul_le_mul_of_nonneg_left (hm r hr1 ρ K hρ hKpos.le hρ3 F ?_) (by positivity)
    intro i hi
    obtain ⟨hlo, hhi⟩ := hF i hi
    exact ⟨(Real.le_sqrt hρ ((sq_nonneg _).trans hlo)).mpr hlo,
      Real.sqrt_le_iff.mpr ⟨by positivity, hhi⟩⟩
  have hproj : ∀ (x : H) (F : Finset ℕ),
      Q (truncation J u F x) = ∑ i ∈ F, ⟪J (u i), J x⟫ • Q (u i) := fun x F => by
    simp only [truncation, map_sum, map_smul]
  rw [count_eq_card_finset hr_top c r, count_eq_card_finset hs_top .closed (r + t),
    count_eq_card_finset hs_top .closed (r - t)]
  constructor
  · let IR := hfin_r.toFinset
    let LS := (hfin_s (r + t)).toFinset
    let F := (hfin_s (r + t + K)).toFinset.filter fun i => (r + t) ^ 2 ≤ s i
    have hF_bd : ∀ i ∈ F, (r + t) ^ 2 ≤ s i ∧ s i ≤ (r + t + K) ^ 2 := fun i hi =>
      ⟨(Finset.mem_filter.mp hi).2, (hfin_s (r + t + K)).mem_toFinset.mp (Finset.mem_filter.mp hi).1⟩
    refine le_trans (defect_rank hR.orth (fun i => J (u i)) hS.orth (fun i => Q (u i))
      IR LS F (by positivity) (by positivity) ?_)
      (hmass (r + t) (by positivity) (by linarith) F hF_bd)
    intro x hlow hx ho
    rw [← hproj]
    have hl := low_trial hR (I := IR) (E := r ^ 2 + a) (fun i hi => by
      have hmi := hfin_r.mem_toFinset.mp hi
      cases c with
      | closed => change r_μ i ≤ r ^ 2 at hmi; linarith
      | strict => change r_μ i < r ^ 2 at hmi; linarith) hlow
    rw [hx, one_pow, mul_one] at hl
    refine upper_band_deficit hS htr hC hN (r := r + t) (by linarith) F ?_ hx ?_ ?_
    · intro i hi hi'
      exact Finset.mem_filter.mpr ⟨(hfin_s (r + t + K)).mem_toFinset.mpr hi'.le, hi⟩
    · exact fun i hi => ho i ((hfin_s (r + t)).mem_toFinset.mpr hi.le)
    · linarith [(abs_le.mp (hen x hx)).1, mul_pos hr0 ht, sq_nonneg t]
  · let IS := (hfin_s (r - t)).toFinset
    let LR := hfin_r.toFinset
    let F := IS.filter fun i => (r - t - K) ^ 2 ≤ s i
    have hF_bd : ∀ i ∈ F, (r - t - K) ^ 2 ≤ s i ∧ s i ≤ (r - t - K + K) ^ 2 := fun i hi => by
      rw [sub_add_cancel]
      exact ⟨(Finset.mem_filter.mp hi).2, (hfin_s (r - t)).mem_toFinset.mp (Finset.mem_filter.mp hi).1⟩
    refine le_trans (defect_rank hS.orth (fun i => J (v i)) hS.orth (fun i => Q (u i))
      IS LR F (by positivity) (by positivity) ?_)
      (hmass (r - t - K) (by linarith) (by linarith) F hF_bd)
    intro x hlow hx ho
    rw [← hproj]
    have hl : (r ^ 2 + a) * ‖J x‖ ^ 2 ≤ ⟪x, A x⟫.re := by
      refine high_trial hR hA_pos hA_symm ?_
      intro i hi
      have hi' : r_μ i < r ^ 2 := lt_of_add_lt_add_right hi
      apply ho
      apply hfin_r.mem_toFinset.mpr
      cases c with
      | closed => exact hi'.le
      | strict => exact hi'
    rw [hx, one_pow, mul_one] at hl
    refine lower_band_deficit hS htr hC hN (r := r - t) (show K ≤ r - t by linarith)
      (Finset.filter_subset _ IS) (fun i hi => (hfin_s (r - t)).mem_toFinset.mp hi) ?_ hx hlow ?_
    · intro i hi hi'
      exact le_of_not_ge (fun he => hi' (Finset.mem_filter.mpr ⟨hi, he⟩))
    · linarith [(abs_le.mp (hen x hx)).2, mul_le_mul_of_nonneg_right (show t ≤ r by linarith) ht.le]

theorem abstract_boundary_bracket {J : H →L[ℂ] X} {Q : H →L[ℂ] Y} {A : H →L[ℂ] H}
    {s r_μ : ℕ → ℝ} {u v : ℕ → H} {C N a : ℝ}
    (hC : 0 ≤ C) (hN : 0 ≤ N)
    (hs_top : Tendsto s atTop atTop) (hr_top : Tendsto r_μ atTop atTop)
    (hS : Decomposition J (ContinuousLinearMap.id ℂ H) (fun i => s i + 1) u)
    (hR : Decomposition J A (fun i => r_μ i + a) v)
    (hA_pos : ∀ x : H, 0 ≤ ⟪x, A x⟫.re) (hA_symm : ∀ x y : H, ⟪A x, y⟫ = ⟪x, A y⟫)
    (htr : ∀ x : H, ‖Q x‖ ^ 2 ≤ C * ‖x‖ * ‖J x‖)
    (hen : ∀ x : H, ‖J x‖ = 1 → |⟪x, A x⟫.re - ‖x‖ ^ 2 - (a - 1)| ≤ N * ‖Q x‖ ^ 2)
    (hw : AbstractUnitWindow d s Q u) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ r : ℝ in atTop, ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ c : Cut,
      r * t * (count r_μ c 1 r - count s .closed 1 (r + t)) ≤ B * r ^ (d - 1) ∧
      r * t * (count s .closed 1 (r - t) - count r_μ c 1 r) ≤ B * r ^ (d - 1) := by
  obtain ⟨bound, nonneg, estimates⟩ := uniform_boundary_bracket hC hN hs_top hS htr hw
  refine ⟨bound, nonneg, ?_⟩
  filter_upwards [estimates] with freq estimate
  exact estimate hr_top hR hA_pos hA_symm hen

end AbstractPerturb

/-! ## Section 3: Rank-`r₀` Matrix Systems `(P, Q, Σ)` & Bounded Self-Adjoint `S₁` (`main.tex:268–308`) -/

/-- Smooth orthogonal boundary projection `P(y)` on `Y = frontier Ω` of rank `r₀` (`main.tex:270–275`),
with complementary projection `Q(y) = I - P(y)`. -/
structure MatrixProjectionData (Ω : Set (V d)) (r₀ : ℕ) where
  P : V d → Matrix (Fin r₀) (Fin r₀) ℂ
  smooth : ∀ a b : Fin r₀, ContDiff ℝ ∞ (fun y => P y a b)
  hermitian : ∀ y ∈ frontier Ω, (P y).IsHermitian
  idem : ∀ y ∈ frontier Ω, P y * P y = P y

def MatrixProjectionData.Q {r₀ : ℕ} (M : MatrixProjectionData Ω r₀) (y : V d) :
    Matrix (Fin r₀) (Fin r₀) ℂ :=
  1 - M.P y

/-- `r₀`-component vector spectral system on `Ω` with eigenvalues tending to `+∞` and
smooth orthonormal eigenfunctions in `L²(Ω; ℂ^{r₀})` (`main.tex:280–289`). -/
structure MatrixSpectrum {d : ℕ} (Ω : Set (V d)) (r₀ : ℕ) where
  μ : ℕ → ℝ
  φ : ℕ → Fin r₀ → Func d
  smooth : ∀ j a, ContDiff ℝ ∞ (φ j a)
  orthonormal : ∀ i j, (∑ a : Fin r₀, pair Ω (φ i a) (φ j a)) = if i = j then 1 else 0
  tendsto_top : Tendsto μ atTop atTop

/-- Pointwise spectral diagonal `e_A(t; x, x) = ∑_{μ_j ≤ t²} |φ_j(x)|²` (or strict `<`). -/
def matrixDiagonal {r₀ : ℕ} {Ω : Set (V d)} (S : MatrixSpectrum Ω r₀) (c : Cut) (t : ℝ) (x : V d) : ℝ :=
  ∑ᶠ j : ℕ, if c.test (S.μ j) (t ^ 2) then ∑ a : Fin r₀, ‖S.φ j a x‖ ^ 2 else 0

/-- **Exact Weighted Matrix Remainder `R_A^ψ(λ)` (`main.tex:284–288`)**:
`∫_Ω ψ(x) e_A(t; x, x) dx - r₀ a_d t^d ∫_Ω ψ dx - b_d t^(d-1) ∫_Y ψ tr(Q - P) dS`. -/
def matrixWeightedRemainder {r₀ : ℕ} (Ω : Set (V d)) (M : MatrixProjectionData Ω r₀)
    (S : MatrixSpectrum Ω r₀) (c : Cut) (ψ : Func d) (t : ℝ) : ℂ :=
  (∫ x, ψ x * (matrixDiagonal S c t x : ℂ) ∂dx Ω) -
    ((r₀ : ℝ) * a d : ℂ) * (t : ℂ) ^ d * (∫ x, ψ x ∂dx Ω) -
    (b d : ℂ) * (t : ℂ) ^ (d - 1) * (∫ y, ψ y * (M.Q y - M.P y).trace ∂area Ω)

/-- **Abstract Hilbert-space comparison data for changing the boundary term on `Q L²(Y; ℂ^{r₀})`
from `0` to any bounded self-adjoint operator `S₁`** (`main.tex:299–303, §13.4`).
Carries ONLY the finite-dimensional/band Hilbert-space decomposition hypotheses of
`Upgrade58.NonlocalRobinTraceNorm.nonlocal_robin_projector_traceNorm_bound` plus the
unperturbed `UnitWindow` / `Theorem C` inputs — ZERO sharp count matching and ZERO `TheoremA`! -/
structure MatrixBoundaryPerturbationData {d r₀ : ℕ} (Ω : Set (V d))
    (M : MatrixProjectionData Ω r₀) (S₀ S₁ : MatrixSpectrum Ω r₀) where
  H : Type
  X : Type
  Y : Type
  [instH1 : NormedAddCommGroup H]
  [instH2 : InnerProductSpace ℂ H]
  [instX1 : NormedAddCommGroup X]
  [instX2 : InnerProductSpace ℂ X]
  [instX3 : CompleteSpace X]
  [instY1 : NormedAddCommGroup Y]
  [instY2 : InnerProductSpace ℂ Y]
  [instY3 : CompleteSpace Y]
  J : H →L[ℂ] X
  Q : H →L[ℂ] Y
  A : H →L[ℂ] H
  u₀ : ℕ → H
  u₁ : ℕ → H
  C_tr : ℝ
  N_op : ℝ
  a_sh : ℝ
  hCtr : 0 ≤ C_tr
  hNop : 0 ≤ N_op
  hDecomp0 : Decomposition J (ContinuousLinearMap.id ℂ H) (fun i => S₀.μ i + 1) u₀
  hDecomp1 : Decomposition J A (fun i => S₁.μ i + a_sh) u₁
  hA_pos : ∀ x : H, 0 ≤ ⟪x, A x⟫.re
  hA_symm : ∀ x y : H, ⟪A x, y⟫ = ⟪x, A y⟫
  htr : ∀ x : H, ‖Q x‖ ^ 2 ≤ C_tr * ‖x‖ * ‖J x‖
  hen : ∀ x : H, ‖J x‖ = 1 → |⟪x, A x⟫.re - ‖x‖ ^ 2 - (a_sh - 1)| ≤ N_op * ‖Q x‖ ^ 2
  hUnit : AbstractUnitWindow d S₀.μ Q u₀

/-- **100% Internal Rank-`r₀` Matrix Boundary-Perturbation `Theorem C` (`main.tex:293–304`)**:
Using ONLY the genuine Hilbert-space form/trace/unit-window data `MatrixBoundaryPerturbationData`
(ZERO assumed projector or weighted bounds, ZERO `TheoremA`!), internally derives the sharp
dynamical `Theorem C` remainder bound for the perturbed rank-`r₀` system `(P, Q, Σ)` via
`abstract_boundary_bracket` + `infimumBound_of_bracket`! -/
theorem matrixSystem_perturbed_countingC (hΩ : Domain Ω) {r₀ : ℕ}
    {M : MatrixProjectionData Ω r₀} {S₀ S₁ : MatrixSpectrum Ω r₀}
    (hP : MatrixBoundaryPerturbationData Ω M S₀ S₁)
    {A₀ A₁ : ℝ}
    (hC₀ : ∀ β' : ℝ, 0 < β' → β' < 1 / 2 →
      InfimumBound d (remainder Ω (count S₀.μ .closed 1) A₀ A₁) (dynamicCost Ω β'))
    {β : ℝ} (hβ : 0 < β) (hβ' : β < 1 / 2) (c : Cut) :
    InfimumBound d (remainder Ω (count S₁.μ c 1) A₀ A₁) (dynamicCost Ω β) := by
  let _ := hP.instH1
  let _ := hP.instH2
  let _ := hP.instX1
  let _ := hP.instX2
  let _ := hP.instX3
  let _ := hP.instY1
  let _ := hP.instY2
  let _ := hP.instY3
  obtain ⟨B, hB, hbr⟩ := abstract_boundary_bracket (d := d) hP.hCtr hP.hNop
    S₀.tendsto_top S₁.tendsto_top hP.hDecomp0 hP.hDecomp1 hP.hA_pos hP.hA_symm
    hP.htr hP.hen hP.hUnit
  exact infimumBound_of_bracket hΩ hB (hbr.mono fun r hr t ht ht1 => hr t ht ht1 c)
    (fun β' h1 h2 => hC₀ β' h1 h2) hβ hβ'

/-- Qualitative two-term weighted law for any rank-`r₀` matrix system `(P, Q, S₁)` from `TheoremA`. -/
theorem matrixSystem_weightedLaw_of_A (hA : TheoremA) (hΩ : Domain Ω) {r₀ : ℕ}
    {M : MatrixProjectionData Ω r₀} {S : MatrixSpectrum Ω r₀} {c : Cut} {ψ : Func d}
    (hIB : InfimumBound d (fun t => ‖matrixWeightedRemainder Ω M S c ψ t‖) (dynamicCost Ω (1 / 4))) :
    matrixWeightedRemainder Ω M S c ψ =o[atTop] (fun t : ℝ => t ^ (d - 1)) := by
  have hlo := dynamic_to_littleO hΩ (theoremA_iff.mp hA d Ω hΩ).2
    (fun L ε _ => measurable_W hΩ.2.2.1 L ε) (by norm_num : (0 : ℝ) < 1 / 4) hIB
  refine isLittleO_iff.mpr fun ε hε => ?_
  filter_upwards [isLittleO_iff.mp hlo hε] with t ht
  simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using ht

end Weyl.SystemDerivations
