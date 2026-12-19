module

public import TwoTermWeylLawLean.ShortTimeWiring.WeightedTauber
public import TwoTermWeylLawLean.Upgrade58.HeatDifference
public import TwoTermWeylLawLean.Upgrade58.ScalarTransfer
public import TwoTermWeylLawLean.Upgrade58.CountBracket
public import TwoTermWeylLawLean.Upgrade58.ShellCount
public import TwoTermWeylLawLean.Upgrade58.ScalarInterior
public import TwoTermWeylLawLean.Reduction

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate BigOperators

namespace Weyl.ShortTime
open Weyl.Dyn Dirichlet Boundary Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

/-!
# Boundary Short-Time Density, Nonlocal Robin Trace-Norm (`eq:nuclear`), Weighted `Theorem C`,
and Internal Derivation of `WeightedLaw` & `ScalarB` (`main.tex §12.4, §13.4, §13.5`)

Implements:
1. `BoundaryShortTimeDensityBound` (`main.tex:2069`, Ivrii Thm. 7.2.17(ii)) → `UnitWindow hS`
   (`eq:bandmass`).
2. `dynamicInf`, `1 / log t ≤ dynamicInf Ω β t`, and speed-change monotonicity
   `dynamicInf Ω β' u ≤ 4 * dynamicInf Ω β t` for `c₁ t ≤ u ≤ c₂ t` (`main.tex:2288–2296`).
3. Unconditional heat-trace bounds for constant Robin endpoints from `CountGrowth` + `UnitWindow`
   (ZERO `TheoremA`!).
4. Full nonlocal bounded symmetric Robin comparison (`eq:nuclear` projector trace-norm bound +
   weighted `Theorem C` for ALL bounded symmetric `U` and ALL smooth complex `ψ`, ZERO `TheoremA`!).
5. Internal derivation of `WeightedLaw` (ALL `Partition Ω D`, ALL symmetric `U`, ALL smooth `ψ`,
   BOTH cutoffs) and `ScalarB` (ALL walls, ALL rough `MemLp σ ⊤`, ALL powers `m ≥ 1`, BOTH cutoffs)
   from `TheoremA` + `Qualitative.dynamic_to_littleO` (dismantling the weighted/scalar half of P0-1!).
-/

/-! ## Section 1: Boundary Short-Time Density Bound (`main.tex:2069`) → `UnitWindow hS` -/

/-- **Boundary Diagonal Short-Time Density Bound (`main.tex:2069`, Ivrii Thm. 7.2.17(ii))**:
For every sufficiently small cutoff time `s₀ > 0`, the boundary diagonal spectral sum satisfies
`∑_j k_{s₀}(1/h - h μ_j) ‖φ_j|_Y‖₂² ≤ C h^(1-d)` uniformly for small `h > 0`.
Mentions NO Weyl constants, NO sharp counts, NO nonperiodicity, and NO `UnitWindow`. -/
def BoundaryShortTimeDensityBound {d : ℕ} {Ω D : Set (V d)} {S : Spectrum d}
    (hS : Realization Ω D (constantOp Ω 0) S) : Prop :=
  ∃ s₁ : ℝ, 0 < s₁ ∧ ∀ s₀ : ℝ, 0 < s₀ → s₀ ≤ s₁ →
    ∃ (h₀ C : ℝ), 0 < h₀ ∧ 0 ≤ C ∧
      ∀ h : ℝ, 0 < h → h ≤ h₀ →
        Summable (fun j : ℕ => kT s₀ (1 / h - h * S.μ j) * ‖wallVector hS j‖ ^ 2) ∧
        (∑' j : ℕ, kT s₀ (1 / h - h * S.μ j) * ‖wallVector hS j‖ ^ 2) ≤ C * h ^ (1 - (d : ℝ))

/-- Universal boundary short-time density bound across all smooth domains and boundary partitions. -/
def AllBoundaryShortTimeDensityBound : Prop :=
  ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω → ∀ (D : Set (V d)), Partition Ω D →
    ∀ (S : Spectrum d) (hS : Realization Ω D (constantOp Ω 0) S),
      BoundaryShortTimeDensityBound hS

/-- **Internal Derivation of `UnitWindow hS` (`eq:bandmass`, `main.tex:2069–2074`)**:
Choosing `s₀` small enough that `k_{s₀} ≥ c₀ s₀ > 0` on `[-3, 3]` and setting `h = 1 / n`,
positivity of every term immediately yields `bandMass hS I ≤ A * (1 + n)^(d - 1)` for all `n : ℕ`. -/
theorem unitWindow_of_boundaryShortTime (hΩ : Domain Ω)
    {hS : Realization Ω D (constantOp Ω 0) S}
    (hbnd : BoundaryShortTimeDensityBound hS) :
    UnitWindow hS := by
  have hd1 : 1 ≤ d := le_trans (by decide) hΩ.1
  obtain ⟨c₀, c₁, hc₀, hc₁, hker_pos⟩ := ker_pos_on_ball
  obtain ⟨s₁, hs₁, hs_all⟩ := hbnd
  let s₀ : ℝ := min s₁ (c₁ / 3)
  have hs₀ : 0 < s₀ := lt_min hs₁ (by positivity)
  have hs₀_le1 : s₀ ≤ s₁ := min_le_left _ _
  have hs₀_le2 : 3 * s₀ ≤ c₁ := by
    have : s₀ ≤ c₁ / 3 := min_le_right _ _
    linarith
  obtain ⟨h₀, C, hh₀, hC0, hsum_bd⟩ := hs_all s₀ hs₀ hs₀_le1
  have hk_lb : ∀ u : ℝ, |u| ≤ 3 → s₀ * c₀ ≤ kT s₀ u := fun u hu => by
    unfold kT
    have hsu : |s₀ * u| ≤ c₁ := by
      rw [abs_mul, abs_of_pos hs₀]
      calc s₀ * |u| ≤ s₀ * 3 := mul_le_mul_of_nonneg_left hu hs₀.le
        _ ≤ c₁ := by linarith
    exact mul_le_mul_of_nonneg_left (hker_pos (s₀ * u) hsu) hs₀.le
  let N₀ : ℕ := max 2 (Nat.ceil h₀⁻¹)
  let M_low : ℝ := bandMass hS (lowSet hS .closed ((N₀ : ℝ) + 1))
  have hMlow0 : 0 ≤ M_low := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let A : ℝ := max (C / (s₀ * c₀)) M_low + 1
  refine ⟨A, by positivity, fun n I hI => ?_⟩
  by_cases hn : N₀ ≤ n
  · have hn2 : 2 ≤ n := (le_max_left 2 _).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    let h : ℝ := ((n : ℝ))⁻¹
    have hh_pos : 0 < h := inv_pos.mpr hn_pos
    have hh_le : h ≤ h₀ := by
      have hceil : h₀⁻¹ ≤ (n : ℝ) := (Nat.le_ceil h₀⁻¹).trans (by exact_mod_cast (le_max_right 2 _).trans hn)
      simpa [h] using inv_anti₀ (inv_pos.mpr hh₀) hceil
    obtain ⟨hsumm, htsum_le⟩ := hsum_bd h hh_pos hh_le
    have h1divh : 1 / h = (n : ℝ) := by dsimp only [h]; rw [one_div, inv_inv]
    have hmem_bd : ∀ i ∈ I, |1 / h - h * S.μ i| ≤ 3 := fun i hi => by
      have hfl : ⌊Real.sqrt (S.μ i)⌋₊ = n := hI i hi
      have hlo_sq : (n : ℝ) ≤ Real.sqrt (S.μ i) := by
        rw [← hfl]; exact Nat.floor_le (Real.sqrt_nonneg _)
      have hhi_sq : Real.sqrt (S.μ i) < (n : ℝ) + 1 := by
        rw [← hfl]; exact Nat.lt_floor_add_one _
      have hμ_ge : (n : ℝ) ^ 2 ≤ S.μ i := by
        have hpos_r : 0 < Real.sqrt (S.μ i) := hn_pos.trans_le hlo_sq
        have hμ_pos : 0 < S.μ i := by
          by_contra hle; push Not at hle; rw [Real.sqrt_eq_zero_of_nonpos hle] at hpos_r; linarith
        rw [← Real.sq_sqrt hμ_pos.le]
        exact pow_le_pow_left₀ hn_pos.le hlo_sq 2
      have hμ_lt : S.μ i < ((n : ℝ) + 1) ^ 2 := by
        have hμ_pos : 0 < S.μ i := lt_of_lt_of_le (sq_pos_of_pos hn_pos) hμ_ge
        rw [← Real.sq_sqrt hμ_pos.le]
        exact pow_lt_pow_left₀ hhi_sq (Real.sqrt_nonneg _) (by decide)
      have hdiv_ge : (n : ℝ) ≤ h * S.μ i := by
        dsimp only [h]; rw [inv_mul_eq_div, le_div_iff₀ hn_pos]; nlinarith
      have hdiv_lt : h * S.μ i < (n : ℝ) + 2 + 1 / (n : ℝ) := by
        dsimp only [h]; rw [inv_mul_eq_div, div_lt_iff₀ hn_pos]
        have h1 : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp [hn_pos.ne']
        nlinarith [hμ_lt]
      have hinv_le1 : 1 / (n : ℝ) ≤ 1 := by
        rw [div_le_one hn_pos]; exact_mod_cast (show 1 ≤ n by omega)
      rw [h1divh, abs_le]; constructor <;> linarith
    have hsum_I : (s₀ * c₀) * bandMass hS I ≤ ∑' j : ℕ, kT s₀ (1 / h - h * S.μ j) * ‖wallVector hS j‖ ^ 2 := by
      unfold bandMass; rw [Finset.mul_sum]
      calc (∑ i ∈ I, (s₀ * c₀) * ‖wallVector hS i‖ ^ 2)
          ≤ ∑ i ∈ I, kT s₀ (1 / h - h * S.μ i) * ‖wallVector hS i‖ ^ 2 :=
            Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hk_lb _ (hmem_bd i hi)) (sq_nonneg _)
        _ ≤ ∑' j : ℕ, kT s₀ (1 / h - h * S.μ j) * ‖wallVector hS j‖ ^ 2 :=
            hsumm.sum_le_tsum I (fun j _ => mul_nonneg (kT_nonneg hs₀.le _) (sq_nonneg _))
    have hhd : h ^ (1 - (d : ℝ)) = (n : ℝ) ^ (d - 1) := by
      have hsub : (1 - (d : ℝ)) = -((d - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hd1, Nat.cast_one]; ring
      rw [hsub, Real.rpow_neg hh_pos.le, Real.rpow_natCast, show h = ((n : ℝ))⁻¹ from rfl, inv_pow, inv_inv]
    have hbm_le : bandMass hS I ≤ (C / (s₀ * c₀)) * (n : ℝ) ^ (d - 1) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hs₀ hc₀), mul_comm (bandMass hS I)]
      exact hsum_I.trans (hhd ▸ htsum_le)
    calc bandMass hS I ≤ (C / (s₀ * c₀)) * (n : ℝ) ^ (d - 1) := hbm_le
      _ ≤ A * (1 + (n : ℝ)) ^ (d - 1) := mul_le_mul
          (le_trans (le_max_left _ _) (by dsimp only [A]; linarith))
          (pow_le_pow_left₀ hn_pos.le (by linarith) _) (pow_nonneg hn_pos.le _) (by positivity)
  · push Not at hn
    have hsub : I ⊆ lowSet hS .closed ((N₀ : ℝ) + 1) := fun i hi => by
      have hfl : ⌊Real.sqrt (S.μ i)⌋₊ = n := hI i hi
      have hlt : Real.sqrt (S.μ i) < (n : ℝ) + 1 := by rw [← hfl]; exact Nat.lt_floor_add_one _
      have hle_N : Real.sqrt (S.μ i) ≤ (N₀ : ℝ) + 1 := by
        have hn' : (n : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hn.le
        linarith
      have hsq : S.μ i ≤ ((N₀ : ℝ) + 1) ^ 2 := by
        by_cases hμ0 : 0 ≤ S.μ i
        · rw [← Real.sq_sqrt hμ0]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hle_N 2
        · linarith [sq_nonneg ((N₀ : ℝ) + 1)]
      exact (hS.finite .closed _).mem_toFinset.mpr hsq
    have hle1 : bandMass hS I ≤ M_low :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    have hpow1 : (1 : ℝ) ≤ (1 + (n : ℝ)) ^ (d - 1) := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    calc bandMass hS I ≤ M_low := hle1
      _ ≤ A * 1 := by dsimp only [A]; linarith [le_max_right (C / (s₀ * c₀)) M_low]
      _ ≤ A * (1 + (n : ℝ)) ^ (d - 1) := mul_le_mul_of_nonneg_left hpow1 (by positivity)

/-! ## Section 2: `dynamicInf`, `1 / log t ≤ dynamicInf`, and Speed-Change Monotonicity (`main.tex:2286–2296`) -/

/-- Dynamic error infimum `𝓔_β(t) = inf_{2 ≤ L ≤ log t} (1/L + ∫ W_{L, t^{-β}} dL)`. -/
def dynamicInf (Ω : Set (V d)) (β t : ℝ) : ℝ :=
  sInf (dynamicCost Ω β t '' admissibleTimes t)

theorem dynamicInf_nonneg (Ω : Set (V d)) (β t : ℝ) : 0 ≤ dynamicInf Ω β t :=
  Real.sInf_nonneg fun _ ⟨_, _, h⟩ => h ▸ dynamic_nonneg Ω β t _

/-- `1 / log t ≤ 𝓔_β(t)` for all `t ≥ exp 2` (`main.tex:2291`). -/
theorem one_div_log_le_dynamicInf (Ω : Set (V d)) (β : ℝ) {t : ℝ} (ht : Real.exp 2 ≤ t) :
    1 / Real.log t ≤ dynamicInf Ω β t := by
  have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos 2) ht
  have hlog2 : (2 : ℝ) ≤ Real.log t := by
    have := Real.log_le_log (Real.exp_pos 2) ht; rwa [Real.log_exp] at this
  have hne : (dynamicCost Ω β t '' admissibleTimes t).Nonempty :=
    ⟨dynamicCost Ω β t 2, ⟨2, ⟨le_rfl, by simpa using hlog2⟩, rfl⟩⟩
  apply le_csInf hne
  rintro _ ⟨L, hL, rfl⟩
  have hLpos : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by have := hL.1; omega)
  have hinv : 1 / Real.log t ≤ 1 / (L : ℝ) := one_div_le_one_div_of_le hLpos hL.2
  have hw : 0 ≤ ∫ z, W Ω L (t ^ (-β)) z ∂liouville Ω := integral_nonneg fun _ => W_nonneg
  unfold dynamicCost; linarith

/-- **Speed-change monotonicity (`main.tex:2288–2296`)**:
For any `0 < c₁ ≤ c₂` and `0 < β < β' < 1/2`, eventually `𝓔_{β'}(u) ≤ 4 · 𝓔_β(λ)`
uniformly for all `u ∈ [c₁ λ, c₂ λ]`. -/
theorem dynamicInf_speed_change (hΩ : Domain Ω) {c₁ c₂ β β' : ℝ}
    (hc₁ : 0 < c₁) (_hc₂ : c₁ ≤ c₂) (_hβ : 0 < β) (hβlt : β < β') :
    ∀ᶠ r : ℝ in atTop, ∀ u ∈ Icc (c₁ * r) (c₂ * r),
      dynamicInf Ω β' u ≤ 4 * dynamicInf Ω β r := by
  have hdiff : 0 < β' - β := sub_pos.mpr hβlt
  have hpow_lim : Tendsto (fun r : ℝ => r ^ (β' - β)) atTop atTop :=
    tendsto_rpow_atTop hdiff
  have hlog_lim : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  filter_upwards [eventually_ge_atTop (Real.exp 4),
    hpow_lim.eventually (eventually_ge_atTop (c₁ ^ (-β'))),
    hlog_lim.eventually (eventually_ge_atTop (max 4 (-2 * Real.log c₁)))] with r hr4 hrpow hrlog
  intro u hu
  have hr_pos : 0 < r := lt_of_lt_of_le (Real.exp_pos 4) hr4
  have hu_pos : 0 < u := lt_of_lt_of_le (mul_pos hc₁ hr_pos) hu.1
  have hlog_r_ge4 : 4 ≤ Real.log r := le_trans (le_max_left _ _) hrlog
  have hlog_u_ge_half : Real.log r / 2 ≤ Real.log u := by
    have h1 : Real.log (c₁ * r) ≤ Real.log u := Real.log_le_log (mul_pos hc₁ hr_pos) hu.1
    rw [Real.log_mul hc₁.ne' hr_pos.ne'] at h1
    have h2 : -2 * Real.log c₁ ≤ Real.log r := le_trans (le_max_right _ _) hrlog
    linarith
  have hlog_u_ge2 : 2 ≤ Real.log u := by linarith
  have htol : u ^ (-β') ≤ r ^ (-β) := by
    have h1 : u ^ (-β') ≤ (c₁ * r) ^ (-β') := by
      rw [Real.rpow_neg hu_pos.le, Real.rpow_neg (mul_pos hc₁ hr_pos).le]
      exact inv_anti₀ (Real.rpow_pos_of_pos (mul_pos hc₁ hr_pos) β')
        (Real.rpow_le_rpow (mul_pos hc₁ hr_pos).le hu.1 (by linarith))
    have h2 : (c₁ * r) ^ (-β') = c₁ ^ (-β') * r ^ (-β') :=
      Real.mul_rpow hc₁.le hr_pos.le
    have h3 : c₁ ^ (-β') * r ^ (-β') ≤ r ^ (-β) := by
      have hmul := mul_le_mul_of_nonneg_right hrpow (Real.rpow_nonneg hr_pos.le (-β'))
      rw [← Real.rpow_add hr_pos, show β' - β + -β' = -β by ring] at hmul
      exact hmul
    exact h1.trans (h2 ▸ h3)
  have hne_r : (dynamicCost Ω β r '' admissibleTimes r).Nonempty :=
    ⟨dynamicCost Ω β r 2, ⟨2, ⟨le_rfl, by norm_num; linarith⟩, rfl⟩⟩
  have hbb_u : BddBelow (dynamicCost Ω β' u '' admissibleTimes u) :=
    ⟨0, by rintro _ ⟨_, _, rfl⟩; exact dynamic_nonneg _ _ _ _⟩
  have hle_all : ∀ L ∈ admissibleTimes r, dynamicInf Ω β' u ≤ 4 * dynamicCost Ω β r L := fun L hL => by
    let K : ℕ := max 2 (L / 2)
    have hK2 : 2 ≤ K := le_max_left 2 _
    have hK_le_L : K ≤ L := max_le hL.1 (Nat.div_le_self L 2)
    have hK_log : (K : ℝ) ≤ Real.log u := by
      by_cases h2 : L / 2 ≤ 2
      · have hKeq : K = 2 := max_eq_left h2
        rw [hKeq]; norm_num; exact hlog_u_ge2
      · push Not at h2
        have hKeq : K = L / 2 := max_eq_right h2.le
        rw [hKeq]
        have hdiv : ((L / 2 : ℕ) : ℝ) ≤ (L : ℝ) / 2 := by
          have : 2 * (L / 2) ≤ L := Nat.mul_div_le L 2
          have hcast : (2 : ℝ) * ((L / 2 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast this
          linarith
        exact hdiv.trans ((div_le_div_of_nonneg_right hL.2 zero_le_two).trans hlog_u_ge_half)
    have hK_adm : K ∈ admissibleTimes u := ⟨hK2, hK_log⟩
    have hstep1 : dynamicInf Ω β' u ≤ dynamicCost Ω β' u K :=
      csInf_le hbb_u (mem_image_of_mem _ hK_adm)
    have hinv_K : 1 / (K : ℝ) ≤ 4 * (1 / (L : ℝ)) := by
      have hKpos : 0 < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
      have hLpos : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by have := hL.1; omega)
      have hL_le_4K : (L : ℝ) ≤ 4 * (K : ℝ) := by
        have hdiv : L ≤ 2 * (L / 2) + 1 := by omega
        have hKge : L / 2 ≤ K := le_max_right 2 _
        have hK2' : 2 ≤ K := hK2
        have hnat : L ≤ 4 * K := by omega
        exact_mod_cast hnat
      rw [mul_one_div, div_le_div_iff₀ hKpos hLpos, one_mul]; exact hL_le_4K
    have hW_le : (∫ z, W Ω K (u ^ (-β')) z ∂liouville Ω) ≤ ∫ z, W Ω L (r ^ (-β)) z ∂liouville Ω := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => W_nonneg)
        (W_integrable hΩ (measurable_W hΩ.2.2.1 L (r ^ (-β))))
        (Eventually.of_forall fun z => W_mono hK_le_L htol)
    have hW_nn : 0 ≤ ∫ z, W Ω L (r ^ (-β)) z ∂liouville Ω := integral_nonneg fun _ => W_nonneg
    refine hstep1.trans ?_
    unfold dynamicCost; linarith
  -- Convert `∀ L ∈ admissibleTimes r, dynamicInf Ω β' u ≤ 4 * dynamicCost Ω β r L` into `≤ 4 * sInf`
  have hdiv : dynamicInf Ω β' u / 4 ≤ dynamicInf Ω β r := by
    apply le_csInf hne_r
    rintro _ ⟨L, hL, rfl⟩
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4), mul_comm]
    exact hle_all L hL
  linarith

/-- Transfer of `InfimumBound d R (dynamicCost Ω β')` under any linear frequency scaling
or perturbation `f r ∈ [c₁ r, c₂ r]`, trading `β' > β` back to `β`. -/
theorem infimumBound_speed_change (hΩ : Domain Ω) {c₁ c₂ β β' : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hβ : 0 < β) (hβlt : β < β')
    {R : ℝ → ℝ} (hR : InfimumBound d R (dynamicCost Ω β'))
    {f : ℝ → ℝ} (hf : ∀ᶠ r in atTop, f r ∈ Icc (c₁ * r) (c₂ * r)) :
    InfimumBound d (fun r => R (f r)) (dynamicCost Ω β) := by
  obtain ⟨C, hC, hev⟩ := hR
  have hf_top : Tendsto f atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hf
    refine ⟨max R₀ (M / c₁), fun r hr => ?_⟩
    have h1 := (hR₀ r (le_trans (le_max_left _ _) hr)).1
    have h2 : M / c₁ ≤ r := le_trans (le_max_right _ _) hr
    have h3 : M ≤ c₁ * r := by rwa [div_le_iff₀ hc₁, mul_comm] at h2
    exact h3.trans h1
  have hc₂_pos : 0 < c₂ := hc₁.trans_le hc₂
  refine ⟨4 * C * c₂ ^ (d - 1), by positivity, ?_⟩
  filter_upwards [hf_top.eventually hev, hf,
    dynamicInf_speed_change hΩ hc₁ hc₂ hβ hβlt, eventually_gt_atTop (0 : ℝ)] with r hRr hfr hsp hrp
  have hf_pos : 0 < f r := lt_of_lt_of_le (mul_pos hc₁ hrp) hfr.1
  unfold normalized at hRr ⊢
  change |R (f r)| / (f r) ^ (d - 1) ≤ C * dynamicInf Ω β' (f r) at hRr
  change |R (f r)| / r ^ (d - 1) ≤ (4 * C * c₂ ^ (d - 1)) * dynamicInf Ω β r
  have h1 : |R (f r)| ≤ C * dynamicInf Ω β' (f r) * (f r) ^ (d - 1) :=
    (div_le_iff₀ (pow_pos hf_pos _)).mp hRr
  have h2 : (f r) ^ (d - 1) ≤ c₂ ^ (d - 1) * r ^ (d - 1) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hf_pos.le hfr.2 _
  have h3 := hsp (f r) hfr
  have h4 : |R (f r)| ≤ (4 * C * c₂ ^ (d - 1)) * dynamicInf Ω β r * r ^ (d - 1) := by
    calc |R (f r)| ≤ C * dynamicInf Ω β' (f r) * (f r) ^ (d - 1) := h1
      _ ≤ C * (4 * dynamicInf Ω β r) * (c₂ ^ (d - 1) * r ^ (d - 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h3 hC.le) h2 (pow_nonneg hf_pos.le _)
            (mul_nonneg hC.le (mul_nonneg (by norm_num) (dynamicInf_nonneg Ω β r)))
      _ = (4 * C * c₂ ^ (d - 1)) * dynamicInf Ω β r * r ^ (d - 1) := by ring
  exact (div_le_iff₀ (pow_pos hrp _)).mpr h4

/-- Any `O(r^(d-1) / log r)` error automatically satisfies `InfimumBound d _ (dynamicCost Ω β)`. -/
theorem infimumBound_of_bigO_inv_log {Ω : Set (V d)} {β : ℝ} {R : ℝ → ℝ}
    (h : ∃ C : ℝ, 0 < C ∧ ∀ᶠ r in atTop, |R r| ≤ C * r ^ (d - 1) / Real.log r) :
    InfimumBound d R (dynamicCost Ω β) := by
  obtain ⟨C, hC, hev⟩ := h
  refine ⟨C, hC, ?_⟩
  filter_upwards [hev, eventually_ge_atTop (Real.exp 2)] with r hr hr2
  have hrp : 0 < r := lt_of_lt_of_le (Real.exp_pos 2) hr2
  unfold normalized
  change |R r| / r ^ (d - 1) ≤ C * dynamicInf Ω β r
  have h1 : |R r| / r ^ (d - 1) ≤ C * (1 / Real.log r) := by
    rw [div_le_iff₀ (pow_pos hrp _)]
    refine hr.trans_eq ?_; ring
  exact h1.trans (mul_le_mul_of_nonneg_left (one_div_log_le_dynamicInf Ω β hr2) hC.le)

/-! ## Section 3: Unconditional Heat Bounds & Polynomial Shift Lemmas (ZERO `TheoremA`) -/

/-- Unconditional heat-trace bounds for constant Robin endpoints `(M, P)` using ONLY
`CountGrowth.count_growth` + `AbelHeat.heat_growth` + `UnitWindow.cumulative` +
`HeatDifference.heat_difference` — ZERO `TheoremA` / nonperiodicity required! -/
theorem heat_bounds_of_unitWindow (hΩ : Domain Ω) (hD : MeasurableSet D)
    {hS : Realization Ω D (constantOp Ω 0) S} (hw : UnitWindow hS)
    {p m : ℝ} {P M : Spectrum d}
    (hm : Realization Ω D (constantOp Ω m) M)
    (hp : Realization Ω D (constantOp Ω p) P) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ᶠ r : ℝ in atTop,
      let t := (r ^ 2)⁻¹
      Summable (heatTerm M t) ∧ (∑' j, heatTerm M t j) ≤ A * r ^ d ∧
      (∑' j, heatTerm M t j) - (∑' j, heatTerm P t j) ≤ B * t ^ (1 - (d : ℝ) / 2) := by
  obtain ⟨BM, hBM0, hBM⟩ := count_growth hΩ hD (constantOp_symm Ω m) hm
  obtain ⟨BP, hBP0, hBP⟩ := count_growth hΩ hD (constantOp_symm Ω p) hp
  have hlowM : ∀ᶠ r : ℝ in atTop, ∑ _i ∈ lowSet hm .closed r, (1 : ℝ) ≤ BM * r ^ d := by
    filter_upwards [hBM] with r hr
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, low_count hm] using hr .closed
  have hlowP : ∀ᶠ r : ℝ in atTop, ∑ _i ∈ lowSet hp .closed r, (1 : ℝ) ≤ BP * r ^ d := by
    filter_upwards [hBP] with r hr
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, low_count hp] using hr .closed
  obtain ⟨A, hA0, haM⟩ := heat_growth hm (w := fun _ => 1) (fun _ => zero_le_one) hBM0 hlowM
  obtain ⟨_, _, haP⟩ := heat_growth hp (w := fun _ => 1) (fun _ => zero_le_one) hBP0 hlowP
  obtain ⟨K, hK0, hkM⟩ := hw.cumulative hΩ hm
  obtain ⟨C, hC0, hcM⟩ := heat_growth hm (w := fun j => ‖wallVector hm j‖ ^ 2)
    (fun _ => sq_nonneg _) hK0 hkM
  let N : ℝ := ‖constantOp Ω p - constantOp Ω m‖
  refine ⟨A, N * C, hA0, by positivity, ?_⟩
  filter_upwards [haM, haP, hcM, eventually_ge_atTop (1 : ℝ)] with r h₁ h₂ h₃ hr1
  have hrp : 0 < r := by linarith
  let t : ℝ := (r ^ 2)⁻¹
  have ht : 0 < t := by positivity
  simp only [mul_one] at h₁ h₂
  refine ⟨h₁.1, h₁.2, ?_⟩
  have hpow : t ^ (1 - (d : ℝ) / 2) = t * r ^ d := by
    dsimp only [t]
    rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast r 2, ← Real.rpow_mul hrp.le,
      ← Real.rpow_neg hrp.le, ← Real.rpow_neg hrp.le, ← Real.rpow_natCast r d, ← Real.rpow_add hrp]
    congr 1; push_cast; ring
  rw [hpow]
  exact (heat_difference hΩ (constantOp_symm Ω p) hp hm ht h₂.1 h₁.1 h₃.1).trans
    ((mul_le_mul_of_nonneg_left h₃.2 (by positivity : 0 ≤ t * N)).trans_eq (by ring))

/-- Elementary polynomial shift estimate `|(r ± 1/log r)^k - r^k| ≤ C r^(k-1) / log r`. -/
theorem pow_shift_inv_log (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℝ in atTop,
      |(r + 1 / Real.log r) ^ k - r ^ k| ≤ C * r ^ (k - 1) / Real.log r ∧
      |r ^ k - (r - 1 / Real.log r) ^ k| ≤ C * r ^ (k - 1) / Real.log r := by
  let C : ℝ := (k : ℝ) * 2 ^ k + 1
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp 2)] with r hr2
  have hr_pos : 0 < r := lt_of_lt_of_le (Real.exp_pos 2) hr2
  have hr_ge2 : 2 ≤ r := le_trans (by have := Real.add_one_le_exp (2 : ℝ); linarith) hr2
  have hlog2 : 2 ≤ Real.log r := by
    have := Real.log_le_log (Real.exp_pos 2) hr2; rwa [Real.log_exp] at this
  have hlog_pos : 0 < Real.log r := by linarith
  have hstep : 1 / Real.log r ≤ r / 2 := by
    have h1 : 1 / Real.log r ≤ 1 := by rw [div_le_one hlog_pos]; linarith
    linarith
  have hmvt : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 2 * r →
      |b ^ k - a ^ k| ≤ (k : ℝ) * (2 * r) ^ (k - 1) * (b - a) := fun a b ha hab hb => by
    cases k with
    | zero => simp
    | succ m =>
      have hderiv : ∀ x ∈ Icc a b, HasDerivAt (fun t : ℝ => t ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * x ^ m) x :=
        fun x _ => by simpa using hasDerivAt_pow (m + 1) x
      have hbd : ∀ x ∈ Ico a b, ‖(((m + 1 : ℕ) : ℝ) * x ^ m)‖ ≤ ((m + 1 : ℕ) : ℝ) * (2 * r) ^ m := fun x hx => by
        rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (ha.trans hx.1) _))]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ha.trans hx.1) (hx.2.le.trans hb) m) (Nat.cast_nonneg _)
      have h1 := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun t : ℝ => t ^ (m + 1))
        (f' := fun x => ((m + 1 : ℕ) : ℝ) * x ^ m) (fun x hx => (hderiv x hx).hasDerivWithinAt) hbd b ⟨hab, le_rfl⟩
      simpa [Real.norm_eq_abs, Nat.succ_sub_one] using h1
  have hpow2 : (2 * r) ^ (k - 1) ≤ 2 ^ k * r ^ (k - 1) := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Nat.sub_le k 1)) (pow_nonneg hr_pos.le _)
  have hA := hmvt r (r + 1 / Real.log r) hr_pos.le (by linarith [one_div_pos.mpr hlog_pos]) (by linarith)
  have hB := hmvt (r - 1 / Real.log r) r (by linarith) (by linarith [one_div_pos.mpr hlog_pos]) (by linarith)
  rw [add_sub_cancel_left] at hA; rw [sub_sub_cancel] at hB
  have hC_step : (k : ℝ) * (2 * r) ^ (k - 1) * (1 / Real.log r) ≤ C * r ^ (k - 1) / Real.log r := by
    have h1 : (k : ℝ) * (2 * r) ^ (k - 1) ≤ C * r ^ (k - 1) := by
      calc (k : ℝ) * (2 * r) ^ (k - 1) ≤ (k : ℝ) * (2 ^ k * r ^ (k - 1)) :=
            mul_le_mul_of_nonneg_left hpow2 (Nat.cast_nonneg k)
        _ = ((k : ℝ) * 2 ^ k) * r ^ (k - 1) := by ring
        _ ≤ C * r ^ (k - 1) := mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (pow_nonneg hr_pos.le _)
    calc _ = ((k : ℝ) * (2 * r) ^ (k - 1)) / Real.log r := by ring
      _ ≤ (C * r ^ (k - 1)) / Real.log r := div_le_div_of_nonneg_right h1 hlog_pos.le
  exact ⟨hA.trans hC_step, hB.trans hC_step⟩

/-- Exact link between `mixedRemainder Ω D S c t` and `weightedRemainder Ω D S c (fun _ => 1) t`
for ANY `Realization Ω D U S`. -/
theorem mixedRemainder_eq_weightedRemainder_one (_hΩ : Domain Ω)
    (hS : Realization Ω D U S) (c : Cut) (t : ℝ) :
    ((mixedRemainder Ω D S c t : ℝ) : ℂ) = weightedRemainder Ω D S c (fun _ => 1) t := by
  have hfin : ({j : ℕ | c.test (S.μ j) (t ^ 2)} : Set ℕ).Finite := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp hS.2.2.2 (t ^ 2 + 1))
    refine (Set.finite_lt_nat N).subset fun j hj => ?_
    by_contra hlt; have := hN j (Nat.not_lt.mp hlt)
    cases c <;> simp only [Set.mem_ofPred_eq, Cut.test] at hj <;> linarith
  have hdiag_int : (∫ x, (1 : ℂ) * (diagonal S c t x : ℂ) ∂dx Ω) = ((count S.μ c 1 t : ℝ) : ℂ) := by
    have hdiag_eq : ∀ x, (1 : ℂ) * (diagonal S c t x : ℂ) =
        ∑ j ∈ hfin.toFinset, ((‖(S.φ j).f x‖ ^ 2 : ℝ) : ℂ) := fun x => by
      rw [one_mul]; unfold diagonal
      rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset), Complex.ofReal_sum]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hmem := hfin.mem_toFinset.mp hj
        cases c with
        | closed => simp only [Set.mem_ofPred_eq, Cut.test] at hmem; simp [hmem]
        | strict => simp only [Set.mem_ofPred_eq, Cut.test] at hmem; simp [hmem]
      · intro j hj; by_contra hnot
        have hnot' : ¬ c.test (S.μ j) (t ^ 2) := fun hm => hnot (hfin.mem_toFinset.mpr hm)
        cases c with
        | closed => simp only [Cut.test] at hnot'; simp [hnot'] at hj
        | strict => simp only [Cut.test] at hnot'; simp [hnot'] at hj
    simp_rw [hdiag_eq]
    have hint_sum : ∀ j ∈ hfin.toFinset, Integrable (fun x => ((‖(S.φ j).f x‖ ^ 2 : ℝ) : ℂ)) (dx Ω) :=
      fun j _ => Complex.ofRealCLM.integrable_comp (hS.1 j).1.choose.1.1.norm.integrable_sq
    have hsum_swap : ∀ (s : Finset ℕ) (f : ℕ → V d → ℂ), (∀ j ∈ s, Integrable (f j) (dx Ω)) →
        (∫ x, ∑ j ∈ s, f j x ∂dx Ω) = ∑ j ∈ s, ∫ x, f j x ∂dx Ω := fun s f hf => by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have hrew : (fun x => ∑ j ∈ insert a s, f j x) = fun x => f a x + ∑ j ∈ s, f j x := by
          ext x; exact Finset.sum_insert ha
        have hsum_int : ∀ (t : Finset ℕ), (∀ j ∈ t, Integrable (f j) (dx Ω)) →
            Integrable (fun x => ∑ j ∈ t, f j x) (dx Ω) := by
          intro t
          induction t using Finset.induction_on with
          | empty => intro _; simp
          | insert b t' hb iht =>
            intro hft
            have hrew' : (fun x => ∑ j ∈ insert b t', f j x) = fun x => f b x + ∑ j ∈ t', f j x := by
              ext x; exact Finset.sum_insert hb
            rw [hrew']
            exact (hft b (Finset.mem_insert_self b t')).add
              (iht fun j hj => hft j (Finset.mem_insert_of_mem hj))
        have his : Integrable (fun x => ∑ j ∈ s, f j x) (dx Ω) :=
          hsum_int s fun j hj => hf j (Finset.mem_insert_of_mem hj)
        rw [hrew, integral_add (hf a (Finset.mem_insert_self a s)) his,
          ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)), Finset.sum_insert ha]
    rw [hsum_swap hfin.toFinset _ hint_sum]
    have hmode1 : ∀ j : ℕ, (∫ x, ((‖(S.φ j).f x‖ ^ 2 : ℝ) : ℂ) ∂dx Ω) = 1 := fun j => by
      have h1 := hS.2.1 j j; simp only [↓reduceIte] at h1
      unfold pair at h1
      have heq : (fun x => (S.φ j).f x * conj ((S.φ j).f x)) = fun x => ((‖(S.φ j).f x‖ ^ 2 : ℝ) : ℂ) := by
        ext x; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rwa [heq] at h1
    simp_rw [hmode1, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcount_eq : count S.μ c 1 t = (hfin.toFinset.card : ℝ) := by
      unfold count
      have hset : {j : ℕ | c.test (S.μ j ^ 1) (t ^ (2 * 1))} = {j : ℕ | c.test (S.μ j) (t ^ 2)} := by
        ext j; simp
      rw [hset, Set.ncard_eq_toFinset_card _ hfin]
    rw [hcount_eq]; push_cast; rfl
  have hvol : (∫ _ : V d, (1 : ℂ) ∂dx Ω) = (vol Ω : ℂ) := by
    rw [integral_const, Complex.real_smul, mul_one]; unfold vol dx
    rw [Measure.real, Measure.real, Measure.restrict_apply_univ]
  have harea : ∀ E : Set (V d), (∫ _ in E, (1 : ℂ) ∂area Ω) = (((area Ω).real E : ℝ) : ℂ) := fun E => by
    rw [setIntegral_const, Complex.real_smul, mul_one]
  unfold weightedRemainder mixedRemainder
  rw [hdiag_int, hvol, harea (frontier Ω \ D), harea D]
  push_cast; ring

/-! ## Section 4: Nonlocal Robin Trace-Norm (`eq:nuclear`) & Weighted `Theorem C` (ZERO `TheoremA`) -/

set_option maxHeartbeats 800000 in
/-- **Main Section 13.4 Theorem (`eq:nuclear` + Full Weighted Robin `Theorem C`, ZERO `TheoremA`!)**:
For EVERY `d ≥ 2`, smooth `Domain Ω`, `Partition Ω D`, natural realization `hS`, bounded symmetric
Robin operator `U : Operator Ω`, realization `hR : Realization Ω D U R`, and `0 < β < 1/2`,
derives INTERNALLY from `BoundaryShortTimeDensityBound hS` + `ShortTimePuncturedWaveDecay` +
`AllWeightedPacketComparison` (with ZERO nonperiodicity / `TheoremA`!):
1. **Projector trace-norm difference (`eq:nuclear`, `main.tex:2218`)**:
   `‖E_1(r) - E_0(r)‖_{𝔖₁} ≤ C r^(d-1) 𝓔_β(r)` (uniform in `c : Cut`).
2. **Full Weighted `Theorem C`** for EVERY smooth complex weight `ψ : Func d` and BOTH cutoffs `c : Cut`.
3. **Full Counting `Theorem C`** (`mixedRemainder`) for BOTH cutoffs `c : Cut`. -/
theorem nonlocalRobin_traceNorm_and_weightedC (hΩ : Domain Ω) (hD : Partition Ω D)
    (hS : Realization Ω D (constantOp Ω 0) S)
    (hbnd : BoundaryShortTimeDensityBound hS)
    (hpunc : ShortTimePuncturedWaveDecay) (hpack : AllWeightedPacketComparison)
    (ht : U.IsSymmetric) (hR : Realization Ω D U R)
    {β : ℝ} (hβ : 0 < β) (hβ' : β < 1 / 2) :
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop, ∀ c : Cut,
      let K := joint hS hR c r
      let h₀ : range (lowVectors hS c r) ⊆ K := fun _ h => Submodule.subset_span (Or.inl h)
      let h₁ : range (lowVectors hR c r) ⊆ K := fun _ h => Submodule.subset_span (Or.inr h)
      traceNorm (projector (inside h₁) - projector (inside h₀)) ≤
        C * r ^ (d - 1) * dynamicInf Ω β r) ∧
    (∀ (c : Cut) (ψ : Func d), ContDiff ℝ ∞ ψ →
      InfimumBound d (fun t => ‖weightedRemainder Ω D R c ψ t‖) (dynamicCost Ω β)) ∧
    (∀ c : Cut, InfimumBound d (mixedRemainder Ω D R c) (dynamicCost Ω β)) := by
  have hd : 2 ≤ d := hΩ.1
  have hD_meas : MeasurableSet D := hD.2.1.measurableSet
  have hs : BasisFor Ω D 0 S := (constantOp_iff hD_meas 0).mp hS
  have hw : UnitWindow hS := unitWindow_of_boundaryShortTime hΩ hbnd
  -- Choose `β' ∈ (β, 1/2)` so shifted frequencies `r ± 1 / log r` pay only a constant factor!
  obtain ⟨β', hβlt, hβ'lt⟩ := exists_between hβ'
  have hβ'pos : 0 < β' := hβ.trans hβlt
  -- Natural `σ = 0` weighted `Theorem C` at `β'` (and at `β`)
  have hS_wC : ∀ (γ : ℝ), 0 < γ → γ < 1 / 2 → ∀ (c : Cut) (ψ : Func d), ContDiff ℝ ∞ ψ →
      InfimumBound d (fun t => ‖weightedRemainder Ω D S c ψ t‖) (dynamicCost Ω γ) :=
    fun γ hγ hγ' c ψ hψ => weighted_theoremC_all hΩ hD hs hψ hγ hγ' hpunc hpack c
  have hS_mC : ∀ (γ : ℝ), 0 < γ → γ < 1 / 2 → ∀ c : Cut,
      InfimumBound d (mixedRemainder Ω D S c) (dynamicCost Ω γ) := fun γ hγ hγ' c => by
    have h1 := hS_wC γ hγ hγ' c (fun _ => 1) contDiff_const
    obtain ⟨C, hC, hev⟩ := h1
    refine ⟨C, hC, ?_⟩
    filter_upwards [hev] with t ht
    unfold normalized at ht ⊢
    dsimp only at ht
    rwa [← mixedRemainder_eq_weightedRemainder_one hΩ hS c t, Complex.norm_real, Real.norm_eq_abs, abs_abs] at ht
  -- Construct constant Robin endpoints `M` (at `-(‖U‖+1)`) and `P` (at `‖U‖`)
  have : IsFiniteMeasure (area Ω) := area_finite hΩ
  obtain ⟨M, hm_b⟩ := Boundary.robin_basis hΩ hD_meas (memLp_const (-(‖U‖ + 1)))
  obtain ⟨P, hp_b⟩ := Boundary.robin_basis hΩ hD_meas (memLp_const ‖U‖)
  have hM : Realization Ω D (constantOp Ω (-(‖U‖ + 1))) M := (constantOp_iff hD_meas _).mpr hm_b
  have hP : Realization Ω D (constantOp Ω ‖U‖) P := (constantOp_iff hD_meas _).mpr hp_b
  -- 1. Heat bounds (ZERO `TheoremA`!)
  obtain ⟨A_h, B_h, hAh0, hBh0, hheat_ev⟩ := heat_bounds_of_unitWindow hΩ hD_meas hw hM hP
  -- 2. Unit-window band bound
  obtain ⟨F_w, hFw0, hband_w⟩ := hw.band
  -- 3. Count brackets for `M` and `P` against `S` at shift `u = 1 / log r`
  obtain ⟨BM, hBM0, hbrM⟩ := hw.bracket hΩ (constantOp_symm Ω (-(‖U‖ + 1))) hM
  obtain ⟨BP, hBP0, hbrP⟩ := hw.bracket hΩ (constantOp_symm Ω ‖U‖) hP
  -- 4. Shifted natural remainder bounds at `r ± 1/log r` using `dynamicInf_speed_change`
  obtain ⟨C_Scl, hCScl, hScl_ev⟩ := hS_mC β' hβ'pos hβ'lt .closed
  obtain ⟨C_Sst, hCSst, hSst_ev⟩ := hS_mC β' hβ'pos hβ'lt .strict
  let C_S : ℝ := max C_Scl C_Sst
  have hCS : 0 < C_S := lt_of_lt_of_le hCScl (le_max_left _ _)
  have hS_both : ∀ᶠ r : ℝ in atTop, ∀ c : Cut,
      |mixedRemainder Ω D S c r| ≤ C_S * r ^ (d - 1) * dynamicInf Ω β' r := by
    filter_upwards [hScl_ev, hSst_ev, eventually_gt_atTop (0 : ℝ)] with r hcl hst hrp c
    have h1 : normalized d (mixedRemainder Ω D S c) r ≤ C_S * dynamicInf Ω β' r := by
      cases c with
      | closed => exact hcl.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (dynamicInf_nonneg _ _ _))
      | strict => exact hst.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (dynamicInf_nonneg _ _ _))
    exact (div_le_iff₀ (pow_pos hrp _)).mp h1 |>.trans_eq (by ring)
  -- Polynomial shift bounds for `r^d` and `r^(d-1)`
  obtain ⟨Cp_d, hCpd0, hpd_ev⟩ := pow_shift_inv_log d
  obtain ⟨Cp_d1, hCpd10, hpd1_ev⟩ := pow_shift_inv_log (d - 1)
  -- Cleanly prove `∀ᶠ r, (Real.log r)^2 ≤ r` for `r ≥ 256`!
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
  -- Explicit constants `C₀` and `C₁` for `scalar_transfer`!
  let a₀ : ℝ := |a d * vol Ω|
  let b₀ : ℝ := |b d * ((area Ω).real (frontier Ω \ D) - (area Ω).real D)|
  let C_shift : ℝ := a₀ * Cp_d + b₀ * Cp_d1 + 4 * C_S * 2 ^ (d - 1) + 4 * C_S
  let C₀ : ℝ := 2 * C_shift + (BM + BP) + 1
  let C₁ : ℝ := C_shift + 1
  -- Apply `scalar_transfer`!
  obtain ⟨C_tr, htr_all⟩ := scalar_transfer hΩ hD_meas ht hR hS hm_b hp_b hAh0 hBh0 hFw0 C₀ C₁
  let C_tr_pos : ℝ := max C_tr 1
  have hCtr_pos : 0 < C_tr_pos := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  -- Verify all 4 hypotheses of `scalar_transfer` eventually for large `r`!
  have hplus_top : Tendsto (fun r : ℝ => r + 1 / Real.log r) atTop atTop :=
    tendsto_atTop_mono' atTop (by filter_upwards [eventually_ge_atTop (2 : ℝ)] with r hr; change r ≤ r + 1 / Real.log r; linarith [one_div_nonneg.mpr (Real.log_nonneg (by linarith : (1 : ℝ) ≤ r))]) tendsto_id
  have hminus_top : Tendsto (fun r : ℝ => r - 1 / Real.log r) atTop atTop := by
    refine tendsto_atTop_mono' atTop (f₁ := fun r => r / 2) ?_ (tendsto_id.atTop_div_const zero_lt_two)
    filter_upwards [eventually_ge_atTop (Real.exp 2)] with r hr2
    have hlog2 : 2 ≤ Real.log r := by have := Real.log_le_log (Real.exp_pos 2) hr2; rwa [Real.log_exp] at this
    have h1 : 1 / Real.log r ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have hr2' : 2 ≤ r := le_trans (by have := Real.add_one_le_exp (2 : ℝ); linarith) hr2
    linarith
  have hmain_ev : ∀ᶠ r : ℝ in atTop, ∀ c : Cut,
      let K := joint hS hR c r
      let h₀ : range (lowVectors hS c r) ⊆ K := fun _ h => Submodule.subset_span (Or.inl h)
      let h₁ : range (lowVectors hR c r) ⊆ K := fun _ h => Submodule.subset_span (Or.inr h)
      traceNorm (projector (inside h₁) - projector (inside h₀)) ≤
        C_tr_pos * r ^ (d - 1) * dynamicInf Ω β r ∧
      ∀ ψ : Func d, MemLp ψ ⊤ (dx Ω) →
        ‖(∫ y, ψ y * (diagonal R c r y : ℂ) ∂dx Ω) -
          (∫ y, ψ y * (diagonal S c r y : ℂ) ∂dx Ω)‖ ≤
          lpNorm ψ ⊤ (dx Ω) * (C_tr_pos * r ^ (d - 1) * dynamicInf Ω β r) := by
    filter_upwards [eventually_ge_atTop (Real.exp 2), hheat_ev, hbrM, hbrP,
      hS_both, hplus_top.eventually hS_both, hminus_top.eventually hS_both,
      hpd_ev, hpd1_ev, hlog2_r,
      dynamicInf_speed_change hΩ (c₁ := 1 / 2) (c₂ := 2) (by norm_num) (by norm_num) hβ hβlt]
      with r hr2 hheat hbrM_r hbrP_r hS_r hSp_r hSm_r hpd_r hpd1_r hlog2 hsp_r
    intro c
    have hr_pos : 0 < r := lt_of_lt_of_le (Real.exp_pos 2) hr2
    have hr1 : 1 ≤ r := le_trans (Real.one_le_exp (by norm_num)) hr2
    have hre1 : Real.exp 1 ≤ r := le_trans (Real.exp_le_exp.mpr (by norm_num)) hr2
    have hlog2_ge : 2 ≤ Real.log r := by
      have := Real.log_le_log (Real.exp_pos 2) hr2; rwa [Real.log_exp] at this
    have hlog_pos : 0 < Real.log r := by linarith
    have hu_pos : 0 < 1 / Real.log r := one_div_pos.mpr hlog_pos
    have hu_le1 : 1 / Real.log r ≤ 1 := by rw [div_le_one hlog_pos]; linarith
    have hE_ge : 1 / Real.log r ≤ dynamicInf Ω β r := one_div_log_le_dynamicInf Ω β hr2
    have hE_nn : 0 ≤ dynamicInf Ω β r := dynamicInf_nonneg Ω β r
    have hrp_in : r + 1 / Real.log r ∈ Icc ((1 / 2) * r) (2 * r) :=
      ⟨by linarith, by linarith [show 2 ≤ r by have := Real.add_one_le_exp (2 : ℝ); linarith]⟩
    have hrm_in : r - 1 / Real.log r ∈ Icc ((1 / 2) * r) (2 * r) :=
      ⟨by linarith [show 2 ≤ r by have := Real.add_one_le_exp (2 : ℝ); linarith], by linarith⟩
    have hr_in : r ∈ Icc ((1 / 2) * r) (2 * r) := ⟨by linarith, by linarith⟩
    have hSp_le : |mixedRemainder Ω D S .closed (r + 1 / Real.log r)| ≤
        (4 * C_S * 2 ^ (d - 1)) * r ^ (d - 1) * dynamicInf Ω β r := by
      have h1 := hSp_r .closed
      have h2 := hsp_r (r + 1 / Real.log r) hrp_in
      have h3 : (r + 1 / Real.log r) ^ (d - 1) ≤ 2 ^ (d - 1) * r ^ (d - 1) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) hrp_in.2 _
      calc _ ≤ C_S * (2 ^ (d - 1) * r ^ (d - 1)) * (4 * dynamicInf Ω β r) :=
            h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left h3 hCS.le) h2 (dynamicInf_nonneg _ _ _) (by positivity))
        _ = _ := by ring
    have hSm_le : |mixedRemainder Ω D S .closed (r - 1 / Real.log r)| ≤
        (4 * C_S * 2 ^ (d - 1)) * r ^ (d - 1) * dynamicInf Ω β r := by
      have h1 := hSm_r .closed
      have h2 := hsp_r (r - 1 / Real.log r) hrm_in
      have h3 : (r - 1 / Real.log r) ^ (d - 1) ≤ 2 ^ (d - 1) * r ^ (d - 1) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith [hrm_in.1]) hrm_in.2 _
      calc _ ≤ C_S * (2 ^ (d - 1) * r ^ (d - 1)) * (4 * dynamicInf Ω β r) :=
            h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left h3 hCS.le) h2 (dynamicInf_nonneg _ _ _) (by positivity))
        _ = _ := by ring
    have hSr_le : ∀ c' : Cut, |mixedRemainder Ω D S c' r| ≤ (4 * C_S) * r ^ (d - 1) * dynamicInf Ω β r := fun c' => by
      have h1 := hS_r c'; have h2 := hsp_r r hr_in
      calc _ ≤ C_S * r ^ (d - 1) * (4 * dynamicInf Ω β r) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ = _ := by ring
    -- Bound `count S .closed (r + 1/log r) - count S c r ≤ C_shift * r^(d-1) * E`
    have hpow_d1_le : r ^ (d - 1 - 1) ≤ r ^ (d - 1) :=
      pow_le_pow_right₀ hr1 (Nat.sub_le (d - 1) 1)
    have hshift_up : count S.μ .closed 1 (r + 1 / Real.log r) - count S.μ c 1 r ≤
        C_shift * r ^ (d - 1) * dynamicInf Ω β r := by
      have hdiff : count S.μ .closed 1 (r + 1 / Real.log r) - count S.μ c 1 r =
          (a d * vol Ω) * ((r + 1 / Real.log r) ^ d - r ^ d) +
          (b d * ((area Ω).real (frontier Ω \ D) - (area Ω).real D)) *
            ((r + 1 / Real.log r) ^ (d - 1) - r ^ (d - 1)) +
          mixedRemainder Ω D S .closed (r + 1 / Real.log r) - mixedRemainder Ω D S c r := by
        unfold mixedRemainder; ring
      rw [hdiff]
      have h1 : (a d * vol Ω) * ((r + 1 / Real.log r) ^ d - r ^ d) ≤
          (a₀ * Cp_d) * r ^ (d - 1) * dynamicInf Ω β r := by
        calc _ ≤ |(a d * vol Ω) * ((r + 1 / Real.log r) ^ d - r ^ d)| := le_abs_self _
          _ = a₀ * |(r + 1 / Real.log r) ^ d - r ^ d| := abs_mul _ _
          _ ≤ a₀ * (Cp_d * r ^ (d - 1) / Real.log r) := mul_le_mul_of_nonneg_left hpd_r.1 (abs_nonneg _)
          _ = (a₀ * Cp_d) * r ^ (d - 1) * (1 / Real.log r) := by ring
          _ ≤ (a₀ * Cp_d) * r ^ (d - 1) * dynamicInf Ω β r := mul_le_mul_of_nonneg_left hE_ge (by positivity)
      have h2 : (b d * ((area Ω).real (frontier Ω \ D) - (area Ω).real D)) *
            ((r + 1 / Real.log r) ^ (d - 1) - r ^ (d - 1)) ≤
          (b₀ * Cp_d1) * r ^ (d - 1) * dynamicInf Ω β r := by
        calc _ ≤ |(b d * ((area Ω).real (frontier Ω \ D) - (area Ω).real D)) *
              ((r + 1 / Real.log r) ^ (d - 1) - r ^ (d - 1))| := le_abs_self _
          _ = b₀ * |(r + 1 / Real.log r) ^ (d - 1) - r ^ (d - 1)| := abs_mul _ _
          _ ≤ b₀ * (Cp_d1 * r ^ (d - 1 - 1) / Real.log r) := mul_le_mul_of_nonneg_left hpd1_r.1 (abs_nonneg _)
          _ ≤ b₀ * (Cp_d1 * r ^ (d - 1) / Real.log r) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_d1_le hCpd10) hlog_pos.le) (abs_nonneg _)
          _ = (b₀ * Cp_d1) * r ^ (d - 1) * (1 / Real.log r) := by ring
          _ ≤ (b₀ * Cp_d1) * r ^ (d - 1) * dynamicInf Ω β r := mul_le_mul_of_nonneg_left hE_ge (by positivity)
      have h3 := (le_abs_self _).trans hSp_le
      have h4 := (neg_le_abs _).trans (hSr_le c)
      dsimp only [C_shift]; linarith
    have hshift_dn : count S.μ .closed 1 r - count S.μ .closed 1 (r - 1 / Real.log r) ≤
        C_shift * r ^ (d - 1) * dynamicInf Ω β r := by
      have hdiff : count S.μ .closed 1 r - count S.μ .closed 1 (r - 1 / Real.log r) =
          (a d * vol Ω) * (r ^ d - (r - 1 / Real.log r) ^ d) +
          (b d * ((area Ω).real (frontier Ω \ D) - (area Ω).real D)) *
            (r ^ (d - 1) - (r - 1 / Real.log r) ^ (d - 1)) +
          mixedRemainder Ω D S .closed r - mixedRemainder Ω D S .closed (r - 1 / Real.log r) := by
        unfold mixedRemainder; ring
      rw [hdiff]
      have h1 : (a d * vol Ω) * (r ^ d - (r - 1 / Real.log r) ^ d) ≤
          (a₀ * Cp_d) * r ^ (d - 1) * dynamicInf Ω β r := by
        calc _ ≤ |(a d * vol Ω) * (r ^ d - (r - 1 / Real.log r) ^ d)| := le_abs_self _
          _ = a₀ * |r ^ d - (r - 1 / Real.log r) ^ d| := abs_mul _ _
          _ ≤ a₀ * (Cp_d * r ^ (d - 1) / Real.log r) := mul_le_mul_of_nonneg_left hpd_r.2 (abs_nonneg _)
          _ = (a₀ * Cp_d) * r ^ (d - 1) * (1 / Real.log r) := by ring
          _ ≤ (a₀ * Cp_d) * r ^ (d - 1) * dynamicInf Ω β r := mul_le_mul_of_nonneg_left hE_ge (by positivity)
      have h2 : (b d * ((area Ω).real (frontier Ω \ D) - (area Ω).real D)) *
            (r ^ (d - 1) - (r - 1 / Real.log r) ^ (d - 1)) ≤
          (b₀ * Cp_d1) * r ^ (d - 1) * dynamicInf Ω β r := by
        calc _ ≤ |(b d * ((area Ω).real (frontier Ω \ D) - (area Ω).real D)) *
              (r ^ (d - 1) - (r - 1 / Real.log r) ^ (d - 1))| := le_abs_self _
          _ = b₀ * |r ^ (d - 1) - (r - 1 / Real.log r) ^ (d - 1)| := abs_mul _ _
          _ ≤ b₀ * (Cp_d1 * r ^ (d - 1 - 1) / Real.log r) := mul_le_mul_of_nonneg_left hpd1_r.2 (abs_nonneg _)
          _ ≤ b₀ * (Cp_d1 * r ^ (d - 1) / Real.log r) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_d1_le hCpd10) hlog_pos.le) (abs_nonneg _)
          _ = (b₀ * Cp_d1) * r ^ (d - 1) * (1 / Real.log r) := by ring
          _ ≤ (b₀ * Cp_d1) * r ^ (d - 1) * dynamicInf Ω β r := mul_le_mul_of_nonneg_left hE_ge (by positivity)
      have h3 := (le_abs_self _).trans (hSr_le .closed)
      have h4 := (neg_le_abs _).trans hSm_le
      dsimp only [C_shift]; linarith
    -- Combine brackets for `M` and `P`
    have hM_up : count M.μ c 1 r - count S.μ .closed 1 (r + 1 / Real.log r) ≤
        BM * r ^ (d - 1) * dynamicInf Ω β r := by
      have hb := (hbrM_r (1 / Real.log r) hu_pos hu_le1 c).1
      have hdiv : count M.μ c 1 r - count S.μ .closed 1 (r + 1 / Real.log r) ≤
          BM * r ^ (d - 1) / (r * (1 / Real.log r)) :=
        (le_div_iff₀' (mul_pos hr_pos hu_pos)).mpr hb
      have hlog_bd : BM * r ^ (d - 1) / (r * (1 / Real.log r)) ≤ BM * r ^ (d - 1) * (1 / Real.log r) := by
        have hrew : BM * r ^ (d - 1) / (r * (1 / Real.log r)) = BM * r ^ (d - 1) * (Real.log r / r) := by
          field_simp [hr_pos.ne', hlog_pos.ne']
        rw [hrew]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_div_iff₀ hr_pos hlog_pos, one_mul, ← sq]; exact hlog2
      exact hdiv.trans (hlog_bd.trans (mul_le_mul_of_nonneg_left hE_ge (by positivity)))
    have hP_dn : count S.μ .closed 1 (r - 1 / Real.log r) - count P.μ c 1 r ≤
        BP * r ^ (d - 1) * dynamicInf Ω β r := by
      have hb := (hbrP_r (1 / Real.log r) hu_pos hu_le1 c).2
      have hdiv : count S.μ .closed 1 (r - 1 / Real.log r) - count P.μ c 1 r ≤
          BP * r ^ (d - 1) / (r * (1 / Real.log r)) :=
        (le_div_iff₀' (mul_pos hr_pos hu_pos)).mpr hb
      have hlog_bd : BP * r ^ (d - 1) / (r * (1 / Real.log r)) ≤ BP * r ^ (d - 1) * (1 / Real.log r) := by
        have hrew : BP * r ^ (d - 1) / (r * (1 / Real.log r)) = BP * r ^ (d - 1) * (Real.log r / r) := by
          field_simp [hr_pos.ne', hlog_pos.ne']
        rw [hrew]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_div_iff₀ hr_pos hlog_pos, one_mul, ← sq]; exact hlog2
      exact hdiv.trans (hlog_bd.trans (mul_le_mul_of_nonneg_left hE_ge (by positivity)))
    have hMP_gap : count M.μ c 1 r - count P.μ c 1 r ≤ C₀ * r ^ (d - 1) * dynamicInf Ω β r := by
      have hshift_cl : count S.μ .closed 1 (r + 1 / Real.log r) - count S.μ .closed 1 r ≤
          C_shift * r ^ (d - 1) * dynamicInf Ω β r := by
        -- Same as `hshift_up` with `c = .closed`
        have hdiff : count S.μ .closed 1 (r + 1 / Real.log r) - count S.μ .closed 1 r =
            (a d * vol Ω) * ((r + 1 / Real.log r) ^ d - r ^ d) +
            (b d * ((area Ω).real (frontier Ω \ D) - (area Ω).real D)) *
              ((r + 1 / Real.log r) ^ (d - 1) - r ^ (d - 1)) +
            mixedRemainder Ω D S .closed (r + 1 / Real.log r) - mixedRemainder Ω D S .closed r := by
          unfold mixedRemainder; ring
        rw [hdiff]
        have h1 : (a d * vol Ω) * ((r + 1 / Real.log r) ^ d - r ^ d) ≤ (a₀ * Cp_d) * r ^ (d - 1) * dynamicInf Ω β r := by
          calc _ ≤ a₀ * |(r + 1 / Real.log r) ^ d - r ^ d| := by rw [← abs_mul]; exact le_abs_self _
            _ ≤ a₀ * (Cp_d * r ^ (d - 1) / Real.log r) := mul_le_mul_of_nonneg_left hpd_r.1 (abs_nonneg _)
            _ = (a₀ * Cp_d) * r ^ (d - 1) * (1 / Real.log r) := by ring
            _ ≤ (a₀ * Cp_d) * r ^ (d - 1) * dynamicInf Ω β r := mul_le_mul_of_nonneg_left hE_ge (by positivity)
        have h2 : (b d * ((area Ω).real (frontier Ω \ D) - (area Ω).real D)) *
              ((r + 1 / Real.log r) ^ (d - 1) - r ^ (d - 1)) ≤ (b₀ * Cp_d1) * r ^ (d - 1) * dynamicInf Ω β r := by
          calc _ ≤ b₀ * |(r + 1 / Real.log r) ^ (d - 1) - r ^ (d - 1)| := by rw [← abs_mul]; exact le_abs_self _
            _ ≤ b₀ * (Cp_d1 * r ^ (d - 1 - 1) / Real.log r) := mul_le_mul_of_nonneg_left hpd1_r.1 (abs_nonneg _)
            _ ≤ b₀ * (Cp_d1 * r ^ (d - 1) / Real.log r) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_d1_le hCpd10) hlog_pos.le) (abs_nonneg _)
            _ = (b₀ * Cp_d1) * r ^ (d - 1) * (1 / Real.log r) := by ring
            _ ≤ (b₀ * Cp_d1) * r ^ (d - 1) * dynamicInf Ω β r := mul_le_mul_of_nonneg_left hE_ge (by positivity)
        have h3 := (le_abs_self _).trans hSp_le
        have h4 := (neg_le_abs _).trans (hSr_le .closed)
        dsimp only [C_shift]; linarith
      have h0nn : 0 ≤ r ^ (d - 1) * dynamicInf Ω β r := mul_nonneg (pow_nonneg hr_pos.le _) hE_nn
      dsimp only [C₀]; linarith
    have hS_inc : count S.μ .closed 1 (r + 1 / Real.log r) - count S.μ c 1 r ≤
        C₁ * r ^ (d - 1) * dynamicInf Ω β r := by
      have h0nn : 0 ≤ r ^ (d - 1) * dynamicInf Ω β r := mul_nonneg (pow_nonneg hr_pos.le _) hE_nn
      dsimp only [C₁]; linarith
    have hband_r : ∀ v : ℝ, 0 < v → v ≤ r → ∀ I : Finset ℕ,
        (∀ i ∈ I, r + v ≤ Real.sqrt (S.μ i) ∧ Real.sqrt (S.μ i) ≤ r + 2 * v) →
        bandMass hS I ≤ F_w * (1 + v) * r ^ (d - 1) := fun v hv hv_le I hI =>
      hband_w r hr1 (r + v) v (by linarith) hv.le (by linarith) I
        (fun i hi => ⟨(hI i hi).1, by linarith [(hI i hi).2]⟩)
    obtain ⟨htrn, hdiag_diff⟩ := htr_all c hre1 hE_ge hheat hMP_gap hS_inc hband_r
    have hCtr_le : C_tr ≤ C_tr_pos := le_max_left _ _
    have h0nn : 0 ≤ r ^ (d - 1) * dynamicInf Ω β r := mul_nonneg (pow_nonneg hr_pos.le _) hE_nn
    refine ⟨htrn.trans (by nlinarith), fun ψ hψ_lp => (hdiag_diff ψ hψ_lp).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (by nlinarith) ENNReal.toReal_nonneg
  -- Extract all 3 conclusions!
  refine ⟨⟨C_tr_pos, hCtr_pos, hmain_ev.mono fun r hr c => (hr c).1⟩, ?_, ?_⟩
  · -- (2) Full Weighted `Theorem C` for ALL smooth complex `ψ` and BOTH cutoffs `c : Cut`
    intro c ψ hψ
    have hS_c := hS_wC β hβ hβ' c ψ hψ
    have hψ_lp : MemLp ψ ⊤ (dx Ω) := by
      obtain ⟨Mψ, hMψ⟩ := hΩ.2.2.2.1.isCompact_closure.exists_bound_of_continuousOn hψ.continuous.continuousOn
      refine memLp_top_of_bound hψ.continuous.aestronglyMeasurable (max Mψ 0) ?_
      filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with y hy
      exact (hMψ y (subset_closure hy)).trans (le_max_left Mψ 0)
    have hdiff_IB : InfimumBound d (fun r =>
        ‖(∫ y, ψ y * (diagonal R c r y : ℂ) ∂dx Ω) - (∫ y, ψ y * (diagonal S c r y : ℂ) ∂dx Ω)‖)
        (dynamicCost Ω β) := by
      let K_ψ : ℝ := lpNorm ψ ⊤ (dx Ω) * C_tr_pos + 1
      have hK_ψ : 0 < K_ψ := by
        have hlp_nn : 0 ≤ lpNorm ψ ⊤ (dx Ω) := ENNReal.toReal_nonneg
        dsimp only [K_ψ]; positivity
      refine ⟨K_ψ, hK_ψ, ?_⟩
      filter_upwards [hmain_ev, eventually_gt_atTop (0 : ℝ)] with r hr hrp
      have h1 := (hr c).2 ψ hψ_lp
      unfold normalized
      rw [abs_of_nonneg (norm_nonneg _), div_le_iff₀ (pow_pos hrp _)]
      change _ ≤ K_ψ * dynamicInf Ω β r * r ^ (d - 1)
      have h0nn : 0 ≤ r ^ (d - 1) * dynamicInf Ω β r := mul_nonneg (pow_nonneg hrp.le _) (dynamicInf_nonneg _ _ _)
      refine h1.trans ?_
      dsimp only [K_ψ]; nlinarith
    refine infimumBound_of_le_sum hS_c hdiff_IB (Eventually.of_forall fun t => ?_)
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
    have hsplit : weightedRemainder Ω D R c ψ t =
        weightedRemainder Ω D S c ψ t +
        ((∫ y, ψ y * (diagonal R c t y : ℂ) ∂dx Ω) - (∫ y, ψ y * (diagonal S c t y : ℂ) ∂dx Ω)) := by
      unfold weightedRemainder; ring
    rw [hsplit]; exact norm_add_le _ _
  · -- (3) Counting `Theorem C` (`mixedRemainder`) via `ψ = 1`
    intro c
    have h1 : InfimumBound d (fun t => ‖weightedRemainder Ω D R c (fun _ => 1) t‖) (dynamicCost Ω β) := by
      have hS_c := hS_wC β hβ hβ' c (fun _ => 1) contDiff_const
      have : IsFiniteMeasure (dx Ω) := finite_dx hΩ.2.2.2.1
      have h1_lp : MemLp (fun _ : V d => (1 : ℂ)) ⊤ (dx Ω) := memLp_const (1 : ℂ)
      have hdiff_IB : InfimumBound d (fun r =>
          ‖(∫ y, (1 : ℂ) * (diagonal R c r y : ℂ) ∂dx Ω) - (∫ y, (1 : ℂ) * (diagonal S c r y : ℂ) ∂dx Ω)‖)
          (dynamicCost Ω β) := by
        let K₁ : ℝ := lpNorm (fun _ : V d => (1 : ℂ)) ⊤ (dx Ω) * C_tr_pos + 1
        have hK₁ : 0 < K₁ := by
          have hlp_nn : 0 ≤ lpNorm (fun _ : V d => (1 : ℂ)) ⊤ (dx Ω) := ENNReal.toReal_nonneg
          dsimp only [K₁]; positivity
        refine ⟨K₁, hK₁, ?_⟩
        filter_upwards [hmain_ev, eventually_gt_atTop (0 : ℝ)] with r hr hrp
        have hd1 := (hr c).2 (fun _ => 1) h1_lp
        unfold normalized; rw [abs_of_nonneg (norm_nonneg _), div_le_iff₀ (pow_pos hrp _)]
        change _ ≤ K₁ * dynamicInf Ω β r * r ^ (d - 1)
        have h0nn : 0 ≤ r ^ (d - 1) * dynamicInf Ω β r := mul_nonneg (pow_nonneg hrp.le _) (dynamicInf_nonneg _ _ _)
        refine hd1.trans ?_; dsimp only [K₁]; nlinarith
      refine infimumBound_of_le_sum hS_c hdiff_IB (Eventually.of_forall fun t => ?_)
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
      have hsplit : weightedRemainder Ω D R c (fun _ => 1) t =
          weightedRemainder Ω D S c (fun _ => 1) t +
          ((∫ y, (1 : ℂ) * (diagonal R c t y : ℂ) ∂dx Ω) - (∫ y, (1 : ℂ) * (diagonal S c t y : ℂ) ∂dx Ω)) := by
        unfold weightedRemainder; ring
      rw [hsplit]; exact norm_add_le _ _
    obtain ⟨C, hC, hev⟩ := h1
    refine ⟨C, hC, ?_⟩
    filter_upwards [hev] with t ht
    unfold normalized at ht ⊢
    dsimp only at ht
    rwa [← mixedRemainder_eq_weightedRemainder_one hΩ hR c t, Complex.norm_real, Real.norm_eq_abs, abs_abs] at ht

/-! ## Section 5: Internal Derivation of `WeightedLaw` & `ScalarB` via `TheoremA` (P0-1 Weighted/Scalar Half!) -/

/-- **Internal Derivation of `WeightedLaw` (`main.tex:2319–2328`)**:
Derives `WeightedLaw Ω D R c ψ` for EVERY `Partition Ω D`, EVERY bounded symmetric Robin
operator `U`, EVERY `Realization Ω D U R`, EVERY smooth complex weight `ψ`, and BOTH cutoffs
`c : Cut`, directly from `TheoremA` + `nonlocalRobin_traceNorm_and_weightedC` +
`Qualitative.dynamic_to_littleO` (NO `Fringe.TraceTests`!). -/
theorem weightedLaw_of_A_and_short_packets
    (hA : TheoremA) (hpunc : ShortTimePuncturedWaveDecay)
    (hpack : AllWeightedPacketComparison) (hbnd : AllBoundaryShortTimeDensityBound)
    {d : ℕ} {Ω D : Set (V d)} (hΩ : Domain Ω) (hD : Partition Ω D)
    {U : Operator Ω} (ht : U.IsSymmetric) {R : Spectrum d} (hR : Realization Ω D U R)
    (c : Cut) {ψ : Func d} (hψ : ContDiff ℝ ∞ ψ) :
    WeightedLaw Ω D R c ψ := by
  obtain ⟨S, hS⟩ := realization hΩ D (constantOp_symm Ω 0)
  have hIB := (nonlocalRobin_traceNorm_and_weightedC hΩ hD hS
    (hbnd d Ω hΩ D hD S hS) hpunc hpack ht hR (β := 1 / 4) (by norm_num) (by norm_num)).2.1 c ψ hψ
  have hlo := dynamic_to_littleO hΩ ((theoremA_iff.mp hA d Ω hΩ).2)
    (fun L ε _ => measurable_W hΩ.2.2.1 L ε) (by norm_num : (0 : ℝ) < 1 / 4) hIB
  unfold WeightedLaw
  refine isLittleO_iff.mpr fun ε hε => ?_
  filter_upwards [isLittleO_iff.mp hlo hε] with t ht'
  simpa [weightedRemainder, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using ht'

/-- **Internal Derivation of `ScalarB Ω` (ALL walls, ALL rough `MemLp σ ⊤`, ALL powers `m ≥ 1`,
BOTH cutoffs)** directly from `TheoremA` + `ShortTimePuncturedWaveDecay` +
`AllWeightedPacketComparison` + `AllBoundaryShortTimeDensityBound` (NO `Fringe.TraceTests`!). -/
theorem scalarB_of_A_and_short_packets
    (hA : TheoremA) (hpunc : ShortTimePuncturedWaveDecay)
    (hpack : AllWeightedPacketComparison) (hbnd : AllBoundaryShortTimeDensityBound)
    {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω) :
    ScalarB Ω := by
  have hret := (theoremA_iff.mp hA d Ω hΩ).2
  have hmW : ∀ L : ℕ, ∀ ε : ℝ, 0 < ε → Measurable (W Ω L ε) := fun L ε _ => measurable_W hΩ.2.2.1 L ε
  constructor
  · intro w
    apply all_powers
    have hD : Partition Ω (w.D Ω) := by cases w <;> simp [Wall.D, Partition, isClosed_frontier]
    refine ⟨Boundary.wall_basis hΩ w, fun S hS c => ?_⟩
    have hR : Realization Ω (w.D Ω) (constantOp Ω 0) S := (constantOp_iff hD.2.1.measurableSet 0).mpr hS
    have hIB := (nonlocalRobin_traceNorm_and_weightedC hΩ hD hR
      (hbnd d Ω hΩ (w.D Ω) hD S hR) hpunc hpack (constantOp_symm Ω 0) hR
      (β := 1 / 4) (by norm_num) (by norm_num)).2.2 c
    have hlo := dynamic_to_littleO hΩ hret hmW (by norm_num : (0 : ℝ) < 1 / 4) hIB
    have heq : mixedRemainder Ω (w.D Ω) S c = remainder Ω (count S.μ c 1) (a d) (w.sign * b d) := by
      cases w with
      | dirichlet =>
        have hfr : (area Ω).real (frontier Ω) = surf Ω := by
          have he : (area Ω).restrict (frontier Ω) = area Ω := by
            rw [area, Measure.restrict_smul, Measure.restrict_restrict_of_subset Subset.rfl]
          rw [surf, measureReal_def, measureReal_def]
          conv_rhs => rw [← he, Measure.restrict_apply_univ]
        funext r; simp only [mixedRemainder, remainder, Wall.D, Wall.sign, sdiff_self,
          measureReal_empty, zero_sub, hfr]; ring
      | neumann =>
        simpa only [Wall.D, Wall.sign, one_mul] using neumann_remainder Ω S c
    rwa [heq] at hlo
  · intro σ hσ
    apply all_powers
    have hD : Partition Ω (∅ : Set (V d)) := by simp [Partition, isClosed_frontier]
    obtain ⟨U, htU, _, hmU⟩ := multiplier hσ
    obtain ⟨S₀, hS₀⟩ := realization hΩ ∅ (constantOp_symm Ω 0)
    refine ⟨Boundary.robin_basis hΩ MeasurableSet.empty hσ, fun R hR c => ?_⟩
    have hR' : Realization Ω ∅ U R := (multiplier_iff MeasurableSet.empty hmU).mpr hR
    have hIB := (nonlocalRobin_traceNorm_and_weightedC hΩ hD hS₀
      (hbnd d Ω hΩ ∅ hD S₀ hS₀) hpunc hpack htU hR'
      (β := 1 / 4) (by norm_num) (by norm_num)).2.2 c
    have hlo := dynamic_to_littleO hΩ hret hmW (by norm_num : (0 : ℝ) < 1 / 4) hIB
    rwa [neumann_remainder Ω R c] at hlo

end Weyl.ShortTime
