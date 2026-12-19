module

public import TwoTermWeylLawLean.FullGateCDE.FlatAnalyticRate
public import TwoTermWeylLawLean.GateReduction
public import TwoTermWeylLawLean.Upgrade58.AlgebraicWalls
public import TwoTermWeylLawLean.Upgrade58.WeakCover
public import TwoTermWeylLawLean.ShortTimeWiring.DyadicWindows

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Real
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl

/-!
# Polynomial-Wall `1 / log log t` Rates (Convex & Nonconvex/Singular) and Compact-Interior `MaximalL2`

Conditional transfers (`main.tex:371-379, 456-466, 3248-3535, 3740-3920`):
1. **Convex real-analytic algebraic wall (`main.tex:371-375`, without `[PW]`)**:
   Uses our internally proved `Analytic.iterate_complex_extension_linear` + additive spanning-tree
   propagation (`Analytic.convex_algebraic_tubes_of_linear_ext`) from the pure complex-algebraic
   Bézout valency interface `Analytic.ConvexAlgebraicAdditiveValency Ω` to prove
   `|R t| ≤ C * t ^ (d - 1) / Upgrade58.doubleLog t` for EVERY remainder `R` satisfying
   `InfimumBound d R (dynamicCost Ω (1 / 4))` (all `Theorem C` remainders), with ZERO `[PW]`.
2. **General nonconvex / singular algebraic wall (`main.tex:376-379`, using `[PW]`)**:
   Combines `Jet.Terminates d` (discharged internally from `BilliardPeriodObstruction` / `[PW]`)
   with the pure semialgebraic geometry interfaces `BasuWongkewPathVolume` (explicitly gated on
   `Jet.Terminates d`) and `SingularWallCover` via `Upgrade58.estimates_of_volume`,
   `Upgrade58.tubes_of_paths`, and `Upgrade58.algebraic_rate` to prove
   `|R t| ≤ C * t ^ (d - 1) / Upgrade58.doubleLog t` for EVERY remainder `R` satisfying
   `InfimumBound d R (dynamicCost Ω (1 / 4))`.
3. **Algebraic-wall compact-interior `MaximalL2` + a.e. `1 / log log t` saving (`main.tex:456-466`, P1-3)**:
   Discharges `Upgrade58.IntegerBoxes`, `Upgrade58.WeakLoss`, and `Upgrade58.RationalRows`
   into `Upgrade58.maximal_of_countable` from `BasuWongkewPathVolume`, `SingularWallCover`,
   `Jet.Terminates d`, and `DyadicWaveParametrix`.
-/

/-! ## Pure real-algebraic & local dyadic propagation interfaces -/

/-- Pure complex-algebraic local additive Cartan–Jensen valency interface for convex
real-analytic domains with a polynomial wall (`main.tex §§15.5–15.6`, eq. `eq:additive`).
Independent of `[PW]`; contains ZERO spectral content. -/
structure ConvexAlgebraicValencyInterface : Prop where
  additiveValency : ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω → Convex ℝ Ω →
    (∀ y ∈ frontier Ω, AnalyticAt ℝ (sd Ω) y) → Upgrade58.AlgebraicWall Ω →
    Analytic.ConvexAlgebraicAdditiveValency Ω

/-- Quantitative real quantifier elimination (`[Basu, Thm 2.27]`) + Wongkew's semialgebraic
tube volume bound (`[Wong, Main Thm]`, `main.tex §15.7`, lines 3409–3495), EXPLICITLY GATED
on `Jet.Terminates d` (discharged internally from `BilliardPeriodObstruction` / `[PW]`,
which excludes open transverse reflection identity branches via `Upgrade58.positive_action`
and `Jet.branchTrial_feasible`). Pure semialgebraic geometry interface: ZERO spectral content. -/
structure BasuWongkewPathVolume : Prop where
  pathVolume : ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
    Jet.Terminates d →
    ∀ G : MvPolynomial (Fin d) ℝ, G ≠ 0 →
      (∀ y ∈ frontier Ω, Upgrade58.wallValue G y = 0) →
      Upgrade58.PathVolume Ω G false

def RegularWallEquation {dim : ℕ} (domain : Set (V dim)) : Prop :=
  ∃ equation : MvPolynomial (Fin dim) ℝ, equation ≠ 0 ∧
    (∀ point ∈ frontier domain, Upgrade58.wallValue equation point = 0) ∧
    ∀ point ∈ frontier domain, gradient (Upgrade58.wallValue equation) point ≠ 0

structure SingularWallCover : Prop where
  cover : ∀ (dim : ℕ) (domain : Set (V dim)), Domain domain → Upgrade58.AlgebraicWall domain →
    ¬ RegularWallEquation domain →
    ∃ (equation : MvPolynomial (Fin dim) ℝ) (power : ℕ) (bound : ℝ), equation ≠ 0 ∧
      (∀ point ∈ frontier domain, Upgrade58.wallValue equation point = 0) ∧ 0 ≤ bound ∧
      ∀ᶠ length : ℕ in atTop, ∃ centers : Finset (V dim),
        (centers.card : ℝ) ≤ bound * ((length : ℝ) ^ 2) ^ (dim - 2) ∧
        ∀ point ∈ frontier domain,
          ‖gradient (Upgrade58.wallValue equation) point‖ ≤ ((length : ℝ) ^ power)⁻¹ →
          ∃ center ∈ centers, dist point center ≤ 1 / ((length : ℝ) ^ 2)

theorem SingularWallCover.weakLoss {dim : ℕ} {domain : Set (V dim)} (covers : SingularWallCover)
    (valid : Domain domain) (wall : Upgrade58.AlgebraicWall domain) :
    ∃ equation : MvPolynomial (Fin dim) ℝ, equation ≠ 0 ∧
      (∀ point ∈ frontier domain, Upgrade58.wallValue equation point = 0) ∧
      Upgrade58.WeakLoss domain equation := by
  by_cases regular : RegularWallEquation domain
  · obtain ⟨equation, nonzero, vanishes, smooth⟩ := regular
    exact ⟨equation, nonzero, vanishes, Upgrade58.regular_weakLoss valid smooth⟩
  obtain ⟨equation, power, bound, nonzero, vanishes, positive, data⟩ :=
    covers.cover dim domain valid wall regular
  exact ⟨equation, nonzero, vanishes, Upgrade58.weakLoss_of_cover valid (k := power) positive data⟩

/-! ## 1. Convex real-analytic algebraic wall `1 / doubleLog t` (ZERO `[PW]`!) -/

/-- Optimal time choice `L = ⌊c * doubleLog t⌋₊` for single-exponential convex algebraic tubes
(`main.tex:3385-3388`). -/
theorem convexAlgebraic_time {C : ℝ} (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in atTop, ∃ L ∈ admissibleTimes t,
      c * Upgrade58.doubleLog t ≤ 2 * (L : ℝ) ∧
      (L : ℝ) ^ 2 * Real.exp (C * (L : ℝ)) ≤ Real.log t := by
  let c : ℝ := (C + 3)⁻¹
  have hc : 0 < c := by dsimp only [c]; positivity
  have hc_le1 : c ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hCc : (C + 2) * c ≤ 1 := by
    dsimp only [c]; rw [← div_eq_mul_inv]; exact div_le_one_of_le₀ (by linarith) (by linarith)
  have htend : Tendsto (fun t => c * Upgrade58.doubleLog t) atTop atTop :=
    Tendsto.const_mul_atTop hc Upgrade58.doubleLog_tendsto
  refine ⟨c, hc, ?_⟩
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_gt_atTop 0),
    Upgrade58.doubleLog_tendsto.eventually (eventually_gt_atTop 0),
    htend.eventually (eventually_ge_atTop 2)] with t hlog hdl hr
  let L : ℕ := ⌊c * Upgrade58.doubleLog t⌋₊
  have hL2 : 2 ≤ L := Nat.le_floor (by exact_mod_cast hr)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hfloor : (L : ℝ) ≤ c * Upgrade58.doubleLog t := Nat.floor_le (by positivity)
  have hlt : c * Upgrade58.doubleLog t < (L : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨L, ⟨hL2, ?_⟩, ?_, ?_⟩
  · calc (L : ℝ) ≤ c * Upgrade58.doubleLog t := hfloor
      _ ≤ 1 * Upgrade58.doubleLog t := mul_le_mul_of_nonneg_right hc_le1 hdl.le
      _ = Upgrade58.doubleLog t := one_mul _
      _ ≤ Real.log t := Real.log_le_self hlog.le
  · have hL2r : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL2
    linarith
  · rw [← Real.log_le_log_iff (by positivity) hlog,
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
    have hlogL : Real.log (L : ℝ) ≤ (L : ℝ) := Real.log_le_self hL_pos.le
    change 2 * Real.log (L : ℝ) + C * (L : ℝ) ≤ Upgrade58.doubleLog t
    calc 2 * Real.log (L : ℝ) + C * (L : ℝ)
        ≤ 2 * (L : ℝ) + C * (L : ℝ) := by linarith
      _ = (C + 2) * (L : ℝ) := by ring
      _ ≤ (C + 2) * (c * Upgrade58.doubleLog t) := mul_le_mul_of_nonneg_left hfloor (by linarith)
      _ = ((C + 2) * c) * Upgrade58.doubleLog t := by ring
      _ ≤ 1 * Upgrade58.doubleLog t := mul_le_mul_of_nonneg_right hCc hdl.le
      _ = Upgrade58.doubleLog t := one_mul _

/-- Convex real-analytic algebraic wall `1 / doubleLog t` rate (`main.tex:371-375`) for EVERY
remainder `R : ℝ → ℝ` satisfying `InfimumBound d R (dynamicCost Ω (1 / 4))` — COMPLETELY
INDEPENDENT OF `[PW]`! -/
theorem convexAlgebraicRate_of_infimumBound {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    (hconv : Convex ℝ Ω) (hana : ∀ y ∈ frontier Ω, AnalyticAt ℝ (sd Ω) y)
    (hval : Analytic.ConvexAlgebraicAdditiveValency Ω)
    {R : ℝ → ℝ} (hr : InfimumBound d R (dynamicCost Ω (1 / 4))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop,
      |R t| ≤ C * t ^ (d - 1) / Upgrade58.doubleLog t := by
  have htubes : Analytic.ConvexAlgebraicTubes Ω :=
    Analytic.convex_algebraic_tubes_of_linear_ext hΩ hconv hana
      (fun cd {K₀} hK₀ => Analytic.iterate_complex_extension_linear hΩ hconv hana cd hK₀) hval
  obtain ⟨C, hC, hg⟩ := htubes
  obtain ⟨K, hK, hh⟩ := dynamic_each hr
  let B : ℝ := (1 + K) * (1 + C)
  have hB : 0 < B := by dsimp only [B]; positivity
  obtain ⟨c, hc, htime⟩ := convexAlgebraic_time hB
  refine ⟨4 * B / c, by positivity, ?_⟩
  filter_upwards [hg, hh, htime, eventually_gt_atTop 0,
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop 0),
    Upgrade58.doubleLog_tendsto.eventually (eventually_gt_atTop 0)] with t hT hR hL ht hlog hdl
  obtain ⟨L, had, hsize, he⟩ := hL
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by have := had.1; omega)
  have hsum := (hT L had).integral hΩ
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hsum
  have hb1 : K * (1 + C) ≤ B := by dsimp only [B]; nlinarith
  have hb2 : K * C ≤ B := by dsimp only [B]; nlinarith
  have hb3 : C ≤ B := by dsimp only [B]; nlinarith
  have hnorm : normalized d R t ≤ B / (L : ℝ) + B * (L : ℝ) * Real.exp (B * (L : ℝ)) / Real.log t := by
    apply (hR L had).trans
    unfold dynamicCost
    apply (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsum) hK.le).trans
    calc K * (1 / (L : ℝ) + (C / (L : ℝ) + (L : ℝ) * (C * Real.exp (C * (L : ℝ)) / Real.log t)))
        = K * (1 + C) / (L : ℝ) + (K * C) * (L : ℝ) * Real.exp (C * (L : ℝ)) / Real.log t := by ring
      _ ≤ B / (L : ℝ) + B * (L : ℝ) * Real.exp (B * (L : ℝ)) / Real.log t := by gcongr
  have hterm2 : B * (L : ℝ) * Real.exp (B * (L : ℝ)) / Real.log t ≤ B / (L : ℝ) := by
    rw [div_le_div_iff₀ hlog hL_pos]
    convert mul_le_mul_of_nonneg_left he hB.le using 1
    ring
  have hnorm2 : normalized d R t ≤ 2 * B / (L : ℝ) := by
    have h2L : B / (L : ℝ) + B / (L : ℝ) = 2 * B / (L : ℝ) := by ring
    linarith only [hnorm, hterm2, h2L]
  have hL_inv : 2 * B / (L : ℝ) ≤ (4 * B / c) / Upgrade58.doubleLog t := by
    rw [div_le_div_iff₀ hL_pos hdl]
    calc 2 * B * Upgrade58.doubleLog t = (2 * B / c) * (c * Upgrade58.doubleLog t) := by
          field_simp [hc.ne']
      _ ≤ (2 * B / c) * (2 * (L : ℝ)) := mul_le_mul_of_nonneg_left hsize (by positivity)
      _ = 4 * B / c * (L : ℝ) := by ring
  rw [mul_div_right_comm]
  apply (div_le_iff₀ (pow_pos ht (d - 1))).mp
  exact hnorm2.trans hL_inv

/-! ## 2. General nonconvex / singular algebraic wall `1 / doubleLog t` (using `[PW]`) -/

/-- Discharges `Upgrade58.AlgebraicTubes Ω (1 / 4)` for ANY smooth domain with an algebraic wall
(neither convexity nor nonvanishing gradient needed!) from `Jet.Terminates d` (from `[PW]`),
`BasuWongkewPathVolume`, and `SingularWallCover`. -/
theorem algebraicTubes_of_wall {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    (halg : Upgrade58.AlgebraicWall Ω) (hj : Jet.Terminates d)
    (hBW : BasuWongkewPathVolume) (hSF : SingularWallCover) :
    Upgrade58.AlgebraicTubes Ω (1 / 4) := by
  obtain ⟨G_sf, hG_ne, hG_wall, hweak⟩ := hSF.weakLoss hΩ halg
  have hvol_false : Upgrade58.PathVolume Ω G_sf false := hBW.pathVolume d Ω hΩ hj G_sf hG_ne hG_wall
  have hvol_true : Upgrade58.PathVolume Ω G_sf true := hvol_false.oriented hΩ
  obtain ⟨k, W, hW, hwk⟩ := hweak
  have hest : Upgrade58.PathEstimates Ω G_sf (1 / 4) :=
    Upgrade58.estimates_of_volume hΩ hG_wall (by norm_num) hvol_true hW hwk
  exact Upgrade58.tubes_of_paths hΩ hG_wall hest

/-- General nonconvex / singular algebraic wall `1 / doubleLog t` rate (`main.tex:376-379`)
for EVERY remainder `R : ℝ → ℝ` satisfying `InfimumBound d R (dynamicCost Ω (1 / 4))`! -/
theorem generalAlgebraicRate_of_infimumBound {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    (halg : Upgrade58.AlgebraicWall Ω) (hj : Jet.Terminates d)
    (hBW : BasuWongkewPathVolume) (hSF : SingularWallCover)
    {R : ℝ → ℝ} (hr : InfimumBound d R (dynamicCost Ω (1 / 4))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop,
      |R t| ≤ C * t ^ (d - 1) / Upgrade58.doubleLog t :=
  Upgrade58.algebraic_rate hΩ (by norm_num) (algebraicTubes_of_wall hΩ halg hj hBW hSF) hr

/-! ## 3. Algebraic-wall compact-interior `MaximalL2` & a.e. `1 / doubleLog t` saving (`P1-3`) -/

/-- Explicit a.e. double-logarithmic pointwise saving from `maximal S c x ≠ ⊤`. -/
theorem ae_doubleLog_saving_of_maximal_finite {d : ℕ} {Ω : Set (V d)} {S : Spectrum d} {c : Cut}
    (h : ∀ᵐ x ∂dx Ω, Upgrade58.maximal S c x ≠ ⊤) :
    ∀ᵐ x ∂dx Ω, ∃ C : ℝ, 0 < C ∧ ∀ t ≥ Real.exp (Real.exp 1),
      |diagonal S c t x - a d * t ^ d| ≤ C * t ^ (d - 1) / Upgrade58.doubleLog t := by
  filter_upwards [h] with x hx
  refine ⟨(Upgrade58.maximal S c x).toReal + 1, by positivity, fun t ht => ?_⟩
  have h1 := Upgrade58.maximal_controls hx ht
  have ht_pos : 0 < t := (Real.exp_pos _).trans_le ht
  have hlog_gt1 : 1 < Real.log t :=
    (Real.one_lt_exp_iff.mpr one_pos).trans_le ((Real.le_log_iff_exp_le ht_pos).mpr ht)
  have hdl_pos : 0 < Upgrade58.doubleLog t := Real.log_pos hlog_gt1
  have hle : Upgrade58.doubleLog t / t ^ (d - 1) * |diagonal S c t x - a d * t ^ d| ≤
      (Upgrade58.maximal S c x).toReal + 1 := h1.trans (by linarith)
  rw [div_mul_eq_mul_div] at hle
  have hmul := (div_le_iff₀ (pow_pos ht_pos (d - 1))).mp hle
  rw [le_div_iff₀ hdl_pos]
  linarith only [hmul]

/-- Discharges `Upgrade58.IntegerBoxes`, `Upgrade58.WeakLoss`, and `Upgrade58.RationalRows`
into `Upgrade58.maximal_of_countable`, proving the full algebraic-wall compact-interior
`MaximalL2` estimate (`eq:rms`, `main.tex:456-466`) and resulting a.e. `1 / doubleLog t`
saving for every smooth mixed scalar problem `(D, σ)` and both cutoffs! -/
theorem maximalL2_of_algebraicWall {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    (halg : Upgrade58.AlgebraicWall Ω) (hj : Jet.Terminates d)
    (hBW : BasuWongkewPathVolume) (hSF : SingularWallCover)
    (hRow : DyadicWaveParametrix) :
    ∀ D, Partition Ω D → ∀ σ : V d → ℝ, ContDiff ℝ ∞ σ →
      Spectral Ω D σ fun S => ∀ c,
        (∀ K : Set (V d), IsCompact K → K ⊆ Ω → Upgrade58.MaximalL2 S c K) ∧
        (∀ᵐ x ∂dx Ω, Upgrade58.maximal S c x ≠ ⊤ ∧ LocalLaw S c x) ∧
        (∀ᵐ x ∂dx Ω, ∃ C : ℝ, 0 < C ∧ ∀ t ≥ Real.exp (Real.exp 1),
          |diagonal S c t x - a d * t ^ d| ≤ C * t ^ (d - 1) / Upgrade58.doubleLog t) := by
  obtain ⟨G_sf, hG_ne, hG_wall, hweak⟩ := hSF.weakLoss hΩ halg
  have hvol_false : Upgrade58.PathVolume Ω G_sf false := hBW.pathVolume d Ω hΩ hj G_sf hG_ne hG_wall
  have hint_boxes : Upgrade58.IntegerBoxes Ω G_sf false := hvol_false.integer
  intro D hD σ hσ
  obtain ⟨S₀, hS₀⟩ := smooth_basis hΩ hD hσ
  have hspec := Upgrade58.maximal_of_countable hΩ hG_wall hint_boxes hweak hS₀ fun K hK hKsub B hB => by
    exact rationalRows_of_windows hRow hΩ hD hσ hS₀ K hK hKsub B hB
  refine ⟨hspec.1, fun S hS c => ?_⟩
  obtain ⟨hmax, hae⟩ := hspec.2 S hS c
  exact ⟨hmax, hae, ae_doubleLog_saving_of_maximal_finite (hae.mono fun _ h => h.1)⟩

end Weyl
