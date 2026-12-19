module

public import TwoTermWeylLawLean.Upgrade58.ImpactTail

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped ENNReal

namespace Weyl.Upgrade58
open Impact

variable {d : ℕ} {Ω : Set (V d)} {p b D : ℝ}

private theorem rate_algebra (a u b r : ℝ) (hr : 0 < r) (he : r = u/b) (i : ℕ) :
    a * ((i:ℝ)+3)^6 * u^(i+1) / b^i =
      a * u / r^3 * (((i+3 : ℕ) : ℝ)^6 * r^(i+3)) := by
  rw [pow_add r, pow_succ u,← mul_assoc _ (r ^ i), ← mul_assoc, div_mul_eq_mul_div,
    ← mul_assoc (a*u),mul_div_cancel_right₀ _ (pow_ne_zero _ hr.ne'),he,div_pow]
  push_cast
  ring

theorem rate_summable (hd : 1 ≤ D) (hp : p < 3) (hb : 2^p < b) :
    Summable (fun k : ℕ => thresholdRate D (k+1) ^ p / b^k) := by
  let u := (2:ℝ)^p
  have hu : 0 < u := by unfold u; positivity
  have hb' : 0 < b := hu.trans hb
  let r := u / b
  have hr : 0 < r := div_pos hu hb'
  have hr' : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg hr.le]
    exact (div_lt_one hb').mpr hb
  have hs := (summable_nat_add_iff (f := fun k : ℕ => (k:ℝ)^6 * r^k) 3).mpr (summable_pow_mul_geometric_of_norm_lt_one 6 hr')
  have hd' : 0 < D := by linarith
  refine Summable.of_nonneg_of_le (fun i => by unfold thresholdRate; positivity) (fun i => ?_)
    (hs.mul_left (D^p * u / r^3))
  have he : (((i:ℝ)+3)^2)^p ≤ ((i:ℝ)+3)^6 := by
    rw [← Real.rpow_natCast_mul (by positivity),← Real.rpow_natCast _ 6]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) i])
      (by push_cast; linarith)
  unfold thresholdRate
  rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow hd'.le (by positivity),
    ← Real.rpow_pow_comm (by norm_num : (0:ℝ) ≤ 2)]
  rw [Nat.cast_succ,show (i:ℝ)+1+2 = i+3 by ring]
  refine le_trans ?_ (rate_algebra (D^p) u b r hr rfl i).le
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ D ^ p)) (by positivity : 0 ≤ u ^ (i+1))) (by positivity : 0 ≤ b ^ i)

theorem rate_envelope {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (hd : 1 ≤ D) (hp : 2 < p) (hp' : p < 3) (hb : 2^p < b)
    {A : ℝ} (_ha : 0 ≤ A) {E : ℕ → Set X} (hm : ∀ k, MeasurableSet (E k))
    (he : ∀ k, b^k * μ.real (E k) ≤ A) :
    ∃ G : X → ℝ, Measurable G ∧ Integrable G μ ∧ (∀ x, 0 ≤ G x) ∧
      ∀ᵐ x ∂μ, ∀ y : ℝ, 0 ≤ y → (∀ k, x ∉ E k → y ≤ thresholdRate D k) → y^p ≤ G x := by
  classical
  have hd' : 0 < D := by linarith
  have hb' : 0 < b := lt_trans (by positivity) hb
  let F := fun k => (E k).indicator (fun _ => thresholdRate D (k+1) ^ p)
  have hi (k) : Integrable (F k) μ := (integrable_const _).indicator (hm k)
  have hF (k) : Measurable (F k) := measurable_const.indicator (hm k)
  have hn (k x) : 0 ≤ F k x := indicator_nonneg (fun _ _ => by unfold thresholdRate; positivity) x
  have hs : Summable (fun k => ∫ x, F k x ∂μ) := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg (hn k)) (fun k => ?_)
      ((rate_summable hd hp' hb).mul_left A)
    unfold F
    rw [integral_indicator (hm k),setIntegral_const,smul_eq_mul,← mul_div_assoc,
      le_div_iff₀ (by positivity)]
    rw [mul_right_comm,mul_comm _ (b^k)]
    exact mul_le_mul_of_nonneg_right (he k) (by unfold thresholdRate; positivity)
  let Y := fun x => ∑' k, ENNReal.ofReal (F k x)
  have hY : Measurable Y := Measurable.tsum fun k => (hF k).ennreal_ofReal
  have hfin : (∫⁻ x, Y x ∂μ) ≠ ⊤ := by
    unfold Y
    rw [lintegral_tsum fun k => (hF k).ennreal_ofReal.aemeasurable]
    simp_rw [fun k => (ofReal_integral_eq_lintegral_ofReal (hi k) (ae_of_all _ (hn k))).symm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg (hn i)) hs]
    exact ENNReal.ofReal_ne_top
  have hzero : 0 ≤ thresholdRate D 0 ^ p := by unfold thresholdRate; positivity
  refine ⟨fun x => thresholdRate D 0 ^ p + (Y x).toReal,measurable_const.add hY.ennreal_toReal,
    (integrable_const _).add (integrable_toReal_of_lintegral_ne_top hY.aemeasurable hfin),
    fun _ => add_nonneg hzero ENNReal.toReal_nonneg,?_⟩
  filter_upwards [ae_lt_top hY hfin] with x hx
  intro y hy h
  have ex : ∃ k, y ≤ thresholdRate D k := by
    obtain ⟨k,hk⟩ := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
      (eventually_ge_atTop y) |>.exists
    refine ⟨k,hk.trans (le_mul_of_one_le_left (by positivity) ?_)⟩
    exact one_le_mul_of_one_le_of_one_le hd (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  have hle := Real.rpow_le_rpow hy (Nat.find_spec ex) (by linarith : 0 ≤ p)
  refine hle.trans ?_
  cases hmin : Nat.find ex with
  | zero => exact le_add_of_nonneg_right ENNReal.toReal_nonneg
  | succ k =>
    have hmem : x ∈ E k := by
      by_contra hnot
      exact Nat.find_min ex (show k < Nat.find ex by omega) (h k hnot)
    refine le_add_of_nonneg_of_le hzero ((ENNReal.ofReal_le_iff_le_toReal hx.ne).mp ?_)
    have heq : F k x = thresholdRate D (k+1)^p := indicator_of_mem hmem _
    exact heq ▸ (le_tsum (fun j => ENNReal.ofReal (F j x)) k)

/-- A single integrable function dominates the p-th powers of the normalized
impact counts for all durations in both directions. A hit at the terminal
time is included. -/
theorem impact_moment (hΩ : Domain Ω) (hp : 2 < p) (hp' : p < 3) :
    ∃ G : State d → ℝ, Measurable G ∧ Integrable G (liouville Ω) ∧ (∀ z, 0 ≤ G z) ∧
      ∀ᵐ z ∂liouville Ω, ∀ w, w = z ∨ w = reverse z → ∀ o, Regular Ω w o →
        ∀ T : ℝ, 0 ≤ T → ∀ n : ℕ, o.t n ≤ T → ((n:ℝ)/(T+1))^p ≤ G z := by
  have : IsFiniteMeasure (liouville Ω) := finite_liouville hΩ.2.2.2.1
  have h₁ : 4 < (2:ℝ)^p := by
    convert Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) hp using 1
    norm_num
  have h₂ : (2:ℝ)^p < 8 := by
    convert Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) hp' using 1
    norm_num
  obtain ⟨b,hb,hb'⟩ := exists_between h₂
  obtain ⟨D,A,hd,ha,E,hm,he,hh⟩ := impact_tail hΩ (h₁.trans hb).le hb'
  obtain ⟨G,hG,hi,hn,h⟩ := rate_envelope hd hp hp' hb ha hm he
  have hr := reverse_preserving Ω
  have hw : ∀ᵐ z ∂liouville Ω, ∀ o, Regular Ω z o →
      ∀ T : ℝ, 0 ≤ T → ∀ n : ℕ, o.t n ≤ T → ((n:ℝ)/(T+1))^p ≤ G z := by
    filter_upwards [h,hh] with z hz hz'
    intro o ho T ht n ht'
    exact hz _ (by positivity) fun k hk => hz' k hk o ho T ht n ht'
  refine ⟨fun z => G z + G (reverse z),hG.add (hG.comp hr.measurable),
    hi.add (hr.integrable_comp_of_integrable hi),fun z => add_nonneg (hn _) (hn _),?_⟩
  filter_upwards [hw,hr.quasiMeasurePreserving.ae hw] with z hz hrz
  rintro w (rfl|rfl) o ho T ht n ht'
  · exact le_add_of_le_of_nonneg (hz o ho T ht n ht') (hn _)
  · exact le_add_of_nonneg_of_le (hn _) (hrz o ho T ht n ht')

end Weyl.Upgrade58
