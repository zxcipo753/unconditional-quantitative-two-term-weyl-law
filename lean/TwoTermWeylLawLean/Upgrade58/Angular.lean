module

public import TwoTermWeylLawLean.Upgrade58.Maximal

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Real
open scoped ENNReal

namespace Weyl.Upgrade58

/-- A single integrable bound valid at every positive integer scale.
The stronger cubic weight suffices for any moment in (2,3). -/
theorem exceptional_majorant {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {B : ℕ → X → ℝ} (hi : ∀ L, Integrable (B L) μ) (hn : ∀ L x, 0 ≤ B L x)
    {C : ℝ}
    (hvol : ∀ L : ℕ, 1 ≤ L → (∫ x, B L x ∂μ) ≤ C / (L : ℝ)^7) :
    ∃ A : X → ℝ, Integrable A μ ∧ ∀ᵐ x ∂μ, 0 ≤ A x ∧
      ∀ L : ℕ, ∀ p : ℝ, p ≤ 3 → 1 ≤ L → (L : ℝ)^p * B L x ≤ A x := by
  let f := fun (L : ℕ) x => (L : ℝ)^3 * B L x
  have hi' (L) : Integrable (f L) μ := (hi L).const_mul _
  have hn' (L x) : 0 ≤ f L x := mul_nonneg (by positivity) (hn L x)
  let E := fun x => ∑' L, ENNReal.ofReal (f L x)
  have hm (L) := (hi' L).aemeasurable.ennreal_ofReal
  have hE : AEMeasurable E μ := AEMeasurable.tsum hm
  have hsum : Summable fun L => ∫ x, f L x ∂μ := by
    have hs := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 4)).mul_left C
    refine Summable.of_nonneg_of_le (fun i => integral_nonneg (hn' i)) (fun i => ?_) hs
    unfold f
    rw [integral_const_mul]
    by_cases h : i = 0
    · simp [h]
    have hp : 0 < (i : ℝ) := by positivity
    calc
      _ ≤ (i : ℝ)^3 * (C / (i : ℝ)^7) :=
        mul_le_mul_of_nonneg_left (hvol i (by omega)) (by positivity)
      _ = _ := by field_simp
  have hfin : ∫⁻ x, E x ∂μ ≠ ⊤ := by
    unfold E
    rw [lintegral_tsum hm]
    simp_rw [fun i => (ofReal_integral_eq_lintegral_ofReal (hi' i)
      (ae_of_all μ (hn' i))).symm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg (hn' i)) hsum]
    exact ENNReal.ofReal_ne_top
  refine ⟨fun x => (E x).toReal, integrable_toReal_of_lintegral_ne_top hE hfin, ?_⟩
  filter_upwards [ae_lt_top' hE hfin] with x hx
  refine ⟨ENNReal.toReal_nonneg, fun L p hp hL => ?_⟩
  apply (ENNReal.ofReal_le_iff_le_toReal hx.ne).mp
  apply le_trans _ (le_tsum (fun k => ENNReal.ofReal (f k x)) L)
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ (hn L x)
  simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hL : (1 : ℝ) ≤ L) hp

/-- Fiberwise Markov bound, uniform in the good time T. The function z is
the p-th power of the maximal count, with constants absorbed into z. -/
theorem angular_loss {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    {G B : Set Y} {z : Y → ℝ} {L T p a : ℝ}
    (hL : 0 < L) (hT : 1 ≤ T) (hp : 0 ≤ p)
    (hi : Integrable z ν) (hz : ∀ y, 0 ≤ z y)
    (hb : L^p * ν.real B ≤ a)
    (hbad : Gᶜ ⊆ B ∪ {y | (L/T)^p ≤ z y}) :
    ν.real Gᶜ ≤ (a + ∫ y, z y ∂ν) * (T/L)^p := by
  have hTp : 0 < T := lt_of_lt_of_le one_pos hT
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all ν hz) hi ((L/T)^p)
  have hpow : (T/L)^p = ((L/T)^p)⁻¹ := by
    rw [← Real.inv_rpow (by positivity), inv_div]
  rw [hpow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  apply (mul_le_mul_of_nonneg_left ((measureReal_mono hbad).trans
    (measureReal_union_le _ _)) (by positivity : 0 ≤ (L/T)^p)).trans
  rw [mul_add]
  exact add_le_add ((mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (by positivity) (div_le_self hL.le hT) hp) measureReal_nonneg).trans hb) hm

end Weyl.Upgrade58
