module

public import TwoTermWeylLawLean.Upgrade58.PathVolume

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Real
open scoped RealInnerProductSpace ENNReal Topology

namespace Weyl.Upgrade58
open Impact

variable {d : ℕ} {Ω : Set (V d)} {G : MvPolynomial (Fin d) ℝ}

/-- One spatial tolerance for an entire logarithmic frequency interval. -/
def tolerance (B : ℝ) (L : ℕ) := exp (-(exp ((B+2)*L)) / 24)

theorem tolerance_margin {B t : ℝ} {L : ℕ} (ht : 1 < t)
    (hl : (B+2)*L ≤ doubleLog t) (hL : 24 ≤ exp ((B+2)*L)) :
    2 * t^(-(1:ℝ)/12) ≤ tolerance B L := by
  have he := (exp_le_exp.mpr hl).trans_eq (Real.exp_log (Real.log_pos ht))
  rw [tolerance,Real.rpow_def_of_pos (by linarith : 0 < t)]
  refine (mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ exp 1 by
    linarith [Real.add_one_le_exp 1]) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith

theorem tolerance_decay {B : ℝ} (hb : 1 ≤ B) (n : ℕ) :
    ∀ᶠ L : ℕ in atTop, ∀ q ≤ L, B^q * (L:ℝ)^n *
      tolerance B L ^ ((B^q)⁻¹ : ℝ) ≤ 1 / (L:ℝ)^8 := by
  have hp : 0 < B := by linarith
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (24 * (B+n+8))),eventually_ge_atTop 1] with L hL hl
  have h : 0 < (L:ℝ) := by exact_mod_cast hl
  intro q hq
  have hqlog : (q : ℝ) * Real.log B ≤ L * B :=
    mul_le_mul (by exact_mod_cast hq) (Real.log_le_self hp.le) (Real.log_nonneg hb) h.le
  have hexp : exp (2 * L) * B ^ q ≤ exp ((B+2)*L) := by
    rw [← Real.exp_log hp, ← Real.exp_natCast_mul, ← Real.exp_add, exp_le_exp]
    rw [Real.exp_log hp]
    linarith
  have hdec : (B+n+8)*L ≤ exp ((B+2)*L) / 24 / B^q := by
    rw [le_div_iff₀ (by positivity),le_div_iff₀ (by norm_num : (0:ℝ) < 24)]
    have hsq : (L : ℝ)^2 ≤ exp (2 * L) := by
      nlinarith [Real.quadratic_le_exp_of_nonneg (show 0 ≤ 2 * (L : ℝ) by positivity)]
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right hsq (by positivity)).trans hexp)
    nlinarith [mul_le_mul_of_nonneg_right hL (show 0 ≤ (L : ℝ) * B ^ q by positivity)]
  unfold tolerance
  rw [← Real.exp_mul,le_div_iff₀ (by positivity),← Real.log_le_log_iff (by positivity) one_pos,
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_exp,Real.log_pow,Real.log_pow,
    Real.log_pow,Real.log_one,← div_eq_mul_inv,neg_div,neg_div]
  push_cast
  nlinarith [Real.log_le_self h.le]

theorem spatial_boxes (hΩ : Domain Ω) (hv : PathVolume Ω G false) (k : ℕ) :
    ∃ B A : ℝ, 1 ≤ B ∧ 0 < A ∧ ∀ᶠ L : ℕ in atTop,
      tolerance B L ≤ ((L:ℝ)^7)⁻¹ / 2 ∧
      (liouville Ω).real (⋃ q ∈ Finset.Icc 1 L,
        pathBox G q (((L:ℝ)^7)^(k+2)) (tolerance B L) false) ≤ A / (L:ℝ)^7 := by
  obtain ⟨B,A,m,hb,ha,h⟩ := hv
  have : IsFiniteMeasure (liouville Ω) := finite_liouville hΩ.2.2.2.1
  refine ⟨B,A,hb,ha,?_⟩
  filter_upwards [tolerance_decay hb (7*((k+2)*m)),tolerance_decay hb 0,
    eventually_ge_atTop 2] with L hl h0 hL
  have hl' : 2 ≤ (L:ℝ) := by exact_mod_cast hL
  have hp : 0 < (L:ℝ) := by linarith
  have he : tolerance B L ≤ 1 / (L:ℝ)^8 := by simpa using h0 0 (Nat.zero_le L)
  have he' : tolerance B L ≤ 1 := he.trans (div_le_self zero_le_one (one_le_pow₀ (by linarith)))
  have hH : (L:ℝ) ≤ ((L:ℝ)^7)^(k+2) := by
    rw [← pow_mul]; exact le_self_pow₀ (by linarith) (by omega)
  constructor
  · apply he.trans
    field_simp
    linarith
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  calc
    _ ≤ ∑ _q ∈ Finset.Icc 1 L, A * (1 / (L:ℝ)^8) := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hq
      refine (h q h1 _ (tolerance B L) ((Nat.cast_le.mpr h2).trans hH) (hl'.trans hH)
        (exp_pos _) he').trans (mul_le_mul_of_nonneg_left ?_ ha.le)
      rw [← pow_mul,← pow_mul]
      exact hl q h2
    _ = A / (L:ℝ)^7 := by
      simp only [Finset.sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel_right]
      field_simp

end Weyl.Upgrade58
