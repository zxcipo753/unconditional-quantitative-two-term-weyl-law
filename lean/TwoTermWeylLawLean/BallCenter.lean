module

public import TwoTermWeylLawLean.Powers

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics Metric
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl

namespace Ball

/-- Contribution of the radial modes at cutoff kπ. Index 0 contributes
zero and is included to avoid truncated subtraction at the lower end. -/
def radial (c : Cut) (k : ℕ) : ℝ :=
  Real.pi / 2 * ∑ j ∈ Finset.range (if c = .closed then k+1 else k), (j : ℝ) ^ 2

theorem squares (k : ℕ) :
    6 * (∑ j ∈ Finset.range k, (j : ℝ) ^ 2) =
      (k : ℝ) * (k - 1 : ℝ) * (2 * (k : ℝ) - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

def freq (k : ℕ) : ℝ := k * Real.pi

theorem radial_jump (k : ℕ) :
    radial .closed k - radial .strict k = freq k ^ 2 / (2 * Real.pi) := by
  have hπ := Real.pi_pos
  simp only [radial, freq, ite_true, reduceCtorEq, ite_false,
    Finset.sum_range_succ]
  field_simp
  ring

theorem radial_strict (k : ℕ) :
    radial .strict k - a 3 * freq k ^ 3 =
      -(freq k ^ 2 / (4 * Real.pi)) + freq k / 12 := by
  have hπ := Real.pi_pos
  rw [three_volume]
  simp only [radial, freq, reduceCtorEq, ite_false]
  field_simp
  linear_combination 48 * squares k

theorem radial_closed (k : ℕ) :
    radial .closed k - a 3 * freq k ^ 3 =
      freq k ^ 2 / (4 * Real.pi) + freq k / 12 := by
  have hj := radial_jump k
  have hs := radial_strict k
  rw [show freq k ^ 2 / (2 * Real.pi) = 2 * (freq k ^ 2 / (4 * Real.pi)) by ring] at hj
  linarith

theorem radial_lower (c : Cut) (k : ℕ) (hk : 1 ≤ k) :
    (1 / (8 * Real.pi)) * (freq k) ^ 2 < |radial c k - a 3 * freq k ^ 3| := by
  have hπ := Real.pi_pos
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ht : Real.pi ≤ freq k := by
    unfold freq
    nlinarith
  have hp : 0 < freq k := hπ.trans_le ht
  have hq : freq k / 12 < 1 / (8 * Real.pi) * freq k ^ 2 := by
    field_simp
    linarith
  cases c with
  | closed =>
    rw [radial_closed]
    apply lt_of_lt_of_le _ (le_abs_self _)
    rw [show freq k ^ 2 / (4 * Real.pi) = 2 * (1 / (8 * Real.pi) * freq k ^ 2) by ring]
    linarith
  | strict =>
    rw [radial_strict]
    apply lt_of_lt_of_le _ (neg_le_abs _)
    rw [show freq k ^ 2 / (4 * Real.pi) = 2 * (1 / (8 * Real.pi) * freq k ^ 2) by ring]
    linarith

theorem radial_obstruction (f : ℝ → ℝ) (c : Cut)
    (h : ∀ k : ℕ, 1 ≤ k → f (freq k) = radial c k) :
    ¬ (fun t => f t - a 3 * t ^ 3) =o[atTop] (fun t : ℝ => t ^ 2) := by
  intro hsmall
  have hπ := Real.pi_pos
  have ht : Tendsto freq atTop atTop :=
    Tendsto.atTop_mul_const hπ tendsto_natCast_atTop_atTop
  have hε := isLittleO_iff.mp hsmall (show 0 < 1 / (8 * Real.pi) by positivity)
  obtain ⟨k,hk,hh⟩ := ((eventually_ge_atTop 1).and (ht.eventually hε)).exists
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (freq k)),h k hk] at hh
  exact (radial_lower c k hk).not_ge hh

theorem center_failure {S : Spectrum 3} (c : Cut)
    (h : ∀ k : ℕ, 1 ≤ k → diagonal S c (freq k) 0 = radial c k) :
    ¬ LocalLaw S c 0 := radial_obstruction (fun t => diagonal S c t 0) c h

end Ball

end Weyl

