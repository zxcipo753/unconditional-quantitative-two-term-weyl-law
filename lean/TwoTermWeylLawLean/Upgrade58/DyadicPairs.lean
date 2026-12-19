module

public import TwoTermWeylLawLean.Upgrade58.SpatialAngular
public import TwoTermWeylLawLean.Upgrade58.Maximal

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Real
open scoped RealInnerProductSpace ENNReal Topology

namespace Weyl.Upgrade58
open Impact

variable {d : ℕ} {Ω : Set (V d)} {G : MvPolynomial (Fin d) ℝ}

/-- The last row needs only a unit mass bound. Earlier rows are supported
in the lost angular region at twice the available time. -/
def rowLoss (Ω : Set (V d)) (B : ℝ) (L : ℕ) (T : ℝ) (x : V d) :=
  if (L:ℝ) < T then (1:ℝ) else
    (directions d).real (goodDirections Ω (loopExclusion Ω B) L T x)ᶜ

def ratio (p : ℝ) := ((1:ℝ)/2)^(p/2-1)

theorem dyadic_gain {p A L T : ℝ} (hp : 2 < p) (ha : 1 ≤ A) (hl : 0 < L)
    (ht : 0 < T) {r : ℕ} (hr : T * 2^r ≤ 2*L) {m : ℝ} (hm : m ≤ A * (T/L)^p) :
    (L/T) * √m ≤ √A * 2^(p/2) * ratio p ^ r := by
  have h : 0 < T/L := div_pos ht hl
  have hh : T/L ≤ 2 * ((1:ℝ)/2)^r := by
    rw [one_div,inv_pow,← div_eq_mul_inv,div_le_div_iff₀ hl (by positivity)]
    exact hr
  have ha' : 0 ≤ A := by linarith
  have he : √((T/L)^p) = (T/L)^(p/2) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul h.le]
    ring_nf
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm) (by positivity : 0 ≤ L/T)).trans ?_
  rw [Real.sqrt_mul ha',he,mul_left_comm,← inv_div,← div_eq_inv_mul,
    ← Real.rpow_sub_one h.ne']
  have hh' := Real.rpow_le_rpow h.le hh (show 0 ≤ p/2-1 by linarith)
  rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_pow_comm (by norm_num),
    Real.rpow_sub_one (by norm_num : (2:ℝ) ≠ 0)] at hh'
  unfold ratio
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (hh'.trans ?_) (by positivity)
  exact mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ (2:ℝ)^(p/2) by positivity])
    (by positivity)

theorem log_cube : ∀ᶠ t : ℝ in atTop, 1 ≤ doubleLog t ∧ 0 < t ∧
    doubleLog t ^ 3 ≤ √t := by
  have hh := (isLittleO_log_rpow_rpow_atTop 3 (by norm_num : (0:ℝ) < 1/2)).bound
    (by norm_num : (0:ℝ) < 1)
  filter_upwards [doubleLog_tendsto.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 1,hh] with t h ht h'
  have ht' : 0 < t := by linarith
  have hl := Real.log_nonneg ht.le
  refine ⟨h,ht',?_⟩
  rw [one_mul,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
    ← Real.sqrt_eq_rpow,show (3:ℝ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast] at h'
  exact (pow_le_pow_left₀ (by linarith : 0 ≤ doubleLog t) (Real.log_le_self hl) 3).trans h'

/-- Unnormalized mixed sharp-projector comparison after division by h.
T is twice the shorter available time. The row error is uniform in x. -/
def MixedPairs (Ω : Set (V d)) (S : Spectrum d) (c : Cut) (K : Set (V d))
    (B s : ℝ) : Prop :=
  ∃ C M t₀ : ℝ, 0 < C ∧ 0 < M ∧ ∀ᵐ x ∂dx K, ∀ t ≥ t₀,
    ∃ (L J : ℕ) (F : ℕ → ℕ → ℝ), 1 ≤ L ∧ doubleLog t ≤ M * L ∧
      (J:ℝ)+1 ≤ M * doubleLog t ∧
      |diagonal S c t x - a d * t ^ d| / t^(d-1) ≤
        |∑ r ∈ Finset.range (J+1), ∑ i ∈ Finset.range (r+1), F r i| ∧
      ∀ r ≤ J, ∃ T : ℝ, s ≤ T ∧ T * 2^r ≤ 2 * L ∧
        ∀ i ≤ r, |F r i| ≤ C * (√(rowLoss Ω B L T x) / T + 1 / √t)

end Weyl.Upgrade58
