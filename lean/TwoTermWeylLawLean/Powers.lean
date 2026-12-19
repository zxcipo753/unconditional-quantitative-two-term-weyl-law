module

public import TwoTermWeylLawLean.SpecGate

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics Metric
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl

variable {d m : ℕ} {Ω : Set (V d)} {μ : ℕ → ℝ} {A B : ℝ}

/-- Large cutoffs absorb the entire negative spectrum, including the
sign change caused by even powers. -/
theorem cutoff_power (c : Cut) {x t : ℝ} (hx : -t ^ 2 < x) (hm : 1 ≤ m) :
    c.test (x ^ m) (t ^ (2 * m)) ↔ c.test x (t ^ 2) := by
  rw [pow_mul]
  have hm' : m ≠ 0 := by omega
  by_cases h : 0 ≤ x
  · cases c
    · exact pow_le_pow_iff_left₀ h (sq_nonneg _) hm'
    · exact pow_lt_pow_iff_left₀ h (sq_nonneg _) hm'
  · have hxt := (lt_of_not_ge h).trans_le (sq_nonneg t)
    have hpow := (le_abs_self (x ^ m)).trans_lt (by
      rw [abs_pow]
      exact (pow_lt_pow_iff_left₀ (abs_nonneg _) (sq_nonneg _) hm').mpr
        (abs_lt.mpr ⟨hx,hxt⟩) : |x ^ m| < (t ^ 2) ^ m)
    cases c
    · exact iff_of_true hpow.le hxt.le
    · exact iff_of_true hpow hxt

theorem powers_eventually_equal (hμ : Tendsto μ atTop atTop) (c : Cut) (hm : 1 ≤ m) :
    count μ c m =ᶠ[atTop] count μ c 1 := by
  obtain ⟨b,hb⟩ := bddBelow_range_of_tendsto_atTop_atTop hμ
  filter_upwards [eventually_gt_atTop (max 1 (-b))] with t ht
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp ht
  have h : -t ^ 2 < b := by nlinarith
  unfold count
  congr 2
  ext j
  simp only [mem_ofPred_eq, pow_one, mul_one]
  exact cutoff_power c (h.trans_le (hb (mem_range_self j))) hm

theorem spectral_power (hμ : Tendsto μ atTop atTop) {c : Cut} (hm : 1 ≤ m)
    (h : Law Ω (count μ c 1) A B) : Law Ω (count μ c m) A B := by
  refine Asymptotics.IsLittleO.congr' h ?_ (EventuallyEq.refl ..)
  filter_upwards [powers_eventually_equal hμ c hm] with t ht
  simp only [remainder, ht]

theorem all_powers {σ : V d → ℝ} {D : Set (V d)}
    (h : Spectral Ω D σ fun S => ∀ c, Law Ω (count S.μ c 1) A B) :
    Spectral Ω D σ fun S => ∀ c m, 1 ≤ m → Law Ω (count S.μ c m) A B := by
  refine ⟨h.1, fun S hS c m hm => ?_⟩
  exact spectral_power hS.2.2.2 hm (h.2 S hS c)

theorem law_sandwich {N lo hi : ℝ → ℝ} (hlo : Law Ω lo A B) (hhi : Law Ω hi A B)
    (h : ∀ᶠ t in atTop, lo t ≤ N t ∧ N t ≤ hi t) : Law Ω N A B := by
  apply isLittleO_iff.mpr
  intro ε hε
  filter_upwards [isLittleO_iff.mp hlo hε, isLittleO_iff.mp hhi hε, h] with t h₁ h₂ hN
  simp only [Real.norm_eq_abs, remainder, abs_le] at h₁ h₂ ⊢
  constructor <;> linarith [hN.1,hN.2]

/-- The Maxwell cancellation and the signed d−3 shear factor require
real subtraction in dimension two. -/
theorem degree_one_surface {d : ℕ} (hd : 2 ≤ d) :
    diffChoose (d-2) 1 = (d : ℝ) - 3 := by
  simp [diffChoose, Nat.cast_sub hd]
  ring

theorem three_volume : a 3 = 1 / (6 * Real.pi ^ 2) := by
  have hπ := Real.pi_pos
  have hs := Real.sqrt_pos.2 hπ
  unfold a omega
  rw [Nat.cast_ofNat, show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num,
    add_comm 1, Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq, Real.rpow_add hπ, Real.rpow_one, ← Real.sqrt_eq_rpow]
  field_simp
  ring

theorem maxwell_coefficients (c : ℝ) (hc : 0 < c) :
    (Nat.choose (3-1) 1 : ℝ) * a 3 / c ^ 3 = 1 / (3 * Real.pi ^ 2 * c ^ 3) ∧
    Wall.dirichlet.sign * diffChoose (3-2) 1 * b 3 = 0 := by
  have hπ := Real.pi_pos
  constructor
  · rw [three_volume]
    norm_num
    field_simp
    ring
  · norm_num [diffChoose]

end Weyl
