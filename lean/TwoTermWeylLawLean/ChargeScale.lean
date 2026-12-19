module

public import TwoTermWeylLawLean.Chord

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Charge

open Collar

variable {d : ℕ} {Ω : Set (V d)} {r C a : ℝ} {M : ℝ≥0∞}

def region (Ω : Set (V d)) (r C a : ℝ) : Set (State d) := by
  classical
  exact if a^2+a ≤ r ∧ (2+C)*a^2 ≤ r then thin Ω ((2+C)*a^2) ((1+C)*a) else univ

theorem region_measurable (Ω : Set (V d)) (r C a : ℝ) : MeasurableSet (region Ω r C a) := by
  unfold region
  split
  · exact thin_measurable _ _ _
  · exact MeasurableSet.univ

theorem region_bound (hΩ : Domain Ω) (hb : Bounds Ω r C M) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      liouville Ω (region Ω r C a) ≤ K * ENNReal.ofReal (a^3) := by
  obtain ⟨F,hF,h⟩ := thin_volume hΩ hb
  have : IsFiniteMeasure (liouville Ω) := finite_liouville hΩ.2.2.2.1
  let P := F * ENNReal.ofReal (2+C) * ENNReal.ofReal (1+C)
  let Q := liouville Ω univ * ENNReal.ofReal (((2+C)/r)^3)
  have hP : P ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hF ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hQ : Q ≠ ⊤ := ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top
  refine ⟨P+Q,ENNReal.add_ne_top.mpr ⟨hP,hQ⟩,?_⟩
  intro a ha h₁
  have hc := hb.positive
  have hr := hb.radius
  rw [add_mul,region]
  split
  next hh =>
    apply le_add_right
    refine (h _ _ (by positivity) hh.2 (by positivity)).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2+C),
      ENNReal.ofReal_mul (by positivity : 0 ≤ 1+C),ENNReal.ofReal_pow ha 2,
      ENNReal.ofReal_pow ha 3,pow_succ (ENNReal.ofReal a) 2]
    unfold P
    ac_rfl
  next hh =>
    apply le_add_left
    have hle : r ≤ (2+C)*a := by
      by_contra! hlt
      have h₂ : a^2 ≤ a := by nlinarith
      exact hh ⟨by nlinarith,(mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 2+C)).trans hlt.le⟩
    have hg : 1 ≤ (2+C)/r*a := by rw [div_mul_eq_mul_div,one_le_div hr]; exact hle
    unfold Q
    rw [mul_assoc,← ENNReal.ofReal_mul (by positivity),← mul_pow]
    exact le_mul_of_one_le_right (by simp) (by
      simpa using ENNReal.ofReal_le_ofReal (one_le_pow₀ hg (n := 3)))

def width (n : ℕ) := (2⁻¹ : ℝ)^n

theorem width_range (n : ℕ) : width n ∈ Ioc (0 : ℝ) 1 :=
  ⟨by unfold width; positivity,pow_le_one₀ (by norm_num) (by norm_num)⟩

def weight (a : ℝ) := 1 + Real.log (1/a)

theorem weight_ge (ha : a ∈ Ioc (0 : ℝ) 1) : 1 ≤ weight a :=
  le_add_of_nonneg_right (Real.log_nonneg ((one_le_div ha.1).mpr ha.2))

theorem scale (ha : a ∈ Ioc (0 : ℝ) 1) :
    ∃ n : ℕ, a ≤ width n ∧ width n ≤ 2*a ∧ weight a ≤ (n:ℝ)+2 := by
  obtain ⟨n,hl,hr⟩ := exists_nat_pow_near_of_lt_one ha.1 ha.2
    (show (0 : ℝ) < 2⁻¹ by norm_num) (by norm_num)
  refine ⟨n,hr,by unfold width; rw [pow_succ] at hl; linarith,?_⟩
  have hh := Real.log_le_log (by positivity) hl.le
  rw [Real.log_pow,Real.log_inv,Nat.cast_succ] at hh
  rw [weight,one_div,Real.log_inv]
  nlinarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num),
    Nat.cast_nonneg (α := ℝ) n]

end Charge
end Weyl
