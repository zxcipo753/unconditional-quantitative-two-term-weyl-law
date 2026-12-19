module

public import TwoTermWeylLawLean.Tubes

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics Metric
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl

variable {d L K : ℕ} {Ω : Set (V d)} {t ε β : ℝ}

theorem W_integrable (hΩ : Domain Ω) (hm : Measurable (W Ω L ε)) :
    Integrable (W Ω L ε) (liouville Ω) := by
  have : IsFiniteMeasure (liouville Ω) := finite_liouville hΩ.2.2.2.1
  refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_of_nonneg W_nonneg]
  exact W_le_one

theorem W_integral_mono (hΩ : Domain Ω) (hm : Measurable (W Ω L ε)) (h : K ≤ L) :
    (∫ z, W Ω K ε z ∂liouville Ω) ≤ ∫ z, W Ω L ε z ∂liouville Ω :=
  integral_mono_of_nonneg (Eventually.of_forall fun _ => W_nonneg)
    (W_integrable hΩ hm) (Eventually.of_forall fun _ => W_mono h le_rfl)

/-- A fixed-time estimate and a packet estimate up to a small multiple of
log t, available only past an arbitrary lower observation threshold. -/
def Restricted (Ω : Set (V d)) (β : ℝ) (R : ℝ → ℝ) : Prop :=
  ∃ (A a : ℝ) (m : ℕ), 0 < A ∧ 0 < a ∧ ∀ᶠ t in atTop,
    normalized d R t ≤ A ∧
    ∀ K : ℕ, m ≤ K → (K : ℝ) ≤ a * Real.log t →
      normalized d R t ≤ A * dynamicCost Ω β t K

theorem extend_observation (hΩ : Domain Ω)
    (hm : ∀ L : ℕ, ∀ ε : ℝ, 0 < ε → Measurable (W Ω L ε))
    {R : ℝ → ℝ} (hr : Restricted Ω β R) :
    InfimumBound d R (dynamicCost Ω β) := by
  obtain ⟨A,a,m,hA,ha,h⟩ := hr
  let δ := min a 1
  let B := ((m : ℝ) + 2) / δ
  have hδ : 0 < δ := lt_min ha zero_lt_one
  have hδa : δ ≤ a := min_le_left _ _
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hB : 1 ≤ B := by
    unfold B
    rw [le_div_iff₀ hδ]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  apply infimum_of_each
  refine ⟨A * B,mul_pos hA (by linarith),?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with t ht htp
  intro L hL
  have hpos : 0 < (L : ℝ) := by exact_mod_cast (by have := hL.1; omega : 0 < L)
  have hi : 0 ≤ ∫ z, W Ω L (t ^ (-β)) z ∂liouville Ω := integral_nonneg fun _ => W_nonneg
  rw [mul_assoc]
  by_cases hbig : (m : ℝ) + 2 ≤ δ * (L : ℝ)
  · let K := ⌊δ * (L : ℝ)⌋₊
    have hk : (K : ℝ) ≤ δ * (L : ℝ) := Nat.floor_le (by positivity)
    have hk' : δ * (L : ℝ) < (K : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk0 : 0 < (K : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hkl : K ≤ L := by exact_mod_cast hk.trans (mul_le_of_le_one_left hpos.le hδ1)
    have hka : (K : ℝ) ≤ a * Real.log t := hk.trans
      (mul_le_mul hδa hL.2 hpos.le ha.le)
    apply (ht.2 K (Nat.le_floor (by linarith)) hka).trans
    apply mul_le_mul_of_nonneg_left _ hA.le
    have hrec : 1 / (K : ℝ) ≤ B * (1 / (L : ℝ)) := by
      rw [mul_one_div,div_le_div_iff₀ hk0 hpos]
      unfold B
      rw [div_mul_eq_mul_div,le_div_iff₀ hδ]
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hw := W_integral_mono hΩ (hm _ _ (Real.rpow_pos_of_pos htp (-β))) hkl
    unfold dynamicCost
    rw [mul_add]
    exact add_le_add hrec (hw.trans (le_mul_of_one_le_left hi hB))
  · apply ht.1.trans
    apply le_mul_of_one_le_right hA.le
    have hbl : (L : ℝ) ≤ B := (le_div_iff₀' hδ).mpr (le_of_not_ge hbig)
    unfold dynamicCost
    rw [mul_add,mul_one_div]
    exact le_add_of_le_of_nonneg ((one_le_div hpos).mpr hbl) (mul_nonneg (by linarith) hi)

theorem dynamic_from_restricted
    (hm : ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
      ∀ L : ℕ, ∀ ε : ℝ, 0 < ε → Measurable (W Ω L ε))
    (hr : ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
      ∀ (w : Wall) (β : ℝ), 0 < β → β < 1 / 2 → Spectral Ω (w.D Ω) 0 fun S =>
        ∀ c, Restricted Ω β (err Ω w S c)) :
    TheoremC := by
  intro d Ω hΩ
  refine ⟨hm d Ω hΩ,?_⟩
  intro w β hβ hb
  obtain ⟨hs,h⟩ := hr d Ω hΩ w β hβ hb
  exact ⟨hs,fun S hS c => extend_observation hΩ (hm d Ω hΩ) (h S hS c)⟩

end Weyl

