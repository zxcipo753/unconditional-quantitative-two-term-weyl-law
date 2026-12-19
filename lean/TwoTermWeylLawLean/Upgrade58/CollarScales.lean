module

public import TwoTermWeylLawLean.Upgrade58.GoodDirections

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace Weyl.Upgrade58
open Impact Collar

variable {d : ℕ} {Ω : Set (V d)} {D : ℝ}

def exclusion (Ω : Set (V d)) (D : ℝ) (m L : ℕ) :=
  visits Ω (-6*L-D) (6*L+D) (((L:ℝ)^m)⁻¹)

/-- Simultaneous loss bounds for the scales in §§15.7 and 16.4. -/
theorem scaled_collar (hΩ : Domain Ω) (hD : 0 ≤ D) {m : ℕ} (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop,
      (liouville Ω).real {z | sd Ω z.1 ≤ ((L:ℝ)^m)⁻¹} ≤ C / (L:ℝ)^m ∧
      (liouville Ω).real (exclusion Ω D m L) ≤ C * L / ((L:ℝ)^m)^2 := by
  obtain ⟨K,hK,he⟩ := collar_loss hΩ
  have ht : Tendsto (fun L : ℕ => ((L:ℝ)^m)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp ((tendsto_pow_atTop (by omega : m ≠ 0)).comp
      tendsto_natCast_atTop_atTop)
  let C := (K.toReal+1)*(13+2*D)
  have hk := ENNReal.toReal_nonneg (a := K)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [ht.eventually he,eventually_ge_atTop 1] with L h hL
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  have hl' : 0 < (L:ℝ) := by linarith
  let a := ((L:ℝ)^m)⁻¹
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hl)
  constructor
  · have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top hK ENNReal.ofReal_ne_top) h.1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le] at h'
    rw [div_eq_mul_inv]
    exact h'.trans (mul_le_mul_of_nonneg_right (by unfold C; nlinarith) ha.le)
  have h' := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top hK ENNReal.ofReal_ne_top)
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
    (h.2 (-6*L-D) (6*L+D)).2
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal ha.le,
    ENNReal.toReal_ofReal (show 0 ≤ 6*L+D+a-(-6*L-D) by linarith)] at h'
  refine h'.trans ?_
  rw [div_eq_mul_inv,← inv_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  calc
    K.toReal * (6*L+D+a-(-6*L-D)) ≤ (K.toReal+1) * ((13+2*D) * L) := by
      apply mul_le_mul (by linarith) (by nlinarith) (by linarith) (by positivity)
    _ = C * L := by unfold C; ring

theorem collar_seventh (hΩ : Domain Ω) (hD : 0 ≤ D) :
    ∃ C : ℝ, ∀ L : ℕ, 1 ≤ L →
      (liouville Ω).real (exclusion Ω D 4 L) ≤ C / (L:ℝ)^7 := by
  have : IsFiniteMeasure (liouville Ω) := finite_liouville hΩ.2.2.2.1
  obtain ⟨C,_,he⟩ := scaled_collar hΩ hD (by decide : 1 ≤ 4)
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  refine ⟨max C ((liouville Ω).real univ * (N:ℝ)^7),fun L hL => ?_⟩
  have hl : 0 < (L:ℝ) := by exact_mod_cast hL
  rw [le_div_iff₀ (by positivity)]
  rcases le_total N L with h|h
  · apply le_max_of_le_left
    apply (mul_le_mul_of_nonneg_right (hN L h).2 (by positivity : 0 ≤ (L:ℝ)^7)).trans
    apply le_of_eq
    field_simp
  · apply le_max_of_le_right
    exact mul_le_mul (measureReal_mono (subset_univ _)) (by gcongr) (by positivity)
      measureReal_nonneg

theorem collar_angular (hΩ : Domain Ω) (hD : 0 ≤ D) {s p : ℝ}
    (hs : 0 < s) (hp : 2 < p) (hp' : p < 3) :
    ∃ A : V d → ℝ, Integrable A (dx Ω) ∧ ∀ᵐ x ∂dx Ω, 1 ≤ A x ∧
      ∀ L : ℕ, 1 ≤ L → ∀ T : ℝ, s ≤ T →
        (directions d).real (goodDirections Ω (exclusion Ω D 4) L T x)ᶜ ≤
          A x * (T / L)^p := by
  obtain ⟨_,h⟩ := collar_seventh hΩ hD
  exact good_mass hΩ hs hp hp' h

def largeCollar (Ω : Set (V d)) (L : ℕ) :=
  {z : State d | sd Ω z.1 ≤ (L:ℝ)⁻¹} ∪ exclusion Ω 0 1 L

theorem largeCollar_loss (hΩ : Domain Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop,
      (liouville Ω).real (largeCollar Ω L) ≤ C / (L:ℝ) := by
  have : IsFiniteMeasure (liouville Ω) := finite_liouville hΩ.2.2.2.1
  obtain ⟨C,hC,he⟩ := scaled_collar hΩ (le_refl 0) (le_refl 1)
  refine ⟨C+C,by positivity,?_⟩
  filter_upwards [he,eventually_ge_atTop 1] with L h hL
  have hl : 0 < (L:ℝ) := by exact_mod_cast hL
  simp only [pow_one] at h
  refine (measureReal_union_le _ _).trans ((add_le_add h.1 h.2).trans_eq ?_)
  field_simp

end Weyl.Upgrade58
