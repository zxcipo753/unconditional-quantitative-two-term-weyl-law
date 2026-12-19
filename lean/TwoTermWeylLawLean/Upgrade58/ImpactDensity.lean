module

public import TwoTermWeylLawLean.Upgrade58.ImpactMaximal

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace Weyl.Upgrade58
open Impact Charge Collar

variable {d : ℕ} {Ω : Set (V d)} {r C c b : ℝ} {M : ℝ≥0∞}

/-- Extra weight at grazing incidence. The cubic volume estimate for each
region still leaves a summable geometric factor of b/8. -/
def grazing (Ω : Set (V d)) (r C c b : ℝ) (z : State d) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal ((b/4:ℝ)^n) *
    (region Ω r C (width n)).indicator (fun _ => ENNReal.ofReal (scaleCost c n)) z

theorem grazing_measurable (Ω : Set (V d)) (r C c b : ℝ) : Measurable (grazing Ω r C c b) :=
  Measurable.tsum fun n => measurable_const.mul
    (measurable_const.indicator (region_measurable Ω r C (width n)))

theorem grazing_integral (hΩ : Domain Ω) (hb : Bounds Ω r C M) (hc : 0 < c)
    (hb₀ : 4 ≤ b) (hb₁ : b < 8) :
    (∫⁻ z, grazing Ω r C c b z ∂liouville Ω) ≠ ⊤ := by
  have hbpos : 0 < b := by linarith
  have hh (k : ℕ) : Summable (fun n : ℕ => (n:ℝ)^k * (b/8:ℝ)^n) :=
    summable_pow_mul_geometric_of_norm_lt_one k (by rw [Real.norm_of_nonneg (by positivity)]; linarith)
  have hs : Summable (fun n => (b/4:ℝ)^n * summand c n) := by
    refine (((hh 2).add (((hh 1).mul_left 4).add ((hh 0).mul_left 4))).mul_left
      ((2/c)^2)).congr ?_
    intro n
    unfold summand width
    rw [show (b/8:ℝ) = (b/4) * 2⁻¹ by ring,mul_pow]
    ring
  have hf : (∑' n, ENNReal.ofReal ((b/4:ℝ)^n * summand c n)) ≠ ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by unfold summand width; positivity) hs]
    exact ENNReal.ofReal_ne_top
  obtain ⟨K,hK,h⟩ := region_bound hΩ hb
  unfold grazing
  have hm (n : ℕ) : Measurable (fun z => ENNReal.ofReal ((b/4)^n) *
      (region Ω r C (width n)).indicator (fun _ => ENNReal.ofReal (scaleCost c n)) z) :=
    measurable_const.mul (measurable_const.indicator (region_measurable _ _ _ _))
  rw [lintegral_tsum (fun n => (hm n).aemeasurable)]
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hK hf) ?_
  rw [← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro n
  dsimp only
  rw [lintegral_const_mul _ (measurable_const.indicator (region_measurable _ _ _ _)),
    lintegral_indicator_const (region_measurable _ _ _ _)]
  obtain ⟨hp,hl⟩ := width_range n
  refine (mul_le_mul_right (mul_le_mul_right (h _ hp.le hl) _) _).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity),← scale_integral hc,ENNReal.ofReal_mul
    (by unfold scaleCost; positivity)]
  ac_rfl

theorem scale_mono (hc : 0 < c) {n k : ℕ} (hn : n ≤ k) :
    scaleCost c n ≤ scaleCost c k := by
  unfold scaleCost width
  gcongr (2 * ((?_ : ℝ) + 2) / (c * ?_)) ^ 2
  · exact_mod_cast hn
  exact pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num) hn

theorem density_split (hc : 0 < c) (hb₀ : 4 ≤ b) (k : ℕ) (z : State d) :
    density Ω r C c z ≤ ENNReal.ofReal ((k:ℝ) * scaleCost c k) +
      ENNReal.ofReal ((4/b:ℝ)^k) * grazing Ω r C c b z := by
  have hbpos : 0 < b := by linarith
  have h : ENNReal.ofReal ((k:ℝ) * scaleCost c k) =
      ∑' n : ℕ, if n < k then ENNReal.ofReal (scaleCost c k) else 0 := by
    rw [tsum_eq_sum (s := Finset.range k)]
    · rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]
      symm
      refine Eq.trans (Finset.sum_congr rfl (g := fun _ => ENNReal.ofReal (scaleCost c k))
        fun i hi => ite_eq_left (Finset.mem_range.mp hi)) ?_
      simp
    · intro i hi
      simp [mt Finset.mem_range.mpr hi]
  unfold density grazing
  rw [h,← ENNReal.tsum_mul_left,← tsum_add]
  apply tsum_le_tsum
  intro n
  dsimp only
  by_cases hn : n < k
  · apply le_add_right
    rw [ite_eq_left hn]
    exact (indicator_le_self _ _ z).trans (ENNReal.ofReal_le_ofReal (scale_mono hc hn.le))
  apply le_add_left
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
  refine le_mul_of_one_le_left (by simp) ?_
  have hp := pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ b/4) (le_of_not_gt hn)
  have ht := mul_le_mul_of_nonneg_left hp (show 0 ≤ (4/b:ℝ)^k by positivity)
  rw [← mul_pow,show (4/b:ℝ)*(b/4) = 1 by field_simp,one_pow] at ht
  simpa using ENNReal.ofReal_le_ofReal ht

theorem bill_split (hΩ : Domain Ω) (hc : 0 < c) (hb₀ : 4 ≤ b) (k : ℕ) (z : State d) {T : ℝ}
    (ht : 0 ≤ T)
    (hg : bill Ω (grazing Ω r C c b) T z ≤ ENNReal.ofReal (2 * b^k * (T+1))) :
    bill Ω (density Ω r C c) T z ≤
      ENNReal.ofReal (((k:ℝ) * scaleCost c k + 2 * 4 ^ k) * (T+1)) := by
  have hbpos : 0 < b := by linarith
  have hmeas : Measurable (fun t => grazing Ω r C c b (flow Ω t z)) :=
    (grazing_measurable Ω r C c b).comp
      ((flow_joint hΩ.2.2.1).comp (measurable_const.prodMk measurable_id))
  refine (lintegral_mono (fun t => density_split hc hb₀ k (flow Ω t z))).trans ?_
  rw [lintegral_add_left measurable_const,lintegral_const,Measure.restrict_apply_univ,
    Real.volume_Ico,sub_zero,lintegral_const_mul _ hmeas]
  refine (add_le_add le_rfl (mul_le_mul_right hg _)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by unfold scaleCost; positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by unfold scaleCost; positivity) (by positivity)]
  congr 1
  rw [show (4:ℝ)^k = (4/b)^k * b^k by rw [← mul_pow,div_mul_cancel₀ _ hbpos.ne']]
  ring

end Weyl.Upgrade58
