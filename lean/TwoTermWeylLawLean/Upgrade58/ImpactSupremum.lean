module

public import TwoTermWeylLawLean.Upgrade58.ImpactMoment

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Real
open scoped RealInnerProductSpace ENNReal Topology

namespace Weyl.Upgrade58
open Impact

variable {d : ℕ} {Ω : Set (V d)} {G : MvPolynomial (Fin d) ℝ}

/-- For n ≥ 1 the largest normalized count with n hits occurs exactly at
the n-th hit. The maximum with zero also handles the artificial index 0. -/
def forwardSup (Ω : Set (V d)) (z : State d) : ℝ≥0∞ :=
  ⨆ o : Orbit d, ⨆ _ : Regular Ω z o, ⨆ n : ℕ,
    ENNReal.ofReal ((n:ℝ) / (max 0 (o.t n) + 1))

def impactSup (Ω : Set (V d)) (z : State d) : ℝ≥0∞ :=
  forwardSup Ω z ⊔ forwardSup Ω (reverse z)

theorem forward_measurable (ho : IsOpen Ω) : Measurable (forwardSup Ω) := by
  apply measurable_of_Ioi
  intro r
  let E := {p : BorelFlight.Data d | ∃ n : ℕ,
    r < ENNReal.ofReal ((n:ℝ) / (max 0 ((BorelFlight.read p).t n) + 1))}
  have hm : MeasurableSet E := by
    unfold E
    rw [Set.ofPred_exists]
    apply MeasurableSet.iUnion
    intro n
    exact measurableSet_lt measurable_const
      (measurable_const.div ((measurable_const.max (BorelFlight.time_cont n).measurable).add
        measurable_const)).ennreal_ofReal
  convert BorelFlight.project_regular ho hm using 1
  ext z
  simp only [mem_preimage,mem_Ioi,forwardSup,lt_iSup_iff,E,mem_ofPred_eq,
    BorelFlight.read,exists_prop]

theorem impact_measurable (ho : IsOpen Ω) : Measurable (impactSup Ω) :=
  (forward_measurable ho).sup ((forward_measurable ho).comp (reverse_preserving Ω).measurable)

theorem impact_upper {z : State d} {b : ℝ≥0∞} :
    impactSup Ω z ≤ b ↔ ∀ w, w = z ∨ w = reverse z → ∀ o, Regular Ω w o →
      ∀ T : ℝ, 0 ≤ T → ∀ n : ℕ, o.t n ≤ T → ENNReal.ofReal ((n:ℝ)/(T+1)) ≤ b := by
  have h (w : State d) : forwardSup Ω w ≤ b ↔ ∀ o, Regular Ω w o →
      ∀ T : ℝ, 0 ≤ T → ∀ n : ℕ, o.t n ≤ T → ENNReal.ofReal ((n:ℝ)/(T+1)) ≤ b := by
    simp only [forwardSup,iSup_le_iff]
    constructor
    · intro he o ho T ht n hn
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) (he o ho n)
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (add_le_add_left (max_le ht hn) _)
    · exact fun he o ho n => he o ho _ (le_max_left _ _) n (le_max_right _ _)
  rw [impactSup,sup_le_iff,h,h]
  constructor
  · rintro ⟨h₁,h₂⟩ w (rfl|rfl)
    · exact h₁
    · exact h₂
  · exact fun he => ⟨he _ (Or.inl rfl),he _ (Or.inr rfl)⟩

/-- The same maximal function works for the entire subcritical range.
Infinite values have not been discarded by taking a real supremum. -/
theorem impact_Lp (hΩ : Domain Ω) {p : ℝ} (hp : 0 < p) (hp' : p < 3) :
    (∀ᵐ z ∂liouville Ω, impactSup Ω z ≠ ⊤) ∧
      MemLp (fun z => (impactSup Ω z).toReal) (ENNReal.ofReal p) (liouville Ω) := by
  have : IsFiniteMeasure (liouville Ω) := finite_liouville hΩ.2.2.2.1
  obtain ⟨q,hq,hq'⟩ := exists_between (max_lt (by norm_num : (2:ℝ) < 3) hp')
  obtain ⟨hq2,hpq⟩ := max_lt_iff.mp hq
  have hq0 := hp.trans hpq
  obtain ⟨G,_,hi,hn,h⟩ := impact_moment hΩ hq2 hq'
  have hb : ∀ᵐ z ∂liouville Ω, impactSup Ω z ≤ ENNReal.ofReal (G z ^ q⁻¹) := by
    filter_upwards [h] with z hz
    apply impact_upper.mpr
    intro w hw o ho T ht n hn'
    exact ENNReal.ofReal_le_ofReal ((Real.le_rpow_inv_iff_of_pos (by positivity)
      (hn z) hq0).mpr (hz w hw o ho T ht n hn'))
  have hm := (impact_measurable hΩ.2.2.1).ennreal_toReal.aestronglyMeasurable
    (μ := liouville Ω)
  refine ⟨hb.mono fun _ he => ne_of_lt (he.trans_lt ENNReal.ofReal_lt_top),?_⟩
  rw [← integrable_norm_rpow_iff hm (by simp [hp]) ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hp.le]
  apply integrable_norm_rpow_of_le hm hp.le hq0.le hpq.le
  refine hi.mono' (((impact_measurable hΩ.2.2.1).ennreal_toReal.norm.pow measurable_const).aestronglyMeasurable) ?_
  filter_upwards [hb] with z hz
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖(impactSup Ω z).toReal‖ ^ q),
    Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact (Real.le_rpow_inv_iff_of_pos ENNReal.toReal_nonneg (hn z) hq0).mp
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hz).trans_eq
      (ENNReal.toReal_ofReal (Real.rpow_nonneg (hn z) _)))

end Weyl.Upgrade58
