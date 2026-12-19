module

public import TwoTermWeylLawLean.Weight
public import TwoTermWeylLawLean.Flights

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics Metric
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl

variable {d L : ℕ} {Ω : Set (V d)} {z : State d} {o : Orbit d} {β : ℝ}

def RegularReturn (Ω : Set (V d)) (z : State d) : Prop :=
  ∃ o, Regular Ω z o ∧ ∃ j : ℕ, 1 ≤ j ∧ ∃ s ∈ Ico (o.t j) (o.t (j+1)),
    o.atFlight j s = z.1 ∧ o.u j = z.2.val

def gap (o : Orbit d) (z : State d) (j : ℕ) (s : ℝ) : ℝ :=
  ‖o.atFlight j s - z.1‖ + ‖o.u j - z.2.val‖

theorem gap_positive (hΩ : IsOpen Ω) (h : Regular Ω z o)
    (hn : ¬ RegularReturn Ω z) (j : ℕ) (hj : 1 ≤ j)
    (s : ℝ) (hs : s ∈ Icc (o.t j) (o.t (j+1))) : 0 < gap o z j s := by
  unfold gap
  by_contra! hle
  have hx : o.atFlight j s = z.1 := sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (by linarith [norm_nonneg (o.u j - z.2.val)]) (norm_nonneg _)))
  have hv : o.u j = z.2.val := sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (by linarith [norm_nonneg (o.atFlight j s - z.1)]) (norm_nonneg _)))
  rcases hs.2.eq_or_lt with he | hl
  · rw [he,h.endpt] at hx
    exact h.outside hΩ _ (hx.symm ▸ h.1)
  · exact hn ⟨o,h,j,hj,s,⟨hs.1,hl⟩,hx,hv⟩

/-- Compactify each flight separately. The newly included right endpoint
lies on the wall, so it cannot create a spurious zero. -/
theorem W_eventually_zero (hΩ : IsOpen Ω) (hn : ¬ RegularReturn Ω z)
    (hβ : 0 < β) (L : ℕ) : ∀ᶠ t : ℝ in atTop, W Ω L (t ^ (-β)) z = 0 := by
  by_cases h : ∃ o, Regular Ω z o
  · obtain ⟨o,ho⟩ := h
    have ha : ∀ᶠ t : ℝ in atTop, ∀ j ∈ Set.Icc 1 L, ∀ s ∈ Icc (o.t j) (o.t (j+1)),
        t ^ (-β) < gap o z j s := by
      rw [(Set.finite_Icc 1 L).eventually_all]
      intro j hj
      have hc : Continuous (gap o z j) := by unfold gap Orbit.atFlight; fun_prop
      obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMinOn
        (Set.nonempty_Icc.mpr (ho.mono (show (j : ℤ) < j+1 by omega)).le) hc.continuousOn
      filter_upwards [(tendsto_rpow_neg_atTop hβ).eventually_lt_const
        (gap_positive hΩ ho hn j hj.1 s hs)] with t ht
      exact fun _ hr => ht.trans_le (hm hr)
    filter_upwards [ha] with t ht
    apply W_eq_zero_iff.mpr
    rintro ⟨s,_,_,p,hp,j,hj,hjL,h₁,h₂,h₃⟩
    obtain ⟨hf,hu,he,_⟩ := hp.forward ho hΩ j
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    have hh := (hp.forward ho hΩ k).2.2.1
    rw [Nat.cast_succ,hh] at h₁
    rw [he] at h₂
    rw [hf,hu] at h₃
    exact (ht (k+1) ⟨hj,hjL⟩ s ⟨h₁,h₂.le⟩).not_ge h₃
  · exact Eventually.of_forall fun _ => exceptional_weight h

theorem finite_liouville (hΩ : Bornology.IsBounded Ω) :
    IsFiniteMeasure (liouville Ω) := by
  have : IsFiniteMeasure (dx Ω) := isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  have : IsFiniteMeasure (directions d) := by unfold directions; infer_instance
  unfold liouville
  infer_instance

theorem integrated_weight_zero (hΩ : Domain Ω)
    (hn : liouville Ω {z | RegularReturn Ω z} = 0)
    (hm : ∀ L : ℕ, ∀ ε : ℝ, 0 < ε → Measurable (W Ω L ε))
    (hβ : 0 < β) (L : ℕ) :
    Tendsto (fun t : ℝ => ∫ z, W Ω L (t ^ (-β)) z ∂liouville Ω) atTop (𝓝 0) := by
  have : IsFiniteMeasure (liouville Ω) := finite_liouville hΩ.2.2.2.1
  have hne : ∀ᵐ z ∂liouville Ω, ¬ RegularReturn Ω z := by simpa only [ae_iff,not_not] using hn
  have hlim : ∀ᵐ z ∂liouville Ω, Tendsto (fun t : ℝ => W Ω L (t ^ (-β)) z) atTop (𝓝 0) := by
    filter_upwards [hne] with z hz
    exact tendsto_const_nhds.congr' ((W_eventually_zero hΩ.2.2.1 hz hβ L).mono fun _ he => he.symm)
  have hmeas : ∀ᶠ t : ℝ in atTop,
      AEStronglyMeasurable (W Ω L (t ^ (-β))) (liouville Ω) := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact (hm _ _ (Real.rpow_pos_of_pos ht _)).aestronglyMeasurable
  have hbound : ∀ᶠ t : ℝ in atTop, ∀ᵐ z ∂liouville Ω, ‖W Ω L (t ^ (-β)) z‖ ≤ 1 :=
    Eventually.of_forall fun _ => Eventually.of_forall fun _ => by
      rw [Real.norm_eq_abs,abs_of_nonneg W_nonneg]
      exact W_le_one
  simpa only [integral_zero] using
    (tendsto_integral_filter_of_dominated_convergence (μ := liouville Ω)
      (f := fun _ => (0 : ℝ)) (fun _ => 1) hmeas hbound (integrable_const _) hlim)

theorem dynamic_to_littleO (hΩ : Domain Ω)
    (hn : liouville Ω {z | RegularReturn Ω z} = 0)
    (hm : ∀ L : ℕ, ∀ ε : ℝ, 0 < ε → Measurable (W Ω L ε))
    (hβ : 0 < β) {R : ℝ → ℝ} (hR : InfimumBound d R (dynamicCost Ω β)) :
    R =o[atTop] (fun t : ℝ => t ^ (d-1)) := by
  obtain ⟨C,hC,hc⟩ := hR
  apply isLittleO_iff.mpr
  intro ε hε
  obtain ⟨L,hL⟩ := exists_nat_gt (max (1 : ℝ) (2 * C / ε))
  obtain ⟨hl,hr⟩ := max_lt_iff.mp hL
  have hpos : 0 < (L : ℝ) := by linarith
  have hcost : 1 / (L : ℝ) < ε / (2*C) := by
    rw [div_lt_div_iff₀ hpos (by positivity)]
    linarith [(div_lt_iff₀ hε).mp hr]
  have hlim := integrated_weight_zero hΩ hn hm hβ L
  filter_upwards [hc, Real.tendsto_log_atTop.eventually (eventually_ge_atTop (L : ℝ)),
    hlim.eventually_lt_const (show 0 < ε / (2*C) by positivity),
    eventually_gt_atTop 0] with t ht hlog hi htp
  have hb : BddBelow (dynamicCost Ω β t '' admissibleTimes t) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨k,_,rfl⟩
    exact add_nonneg (by positivity) (integral_nonneg fun _ => W_nonneg)
  have had : L ∈ admissibleTimes t :=
    ⟨by have : 1 < L := by exact_mod_cast hl
        omega, hlog⟩
  have hle := ht.trans (mul_le_mul_of_nonneg_left
    (csInf_le hb (mem_image_of_mem _ had)) hC.le)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos htp _)]
  apply (div_le_iff₀ (pow_pos htp _)).mp
  apply hle.trans
  unfold dynamicCost
  have hh := add_lt_add hcost hi
  calc
    _ ≤ C * (ε / (2*C) + ε / (2*C)) := mul_le_mul_of_nonneg_left hh.le hC.le
    _ = ε := by field_simp; ring

end Weyl

