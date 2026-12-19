module
public import TwoTermWeylLawLean.R9Tubes
public import TwoTermWeylLawLean.BorelWeight

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics Metric
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl.Tubes.Short

variable {d L : ℕ} {Ω : Set (V d)} {z : State d} {o : Orbit d} {β : ℝ}

def RegularReturn (Ω : Set (V d)) (z : State d) : Prop :=
  ∃ o, Regular Ω z o ∧ ∃ j : ℕ, 1 ≤ j ∧ j ≤ 8 ∧ ∃ s ∈ Ico (o.t j) (o.t (j+1)),
    o.atFlight j s = z.1 ∧ o.u j = z.2.val


theorem return_null (hΩ : Domain Ω) : liouville Ω {z | RegularReturn Ω z} = 0 := by
  have hi : {z | RegularReturn Ω z} ⊆
      ⋃ L : ℕ, ⋃ q ∈ Finset.Icc 1 8, nearSection Ω L 0 q := by
    rintro z ⟨o,ho,j,hj,h8,s,hs,hx,hv⟩
    have hp : 0 < s := ho.2.2.1.trans_le
      ((ho.mono.monotone (by exact_mod_cast hj : (1 : ℤ) ≤ j)).trans hs.1)
    obtain ⟨n,hn⟩ := exists_nat_gt s
    refine mem_iUnion.mpr ⟨n,mem_biUnion (Finset.mem_Icc.mpr ⟨hj,h8⟩) ?_⟩
    exact ⟨o,ho,s,hp,hn.le,hs,by simp [gap,hx,hv]⟩
  apply measure_mono_null hi
  exact measure_iUnion_null fun L => measure_iUnion_null fun q => measure_iUnion_null fun hq =>
    eight_null hΩ (Finset.mem_Icc.mp hq).1 (Finset.mem_Icc.mp hq).2 L

theorem gap_positive (hΩ : IsOpen Ω) (h : Regular Ω z o)
    (hn : ¬ RegularReturn Ω z) (j : ℕ) (hj : 1 ≤ j) (h8 : j ≤ 8)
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
  · exact hn ⟨o,h,j,hj,h8,s,⟨hs.1,hl⟩,hx,hv⟩

/-- Compactify each flight separately. The newly included right endpoint
lies on the wall, so it cannot create a spurious zero. -/
theorem W_eventually_zero (hΩ : IsOpen Ω) (hn : ¬ RegularReturn Ω z)
    {ε : ℝ → ℝ} (he : Tendsto ε atTop (𝓝 0)) (hL : L ≤ 8) : ∀ᶠ t : ℝ in atTop, W Ω L (ε t) z = 0 := by
  by_cases h : ∃ o, Regular Ω z o
  · obtain ⟨o,ho⟩ := h
    have ha : ∀ᶠ t : ℝ in atTop, ∀ j ∈ Set.Icc 1 L, ∀ s ∈ Icc (o.t j) (o.t (j+1)),
        ε t < gap o z j s := by
      rw [(Set.finite_Icc 1 L).eventually_all]
      intro j hj
      have hc : Continuous (gap o z j) := by unfold gap Orbit.atFlight; fun_prop
      obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMinOn
        (Set.nonempty_Icc.mpr (ho.mono (show (j : ℤ) < j+1 by omega)).le) hc.continuousOn
      filter_upwards [he.eventually_lt_const
        (gap_positive hΩ ho hn j hj.1 (hj.2.trans hL) s hs)] with t ht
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


/-- Any vanishing tolerance, without derivative majorants or any assumption on longer cycles. -/
theorem weight_limit (hΩ : Domain Ω) {ε : ℝ → ℝ} (he : Tendsto ε atTop (𝓝 0))
    (hL : L ≤ 8) :
    Tendsto (fun t => ∫ z, W Ω L (ε t) z ∂liouville Ω) atTop (𝓝 0) := by
  have hn := return_null hΩ
  have : IsFiniteMeasure (liouville Ω) := finite_liouville hΩ.2.2.2.1
  have hne : ∀ᵐ z ∂liouville Ω, ¬ RegularReturn Ω z := by simpa only [ae_iff,not_not] using hn
  have hlim : ∀ᵐ z ∂liouville Ω, Tendsto (fun t : ℝ => W Ω L (ε t) z) atTop (𝓝 0) := by
    filter_upwards [hne] with z hz
    exact tendsto_const_nhds.congr' ((W_eventually_zero hΩ.2.2.1 hz he hL).mono fun _ he => he.symm)
  have hmeas : ∀ᶠ t : ℝ in atTop,
      AEStronglyMeasurable (W Ω L (ε t)) (liouville Ω) := by
    exact Eventually.of_forall fun _ => (measurable_W hΩ.2.2.1 _ _).aestronglyMeasurable
  have hbound : ∀ᶠ t : ℝ in atTop, ∀ᵐ z ∂liouville Ω, ‖W Ω L (ε t) z‖ ≤ 1 :=
    Eventually.of_forall fun _ => Eventually.of_forall fun _ => by
      rw [Real.norm_eq_abs,abs_of_nonneg W_nonneg]
      exact W_le_one
  simpa only [integral_zero] using
    (tendsto_integral_filter_of_dominated_convergence (μ := liouville Ω)
      (f := fun _ => (0 : ℝ)) (fun _ => 1) hmeas hbound (integrable_const _) hlim)

end Weyl.Tubes.Short
