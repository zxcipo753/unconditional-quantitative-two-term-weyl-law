module
public import TwoTermWeylLawLean.ClosedObservation
@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl
variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d}

/-- The upper side of each closed threshold has a gap, including when
the cutoff itself is an eigenfrequency of arbitrary multiplicity. -/
theorem below_right (hS : BasisFor Ω D σ S) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ s in 𝓝[>] t, below S .closed s = below S .closed t := by
  have h : ∀ᶠ s in 𝓝 t, ∀ i ∈ below S .closed (t+1) \ below S .closed t, s^2 < S.μ i := by
    apply (eventually_all_finite ((finite_below hS _ _).sdiff)).mpr
    intro i hi
    exact (continuousAt_id.pow 2).eventually (gt_mem_nhds (lt_of_not_ge hi.2))
  filter_upwards [self_mem_nhdsWithin,h.filter_mono nhdsWithin_le_nhds,
    (gt_mem_nhds (show t < t+1 by linarith)).filter_mono nhdsWithin_le_nhds] with s hs hh hu
  have hl : t < s := hs
  refine Subset.antisymm (fun i hi => ?_) (below_subset S _ _ ht hl)
  by_contra hn
  exact (hh i ⟨below_subset S .closed .closed (ht.trans hl) hu hi,hn⟩).not_ge hi

theorem count_right (hS : BasisFor Ω D σ S) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ s in 𝓝[>] t, count S.μ .closed 1 s = count S.μ .closed 1 t := by
  filter_upwards [below_right hS ht] with s hs
  simpa only [count,mul_one,pow_one,below] using congrArg (fun I : Set ℕ => (I.ncard : ℝ)) hs

theorem le_of_rational_right {f : ℝ → ℝ} {t b : ℝ} (hf : ContinuousWithinAt f (Ioi t) t)
    (h : ∀ᶠ s in 𝓝[>] t, s ∈ range ((↑) : ℚ → ℝ) → f s ≤ b) :
    f t ≤ b := by
  by_contra! hn
  have hm := h.and (hf.eventually (lt_mem_nhds hn))
  obtain ⟨a,ha,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hm
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (show t < a from ha)
  obtain ⟨hl,hu⟩ := hs (show (r:ℝ) ∈ Ioo t a from ⟨hr,hr'⟩)
  exact hu.not_ge (hl ⟨r,rfl⟩)

end Weyl
