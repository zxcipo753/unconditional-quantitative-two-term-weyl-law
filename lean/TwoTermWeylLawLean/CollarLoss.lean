module

public import TwoTermWeylLawLean.VisitBorel

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Collar

variable {d : ℕ} {Ω : Set (V d)}

/-- Uniform loss estimates from the collar argument. A and B may
depend on a and the orbit may miss the wall throughout the visit. -/
theorem collar_loss (hΩ : Domain Ω) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ᶠ a : ℝ in 𝓝[>] 0,
      liouville Ω {z | sd Ω z.1 ≤ a} ≤ K * ENNReal.ofReal a ∧
      ∀ A B : ℝ, MeasurableSet (visits Ω A B a) ∧
        liouville Ω (visits Ω A B a) ≤
          K * ENNReal.ofReal (B+a-A) * (ENNReal.ofReal a)^2 := by
  obtain ⟨r,C,M,h⟩ := uniform hΩ
  obtain ⟨F,hF,hv⟩ := thin_volume hΩ h
  let I := M * directions d univ
  let J := F * ENNReal.ofReal (2+C) * ENNReal.ofReal (1+C)
  have : IsFiniteMeasure (directions d) := by unfold directions; infer_instance
  have hi : I ≠ ⊤ := ENNReal.mul_ne_top h.finite (measure_ne_top _ _)
  have hj : J ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top hF ENNReal.ofReal_ne_top)
    ENNReal.ofReal_ne_top
  refine ⟨I+J,ENNReal.add_ne_top.mpr ⟨hi,hj⟩,?_⟩
  have ht : Tendsto (fun a : ℝ => a^2 + a) (𝓝[>] 0) (𝓝 0) :=
    by
      have hh : ContinuousWithinAt (fun a : ℝ => a^2+a) (Ioi 0) 0 := by fun_prop
      simpa using hh.tendsto
  have hu : Tendsto (fun a : ℝ => (2+C)*a^2) (𝓝[>] 0) (𝓝 0) := by
    have hh : ContinuousWithinAt (fun a : ℝ => (2+C)*a^2) (Ioi 0) 0 := by fun_prop
    simpa using hh.tendsto
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds h.radius),
    hu.eventually (gt_mem_nhds h.radius)] with a ha hh hk
  change 0 < a at ha
  change a^2 + a < r at hh
  change (2+C)*a^2 < r at hk
  have hc := h.positive
  refine ⟨(initial_loss h ha.le (by nlinarith)).trans
    (mul_le_mul_left (show I ≤ I+J by simp) _),?_⟩
  intro A B
  refine ⟨visits_measurable hΩ.2.2.1 h (by linarith) A B,?_⟩
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_ne_zero_iff.mpr ha)
    ENNReal.ofReal_ne_top).mp
  refine (visits_le hΩ h A B ha.le hh.le).trans ?_
  have hc' := hv ((2+C)*a^2) ((1+C)*a) (by positivity) hk.le (by positivity)
  refine (mul_le_mul_left hc' _).trans ?_
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2+C),ENNReal.ofReal_mul
    (by positivity : 0 ≤ 1+C),ENNReal.ofReal_pow ha.le]
  have he := mul_le_mul_right (mul_le_mul_left (mul_le_mul_left
    (show J ≤ I+J by simp) (ENNReal.ofReal (B+a-A))) ((ENNReal.ofReal a)^2)) (ENNReal.ofReal a)
  exact le_trans (le_of_eq (by unfold J; ac_rfl)) he

end Collar
end Weyl
