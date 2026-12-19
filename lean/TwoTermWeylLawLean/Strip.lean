module

public import TwoTermWeylLawLean.Occupation

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Collar

open scoped Pointwise

variable {d : ℕ} {S K : Set (V d)} {e : V d} {D : ℝ}

theorem time_slice {A : Set ℝ} (h : ∀ s ∈ A, ∀ t ∈ A, |t-s| ≤ D) :
    volume A ≤ ENNReal.ofReal (2*D) := by
  rcases A.eq_empty_or_nonempty with rfl|⟨s,hs⟩
  · simp
  have hsub : A ⊆ Icc (s-D) (s+D) := by
    intro t ht
    obtain ⟨hl,hr⟩ := abs_le.mp (h s hs t ht)
    exact ⟨by linarith,by linarith⟩
  exact (measure_mono hsub).trans_eq (by rw [Real.volume_Icc]; ring_nf)

/-- Average over translations in a fixed unit direction. A bound on
the diameter of every slice suffices, without a choice of coordinates. -/
theorem strip_volume (hs : MeasurableSet S) (hk : IsCompact K) (hsk : S ⊆ K)
    (he : ‖e‖ = 1) (h : ∀ x : V d, ∀ s t : ℝ, x+s • e ∈ S → x+t • e ∈ S → |t-s| ≤ D) :
    volume S ≤ ENNReal.ofReal (2*D) * volume (K + closedBall 0 1) := by
  let A := {p : V d × ℝ | p.1 + p.2 • e ∈ S}
  let B := K + closedBall (0 : V d) 1
  let J := Icc (0 : ℝ) 1
  have hm : MeasurableSet A := (show Continuous (fun p : V d × ℝ => p.1 + p.2 • e)
    by fun_prop).measurable hs
  have hb : MeasurableSet B := (hk.add (isCompact_closedBall _ _)).measurableSet
  have hf (t : ℝ) : volume ((fun x => (x,t)) ⁻¹' A) = volume S :=
    measure_preimage_add_right volume (t • e) S
  have heq : (volume.prod (volume.restrict J)) A = volume S := by
    rw [Measure.prod_apply_symm hm,lintegral_congr hf,lintegral_const,
      Measure.restrict_apply_univ,show volume J = 1 by simp [J,Real.volume_Icc],mul_one]
  rw [← heq,Measure.prod_apply hm]
  refine le_trans (b := ∫⁻ x, B.indicator (fun _ => ENNReal.ofReal (2*D)) x ∂volume)
    (lintegral_mono ?_) ?_
  · intro x
    dsimp only
    rw [Measure.restrict_apply' (show MeasurableSet J from measurableSet_Icc)]
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
      exact time_slice fun s hs t ht => h x s t hs.1 ht.1
    · rw [indicator_of_notMem hx]
      suffices H : Prod.mk x ⁻¹' A ∩ J = ∅ by rw [H,measure_empty]
      apply eq_empty_iff_forall_notMem.mpr
      rintro t ⟨ht,ht₁,ht₂⟩
      refine hx ⟨x+t • e,hsk ht,-(t • e),?_,by abel_nf⟩
      simpa [mem_closedBall_zero_iff,norm_smul,he,abs_of_nonneg ht₁] using ht₂
  · rw [lintegral_indicator hb,lintegral_const,Measure.restrict_apply_univ]

end Collar
end Weyl
