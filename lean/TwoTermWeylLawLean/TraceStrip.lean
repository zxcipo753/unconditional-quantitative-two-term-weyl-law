module

public import TwoTermWeylLawLean.TraceChart

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal NNReal

namespace Weyl.Boundary

variable {n : ℕ} {Ω K : Set (V (n+1))} {i : Fin (n+1)}

theorem plane_area (i : Fin (n+1)) (hk : IsCompact K) (hs : K ⊆ frontier Ω) :
    ∃ C : ℝ, 0 < C ∧ volume.restrict (proj i '' K) ≤
      ENNReal.ofReal C • Measure.map (proj i) ((area Ω).restrict K) := by
  let a := omega n / 2^n
  have ha : 0 < a := div_pos (div_pos (by positivity)
    (Real.Gamma_pos_of_pos (by positivity))) (by positivity)
  have hl : LipschitzWith 1 (proj i) := by
    apply LipschitzWith.of_dist_le_mul
    intro x z
    rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm,← map_sub]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j =>
      PiLp.norm_apply_le (x-z) (i.succAbove j)
  refine ⟨a⁻¹,by positivity,Measure.le_iff.mpr fun S hm => ?_⟩
  rw [smul_apply,smul_eq_mul,Measure.map_apply (proj i).continuous.measurable hm,
    Measure.restrict_apply hm,Measure.restrict_apply ((proj i).continuous.measurable hm)]
  let T := proj i ⁻¹' S ∩ K
  have ht : T ⊆ frontier Ω := inter_subset_right.trans hs
  have he : S ∩ proj i '' K = proj i '' T := by
    ext x
    constructor
    · rintro ⟨hx,y,hy,rfl⟩
      exact ⟨y,⟨hx,hy⟩,rfl⟩
    · rintro ⟨y,⟨hy,hk⟩,rfl⟩
      exact ⟨hy,y,hk,rfl⟩
  have hh := hl.hausdorffMeasure_image_le (d := (n:ℝ)) (by positivity) T
  have he' : (Measure.hausdorffMeasure (n:ℝ) : Measure (Plane n)) = volume := by
    simpa using hausdorffMeasure_pi_real (ι := Fin n)
  rw [he',ENNReal.coe_one,ENNReal.one_rpow,one_mul] at hh
  rw [he,area,smul_apply,smul_eq_mul,Measure.restrict_apply
    (((proj i).continuous.measurable hm).inter hk.measurableSet),
    inter_eq_self_of_subset_left ht,← mul_assoc,Nat.add_sub_cancel,← ENNReal.ofReal_mul
      (by positivity : 0 ≤ a⁻¹)]
  simpa only [show a⁻¹ * (omega n / 2 ^ n) = 1 from inv_mul_cancel₀ ha.ne',
    ENNReal.ofReal_one,one_mul] using hh

def strip (i : Fin (n+1)) (K : Set (V (n+1))) (H : Plane n → ℝ) (r : ℝ) :=
  {x : V (n+1) | proj i x ∈ proj i '' K ∧ |x i - H (proj i x)| ≤ 2*r}

theorem strip_meas (i : Fin (n+1)) (hk : IsCompact K) {H : Plane n → ℝ} (hH : Continuous H)
    (r : ℝ) : MeasurableSet (strip i K H r) :=
  ((hk.image (proj i).continuous).measurableSet.preimage (proj i).continuous.measurable).inter
    (isClosed_le (show Continuous fun x : V (n+1) => |x i - H (proj i x)| by fun_prop)
      (continuous_const (y := 2*r))).measurableSet

theorem strip_proj (Ω : Set (V (n+1))) (i : Fin (n+1)) (hk : IsCompact K)
    {H : Plane n → ℝ} (hH : Continuous H) (r : ℝ) :
    Measure.map (proj i) ((dx Ω).restrict (strip i K H r)) ≤
      ENNReal.ofReal (4*r) • volume.restrict (proj i '' K) := by
  have hp : MeasurePreserving (fun x : V (n+1) => (x i,proj i x)) volume
      ((volume : Measure ℝ).prod (volume : Measure (Plane n))) :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).comp
      (PiLp.volume_preserving_ofLp (Fin (n+1)))
  apply Measure.le_iff.mpr
  intro S hm
  let B := S ∩ proj i '' K
  have hb : MeasurableSet B := hm.inter (hk.image (proj i).continuous).measurableSet
  let U := {p : ℝ × Plane n | p.2 ∈ B ∧ |p.1 - H p.2| ≤ 2*r}
  have hu : MeasurableSet U := (hb.preimage measurable_snd).inter
    (isClosed_le (show Continuous fun p : ℝ × Plane n => |p.1 - H p.2| by fun_prop)
      (continuous_const (y := 2*r))).measurableSet
  rw [Measure.map_apply (proj i).continuous.measurable hm,
    Measure.restrict_apply ((proj i).continuous.measurable hm),
    smul_apply,smul_eq_mul,Measure.restrict_apply hm]
  refine (Measure.restrict_le_self (μ := volume) (s := Ω) _).trans ?_
  have he : proj i ⁻¹' S ∩ strip i K H r =
      (fun x : V (n+1) => (x i,proj i x)) ⁻¹' U := by
    ext x
    simp only [strip,U,B,mem_preimage,mem_inter_iff,mem_ofPred_eq,and_assoc]
  rw [he,hp.measure_preimage hu.nullMeasurableSet,Measure.prod_apply_symm hu]
  refine le_trans (b := ∫⁻ z, B.indicator (fun _ => ENNReal.ofReal (4*r)) z)
    (lintegral_mono ?_) (lintegral_indicator_const hb _).le
  intro z
  dsimp only
  by_cases hz : z ∈ B
  · rw [indicator_of_mem hz]
    refine (measure_mono (t := Icc (H z - 2*r) (H z + 2*r)) ?_).trans_eq ?_
    · intro t ht
      have hh : |t - H z| ≤ 2*r := ht.2
      exact ⟨by linarith [(abs_le.mp hh).1],by linarith [(abs_le.mp hh).2]⟩
    · rw [Real.volume_Icc]; ring_nf
  · rw [indicator_of_notMem hz]
    simp [U,hz]

theorem strip_sq (hΩ : Domain Ω) (i : Fin (n+1)) (hk : IsCompact K)
    (hs : K ⊆ frontier Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : Plane n → ℝ, Continuous H → ∀ r : ℝ, 0 < r →
      ∀ g : Plane n → ℂ, Continuous g →
        (∫ x in strip i K H r, ‖g (proj i x)‖ ^ 2 ∂dx Ω) ≤
          C * r * ∫ y in K, ‖g (proj i y)‖ ^ 2 ∂area Ω := by
  have := area_finite hΩ
  obtain ⟨C,hC,he⟩ := plane_area i hk hs
  refine ⟨4*C,by positivity,fun H hH r hr g hg => ?_⟩
  let μ := (area Ω).restrict K
  let f := fun z => ‖g z‖ ^ 2
  have hf : Continuous f := hg.norm.pow 2
  have hi : Integrable f (μ.map (proj i)) := by
    rw [integrable_map_measure hf.aestronglyMeasurable
      (proj i).continuous.measurable.aemeasurable]
    exact (hf.comp (proj i).continuous).continuousOn.integrableOn_compact hk
  have hm : Measure.map (proj i) ((dx Ω).restrict (strip i K H r)) ≤
      ENNReal.ofReal (4*C*r) • μ.map (proj i) := by
    refine (strip_proj Ω i hk hH r).trans ?_
    rw [show 4*C*r = 4*r*C by ring,ENNReal.ofReal_mul (show 0 ≤ 4*r by positivity),← smul_smul]
    exact fun S => mul_le_mul_right (he S) _
  have hh := integral_mono_measure hm (Eventually.of_forall fun z => sq_nonneg (‖g z‖))
    (hi.smul_measure ENNReal.ofReal_ne_top)
  rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,
    integral_map (proj i).continuous.measurable.aemeasurable hf.aestronglyMeasurable,
    integral_map (proj i).continuous.measurable.aemeasurable hf.aestronglyMeasurable] at hh
  exact hh

end Weyl.Boundary
