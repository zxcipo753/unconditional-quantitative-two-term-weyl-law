module

public import TwoTermWeylLawLean.ZeroTrace
public import TwoTermWeylLawLean.Radial

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics Metric
open scoped RealInnerProductSpace ContDiff Topology ENNReal ComplexConjugate

namespace Weyl

variable {d : ℕ} {Ω : Set (V d)} {f : Func d} {v : Field d}

/-- The weak identity is tested with the conjugate of a smooth function. -/
theorem weak_zero_trace (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hv : Essential Ω (frontier Ω) v)
    (hf : ContDiff ℝ ∞ f) (i : Fin d) :
    pair Ω f (v.g i) = - pair Ω (partialAt i f) v.f := by
  let K := Complex.conjCLE.toContinuousLinearMap
  have hK : ContDiff ℝ ∞ (K ∘ f) := K.contDiff.comp hf
  have h := (hv.1.2.2 i).2 _ hK
  have hr : (∫ y, v.tr y * (K ∘ f) y * ((normal Ω y i : ℝ) : ℂ) ∂area Ω) = 0 := by
    have hr' : (area Ω).restrict (frontier Ω) = area Ω := by
      unfold area
      rw [Measure.restrict_smul,Measure.restrict_restrict_of_subset Subset.rfl]
    have ht := hv.2
    rw [hr'] at ht
    apply integral_eq_zero_of_ae
    filter_upwards [ht] with y hy
    simp [hy]
  rw [hr] at h
  have he : ∀ x, fderiv ℝ (K ∘ f) x (axis i) = conj (partialAt i f x) := by
    intro x
    rw [(K.comp_hasFDerivAt (hf.differentiable (by simp) x).hasFDerivAt).fderiv]
    rfl
  simp_rw [he] at h
  change (∫ x, v.g i x * conj (f x) + v.f x * conj (partialAt i f x) ∂dx Ω) = 0 at h
  have hi : Integrable (fun x => v.g i x * conj (f x)) (dx Ω) := (hv.1.2.2 i).1.integrable_mul (bounded_memLp ho hb hf.continuous).star
  have hj : Integrable (fun x => v.f x * conj (partialAt i f x)) (dx Ω) := hv.1.1.integrable_mul (bounded_memLp ho hb (smooth_partial hf i).continuous).star
  rw [integral_add hi hj] at h
  rw [← pair_swap, ← pair_swap Ω v.f, ← map_neg]
  exact congrArg (fun z : ℂ => conj z) (eq_neg_of_add_eq_zero_left h)

/-- The strong equation need only hold almost everywhere. This permits
radial formulas to be differentiated off their removable singularity. -/
theorem smooth_dirichlet_mode (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hn : volume (frontier Ω) = 0) (hf : ContDiff ℝ ∞ f)
    (hz : ∀ y ∈ frontier Ω, f y = 0) {a : ℝ}
    (hpde : ∀ᵐ x ∂dx Ω, -(∑ i : Fin d, partialAt i (partialAt i f) x) = (a : ℂ) * f x) :
    ScalarMode Ω (frontier Ω) 0 a (smoothField f) := by
  refine ⟨smooth_essential ho hb hn hf hz, hf.contDiffOn, ?_⟩
  intro w hw
  have hi : ∀ i : Fin d, Integrable (fun x =>
      partialAt i (partialAt i f) x * conj (w.f x)) (dx Ω) :=
    fun i => (bounded_memLp ho hb
      (smooth_partial (smooth_partial hf i) i).continuous).integrable_mul hw.1.1.star
  simp only [smoothField,Pi.zero_apply,Complex.ofReal_zero,zero_mul,integral_zero,add_zero]
  simp_rw [fun i => weak_zero_trace ho hb hw (smooth_partial hf i) i]
  unfold pair
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ => hi i), ← integral_neg,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hpde] with x hx
  rw [← Finset.sum_mul, ← neg_mul, hx, mul_assoc]

namespace Ball

theorem center_of_strong (hs : ∃ S, BasisFor U (frontier U) 0 S)
    (hsmooth : ∀ k : ℕ, 1 ≤ k → ContDiff ℝ ∞ (wave k))
    (hpde : ∀ k : ℕ, 1 ≤ k → ∀ x : V 3, x ≠ 0 →
      -(∑ i : Fin 3, partialAt i (partialAt i (wave k)) x) = ((freq k ^ 2 : ℝ) : ℂ) * wave k x) :
    CenterE := by
  apply center_of_radial hs
  intro k hk
  refine ⟨smoothField (wave k),?_,rfl⟩
  apply smooth_dirichlet_mode isOpen_ball isBounded_ball _
    (hsmooth k hk) (fun _ hy => wave_boundary hk hy)
  · have h0 : ∀ᵐ x ∂(volume : Measure (V 3)), x ≠ 0 :=
      ae_iff.mpr (by simp)
    exact (ae_restrict_of_ae h0).mono (fun x hx => hpde k hk x hx)
  · simp [frontier_ball, Measure.addHaar_sphere]

end Ball

end Weyl

