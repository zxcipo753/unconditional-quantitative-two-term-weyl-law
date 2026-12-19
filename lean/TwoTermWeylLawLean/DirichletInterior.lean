module

public import TwoTermWeylLawLean.DirichletGraph

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric FourierTransform
open scoped ContDiff Topology ENNReal ComplexConjugate

namespace Weyl.Dirichlet

variable {d : ℕ} {Ω : Set (V d)}

open scoped ComplexInnerProductSpace

/-- An eigenvector equation before choosing a smooth representative. -/
def WeakMode (Ω : Set (V d)) (μ : ℝ) (u : graph Ω) : Prop :=
  ∀ v : graph Ω, ⟪v,u⟫ = ((μ : ℂ) + 1) * ⟪incl Ω v,incl Ω u⟫

variable {μ : ℝ} {u : graph Ω}

theorem weak_pair (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hu : WeakMode Ω μ u)
    {v : Field d} (hv : Essential Ω (frontier Ω) v) :
    ∑ i, pair Ω (u.val (some i)) (v.g i) = (μ : ℂ) * pair Ω (incl Ω u) v.f := by
  let w := liftField ho hb hv
  have h := hu w
  change ⟪w.val,u.val⟫ = _ at h
  rw [PiLp.inner_apply,Fintype.sum_option] at h
  have h0 : ⟪w.val none,u.val none⟫ = ⟪incl Ω w,incl Ω u⟫ := rfl
  rw [h0,add_mul,one_mul,add_comm] at h
  have h' := add_right_cancel h
  rw [inner_pair, pair_congr (EventuallyEq.rfl) (incl_lift ho hb hv)] at h'
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h'
  rw [inner_pair]
  exact pair_congr EventuallyEq.rfl (hv.1.2.2 i).1.coeFn_toLp.symm

theorem as_mode (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hu : WeakMode Ω μ u)
    {f : Func d} (hf : f =ᵐ[dx Ω] incl Ω u) (hs : ContDiffOn ℝ ∞ f Ω) :
    ScalarMode Ω (frontier Ω) 0 μ ⟨f,fun i => u.val (some i),0⟩ := by
  refine ⟨essential_of_graph ho hb u hf,hs,fun v hv => ?_⟩
  simp only [Pi.zero_apply,Complex.ofReal_zero,zero_mul,integral_zero,add_zero]
  rw [pair_congr hf EventuallyEq.rfl]
  exact weak_pair ho hb hu hv

/-- Pairing against a smooth test without conjugation. -/
def act (u : Space Ω) (φ : Func d) := ∫ x, u x * φ x ∂dx Ω

theorem act_add (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (v : Space Ω)
    {φ ψ : Func d} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) :
    act v (φ + ψ) = act v φ + act v ψ := by
  have hi : Integrable (fun x => v x * φ x) (dx Ω) :=
    (Lp.memLp v).integrable_mul (bounded_memLp ho hb hφ.continuous)
  have hj : Integrable (fun x => v x * ψ x) (dx Ω) :=
    (Lp.memLp v).integrable_mul (bounded_memLp ho hb hψ.continuous)
  simp only [act,Pi.add_apply,mul_add,integral_add hi hj]

theorem act_smul (v : Space Ω) (φ : Func d) (c : ℂ) :
    act v (c • φ) = c * act v φ := by
  simp only [act, Pi.smul_apply,smul_eq_mul,mul_left_comm (v _) c,integral_const_mul]

theorem helmholtz (hΩ : Domain Ω) (hu : WeakMode Ω μ u) {φ : Func d}
    (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Ω) :
    (∑ i, act (incl Ω u) (partialAt i (partialAt i φ))) =
      -(μ : ℂ) * act (incl Ω u) φ := by
  have ho := hΩ.2.2.1
  have hb := hΩ.2.2.2.1
  let K := Complex.conjCLE.toContinuousLinearMap
  have hk : ContDiff ℝ ∞ (K ∘ φ) := K.contDiff.comp hφ
  have hz (y : V d) (hy : y ∈ frontier Ω) : (K ∘ φ) y = 0 := by
    have hy' : y ∉ Ω := by simpa [ho.interior_eq] using hy.2
    simp [image_eq_zero_of_notMem_tsupport (mt (@hs y) hy')]
  have hv := smooth_essential ho hb (Impact.wall_null hΩ) hk hz
  have h := weak_pair ho hb hu hv
  have he (i : Fin d) (x : V d) : partialAt i (K ∘ φ) x = conj (partialAt i φ x) := by
    rw [partialAt,(K.comp_hasFDerivAt (hφ.differentiable (by simp) x).hasFDerivAt).fderiv]
    rfl
  have hK (x : V d) : (K ∘ φ) x = conj (φ x) := rfl
  simp only [smoothField, pair, he, hK, starRingEnd_apply,star_star] at h
  rw [neg_mul,act,← h,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact eq_neg_of_add_eq_zero_right (graph_weak ho hb u i (smooth_partial hφ i))

def locF (v : Space Ω) (φ : Func d) (ξ : V d) := act v (φ * phase ξ)

theorem locF_eq (ho : IsOpen Ω) (v : Space Ω) (φ : Func d) :
    locF v φ = 𝓕 (Ω.indicator (fun x => v x * φ x)) := by
  ext ξ
  change act v (φ * phase ξ) = transform Ω (fun x => v x * φ x) ξ
  simp only [act, Pi.mul_apply, transform_eq ho,mul_assoc]

theorem loc_integrable (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (v : Space Ω)
    {φ : Func d} (hφ : ContDiff ℝ ∞ φ) :
    Integrable (Ω.indicator (fun x => v x * φ x)) :=
  (integrable_indicator_iff ho.measurableSet).mpr
    ((Lp.memLp v).integrable_mul (bounded_memLp ho hb hφ.continuous))

theorem partial_phase (ξ : V d) (i : Fin d) {φ : Func d} (hφ : ContDiff ℝ ∞ φ) :
    partialAt i (φ * phase ξ) = partialAt i φ * phase ξ + symbol ξ i • (φ * phase ξ) := by
  ext x
  have h1 := (hφ.differentiable (by simp) x).hasFDerivAt
  have h2 := ((phase_smooth ξ).differentiable (by simp) x).hasFDerivAt
  rw [partialAt,(h1.mul h2).fderiv]
  change φ x * partialAt i (phase ξ) x + phase ξ x * partialAt i φ x =
    partialAt i φ x * phase ξ x + symbol ξ i * (φ x * phase ξ x)
  rw [phase_partial]
  ring

theorem second_phase (ξ : V d) (i : Fin d) {φ : Func d} (hφ : ContDiff ℝ ∞ φ) :
    partialAt i (partialAt i (φ * phase ξ)) =
      (partialAt i (partialAt i φ) * phase ξ +
       symbol ξ i • (partialAt i φ * phase ξ)) +
      symbol ξ i • (partialAt i φ * phase ξ + symbol ξ i • (φ * phase ξ)) := by
  have h1 := (smooth_partial hφ i).mul (phase_smooth ξ)
  have h2 := hφ.mul (phase_smooth ξ)
  have he (f g : Func d) (a : ContDiff ℝ ∞ f) (b : ContDiff ℝ ∞ g) (c : ℂ) :
      partialAt i (f + c • g) = partialAt i f + c • partialAt i g := by
    ext x
    rw [partialAt,(((a.differentiable (by simp) x).hasFDerivAt).add
      (((b.differentiable (by simp) x).hasFDerivAt).const_smul c)).fderiv]
    rfl
  rw [partial_phase ξ i hφ,he (partialAt i φ * phase ξ) (φ * phase ξ) h1 h2,partial_phase ξ i (smooth_partial hφ i),
    partial_phase ξ i hφ]



theorem phase_equation (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (v : Space Ω) (ξ : V d) (i : Fin d) {φ : Func d} (hφ : ContDiff ℝ ∞ φ) :
    act v (partialAt i (partialAt i (φ * phase ξ))) =
      (locF v (partialAt i (partialAt i φ)) ξ + 2 * symbol ξ i * locF v (partialAt i φ) ξ)
        + symbol ξ i ^ 2 * locF v φ ξ := by
  have h0 : ContDiff ℝ ∞ (φ * phase ξ) := hφ.mul (phase_smooth ξ)
  have h1 : ContDiff ℝ ∞ (partialAt i φ * phase ξ) := (smooth_partial hφ i).mul (phase_smooth ξ)
  have h2 : ContDiff ℝ ∞ (partialAt i (partialAt i φ) * phase ξ) :=
    (smooth_partial (smooth_partial hφ i) i).mul (phase_smooth ξ)
  have hc : ContDiff ℝ ∞ (symbol ξ i • (partialAt i φ * phase ξ)) :=
    contDiff_const.smul h1
  have hd : ContDiff ℝ ∞ (symbol ξ i • (φ * phase ξ)) := contDiff_const.smul h0
  have he : ContDiff ℝ ∞ (partialAt i (partialAt i φ) * phase ξ +
      symbol ξ i • (partialAt i φ * phase ξ)) := h2.add hc
  have hf : ContDiff ℝ ∞ (symbol ξ i • (partialAt i φ * phase ξ + symbol ξ i • (φ * phase ξ))) :=
    contDiff_const.smul (h1.add hd)
  rw [second_phase ξ i hφ, act_add ho hb v he hf,
    act_add ho hb v h2 hc,act_smul,act_smul,act_add ho hb v h1 hd,act_smul]
  unfold locF
  ring

theorem symbol_sum (ξ : V d) :
    (∑ i, symbol ξ i ^ 2) = -((2 * Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2) := by
  have hn : (∑ i, (ξ i : ℂ) ^ 2) = (‖ξ‖ : ℂ) ^ 2 := by
    have h : (∑ i, ξ i ^ 2) = ‖ξ‖ ^ 2 := by
      simpa only [Real.norm_eq_abs,sq_abs] using (EuclideanSpace.norm_sq_eq ξ).symm
    exact_mod_cast h
  simp only [symbol,mul_pow,Complex.I_sq,← Finset.mul_sum,hn]
  ring

/-- The interior equation alone suffices for local Fourier decay. -/
def InteriorEquation (Ω : Set (V d)) (μ : ℝ) (u : Space Ω) : Prop :=
  ∀ {φ : Func d}, ContDiff ℝ ∞ φ → tsupport φ ⊆ Ω →
    (∑ i, act u (partialAt i (partialAt i φ))) = -(μ : ℂ) * act u φ

theorem localized_equation {u : Space Ω} (hΩ : Domain Ω) (hu : InteriorEquation Ω μ u) {φ : Func d}
    (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Ω) (ξ : V d) :
    (2 * Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 * locF u φ ξ =
      (μ : ℂ) * locF u φ ξ +
      ∑ i : Fin d, (locF u (partialAt i (partialAt i φ)) ξ +
        2 * symbol ξ i * locF u (partialAt i φ) ξ) := by
  have h := hu (φ := φ * phase ξ) (hφ.mul (phase_smooth ξ))
    (tsupport_mul_subset_left.trans hs)
  simp_rw [fun i => phase_equation hΩ.2.2.1 hΩ.2.2.2.1 (u) ξ i hφ] at h
  rw [Finset.sum_add_distrib,← Finset.sum_mul,symbol_sum] at h
  unfold locF at *
  linear_combination -h

end Weyl.Dirichlet
