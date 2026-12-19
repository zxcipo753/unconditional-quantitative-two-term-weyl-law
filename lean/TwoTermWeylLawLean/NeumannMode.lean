module

public import TwoTermWeylLawLean.BulkGraph

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Boundary
open Dirichlet

variable {d : ℕ} {Ω : Set (V d)} {μ : ℝ} {u : bulk Ω}

def InteriorMode (Ω : Set (V d)) (μ : ℝ) (u : bulk Ω) : Prop :=
  ∀ v : Field d, Essential Ω (frontier Ω) v →
    ∑ i, pair Ω (u.val (some i)) (v.g i) = (μ : ℂ) * pair Ω (inc Ω u) v.f

theorem bulk_helmholtz (hΩ : Domain Ω) (hu : InteriorMode Ω μ u) :
    InteriorEquation Ω μ (inc Ω u) := by
  intro φ hφ hs
  have ho := hΩ.2.2.1
  have hb := hΩ.2.2.2.1
  let K := Complex.conjCLE.toContinuousLinearMap
  have hk : ContDiff ℝ ∞ (K ∘ φ) := K.contDiff.comp hφ
  have hz (y : V d) (hy : y ∈ frontier Ω) : (K ∘ φ) y = 0 := by
    simp [K,image_eq_zero_of_notMem_tsupport (mt (@hs y) (outside_frontier ho hy))]
  have hv := smooth_essential ho hb (Impact.wall_null hΩ) hk hz
  have h := hu _ hv
  have he (i : Fin d) (x : V d) : partialAt i (K ∘ φ) x = conj (partialAt i φ x) := by
    rw [partialAt,(K.comp_hasFDerivAt (hφ.differentiable (by simp) x).hasFDerivAt).fderiv]
    rfl
  have hK (x : V d) : (K ∘ φ) x = conj (φ x) := rfl
  simp only [smoothField,pair,he,hK,starRingEnd_apply,star_star] at h
  rw [neg_mul,act,← h,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hps := (tsupport_fderiv_apply_subset ℝ (axis i)).trans hs
  have hh := bulk_test hΩ u i (smooth_partial hφ i) (fun x hx =>
    image_eq_zero_of_notMem_tsupport (mt (@hps x) (outside_frontier ho hx)))
  rw [test_eq (bounded_memLp ho hb (smooth_partial hφ i).continuous),
    test_eq (bounded_memLp ho hb (smooth_partial (smooth_partial hφ i) i).continuous)] at hh
  exact eq_neg_of_add_eq_zero_right hh

theorem bulk_smooth (hΩ : Domain Ω) (hu : InteriorMode Ω μ u) :
    ∃ f : Func d, f =ᵐ[dx Ω] inc Ω u ∧ ContDiffOn ℝ ∞ f Ω :=
  glue hΩ.2.2.1 _ fun _ hx => local_rep hΩ (bulk_helmholtz hΩ hu) hx

def WeakNeumann (Ω : Set (V d)) (μ : ℝ) (u : bulk Ω) : Prop :=
  ∀ v : bulk Ω, ⟪v,u⟫ = ((μ : ℂ) + 1) * ⟪inc Ω v,inc Ω u⟫

theorem neumann_pair (hΩ : Domain Ω) (hu : WeakNeumann Ω μ u) {v : Field d}
    (hv : H1 Ω v) :
    ∑ i, pair Ω (u.val (some i)) (v.g i) = (μ : ℂ) * pair Ω (inc Ω u) v.f := by
  let w : bulk Ω := ⟨liftData hv,⟨⟨_,mem_traceGraph hΩ hv⟩,rfl⟩⟩
  have h := hu w
  change ⟪w.val,u.val⟫ = _ at h
  rw [PiLp.inner_apply,Fintype.sum_option] at h
  have h0 : ⟪w.val none,u.val none⟫ = ⟪inc Ω w,inc Ω u⟫ := rfl
  rw [h0,add_mul,one_mul,add_comm] at h
  have h' := add_right_cancel h
  have hev : ⇑(inc Ω w) =ᵐ[dx Ω] v.f := hv.1.coeFn_toLp
  rw [inner_pair,pair_congr EventuallyEq.rfl hev] at h'
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h'
  rw [inner_pair]
  exact pair_congr EventuallyEq.rfl (hv.2.2 i).1.coeFn_toLp.symm

theorem smooth_neumann (hΩ : Domain Ω) (hu : WeakNeumann Ω μ u) :
    ∃ v, ScalarMode Ω ∅ 0 μ v ∧ v.f =ᵐ[dx Ω] inc Ω u := by
  obtain ⟨f,hf,hs⟩ := bulk_smooth hΩ (μ := μ) (u := u)
    (fun _ hv => neumann_pair hΩ hu hv.1)
  obtain ⟨v,hv⟩ := u.property
  have he : v.val.1 = u.val := hv
  have hh := h1_of_trace hΩ v (f := f) (by rw [he]; exact hf)
  rw [he] at hh
  refine ⟨⟨f,fun i => u.val (some i),v.val.2⟩,⟨⟨hh,by simp⟩,hs,?_⟩,hf⟩
  intro w hw
  simp only [Pi.zero_apply,Complex.ofReal_zero,zero_mul,integral_zero,add_zero]
  rw [pair_congr hf EventuallyEq.rfl]
  exact neumann_pair hΩ hu hw.1

end Weyl.Boundary
