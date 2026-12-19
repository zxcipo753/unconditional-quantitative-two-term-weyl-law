module

public import TwoTermWeylLawLean.TraceBound
public import TwoTermWeylLawLean.DirichletBasis

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal NNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Boundary
open Dirichlet

variable {d : ℕ} {Ω : Set (V d)}

def forget (Ω : Set (V d)) : traceGraph Ω →L[ℂ] Data Ω :=
  (ContinuousLinearMap.fst ℂ _ _).comp (traceGraph Ω).subtypeL

def bulk (Ω : Set (V d)) : Submodule ℂ (Data Ω) := LinearMap.range (forget Ω).toLinearMap

theorem bulk_closed (hΩ : Domain Ω) : IsClosed (bulk Ω : Set (Data Ω)) := by
  obtain ⟨C,hC,h⟩ := multiplicative_trace hΩ
  have hb (u : traceGraph Ω) : ‖u‖ ≤ (1+C) * ‖forget Ω u‖ := by
    change ‖u.val‖ ≤ (1+C) * ‖u.val.1‖
    rw [Prod.norm_def]
    refine max_le (le_mul_of_one_le_left (norm_nonneg _) (by linarith)) ?_
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    refine (h u).trans ((mul_le_mul_of_nonneg_left (PiLp.norm_apply_le u.val.1 none)
      (by positivity : 0 ≤ C * ‖u.val.1‖)).trans ?_)
    rw [mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have := (traceGraph_closed Ω).completeSpace_coe
  have ha : AntilipschitzWith ⟨1+C,by positivity⟩ (forget Ω) :=
    AntilipschitzWith.of_le_mul_dist fun u v => by
      rw [dist_eq_norm,dist_eq_norm,← map_sub]; exact hb (u-v)
  exact ha.isClosed_range (forget Ω).uniformContinuous

def inc (Ω : Set (V d)) : bulk Ω →L[ℂ] Space Ω :=
  (PiLp.proj 2 _ none).comp (bulk Ω).subtypeL

theorem bulk_test (hΩ : Domain Ω) (u : bulk Ω) (i : Fin d)
    {φ : Func d} (hφ : ContDiff ℝ ∞ φ) (hs : ∀ x ∈ frontier Ω, φ x = 0) :
    ⟪test Ω φ,u.val (some i)⟫ + ⟪test Ω (partialAt i φ),inc Ω u⟫ = 0 := by
  obtain ⟨v,hv⟩ := u.property
  have he : v.val.1 = u.val := hv
  change _ + ⟪_,u.val none⟫ = _
  rw [← he,v.property i φ hφ,wallTest_eq hΩ i hφ.continuous]
  apply integral_eq_zero_of_ae
  filter_upwards [wall_ae Ω] with x hx
  simp [hs x hx]

theorem bulk_total (hΩ : Domain Ω) {x : Space Ω}
    (h : ∀ v : bulk Ω, ⟪inc Ω v,x⟫ = 0) : x = 0 := by
  apply incl_total hΩ
  intro v
  have hv : (v.val,0) ∈ traceGraph Ω := by
    intro i φ hφ
    exact (v.property i φ hφ).trans (inner_zero_right _).symm
  exact h ⟨v.val,⟨⟨_,hv⟩,rfl⟩⟩

theorem h1_of_trace (hΩ : Domain Ω) (u : traceGraph Ω)
    {f : Func d} (hf : f =ᵐ[dx Ω] u.val.1 none) :
    H1 Ω ⟨f,fun i => u.val.1 (some i),u.val.2⟩ := by
  have ho := hΩ.2.2.1
  have hb := hΩ.2.2.2.1
  refine ⟨(Lp.memLp _).ae_eq hf.symm,Lp.memLp _,fun i => ⟨Lp.memLp _,?_⟩⟩
  intro φ hφ
  have h1 := (Lp.memLp (u.val.1 (some i))).integrable_mul (bounded_memLp ho hb hφ.continuous)
  have h2 := ((Lp.memLp _).ae_eq hf.symm).integrable_mul
    (bounded_memLp ho hb (smooth_partial hφ i).continuous)
  change (∫ x, u.val.1 (some i) x * φ x + f x * partialAt i φ x ∂dx Ω) = _
  simp only [Pi.mul_def] at h1 h2
  rw [integral_add h1 h2]
  refine Eq.trans ?_ (graph_eq hΩ u i hφ)
  exact congrArg (_ + ·) (integral_congr_ae (hf.mul EventuallyEq.rfl))

end Weyl.Boundary
