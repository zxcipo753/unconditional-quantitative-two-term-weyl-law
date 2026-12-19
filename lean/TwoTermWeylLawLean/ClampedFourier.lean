module

public import TwoTermWeylLawLean.DirichletCompact

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal ComplexConjugate

namespace Weyl
namespace Clamped

open Dirichlet

variable {d m : ℕ} {Ω : Set (V d)} {f : Func d}

def deriv (f : Func d) {m : ℕ} (I : Fin m → Fin d) : Func d :=
  fun x => coordJet f x m I

theorem deriv_zero (f : Func d) (I : Fin 0 → Fin d) : deriv f I = f := by
  ext x : 1
  simp [deriv,coordJet,iteratedFDeriv_zero_apply]

theorem deriv_succ (hf : ContDiff ℝ ∞ f) (I : Fin (m+1) → Fin d) :
    deriv f I = deriv (partialAt (I (Fin.last m)) f) (Fin.init I) := by
  ext x : 1
  unfold deriv coordJet
  rw [iteratedFDeriv_succ_apply_right]
  let L : (V d →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (axis (I (Fin.last m)))
  have hd : ContDiffAt ℝ m (fderiv ℝ f) x :=
    (hf.contDiffAt.fderiv_right (m := ∞) (by simp)).of_le (by simp)
  exact (congrArg (fun M : V d [×m]→L[ℝ] ℂ => M (fun i : Fin m => axis (Fin.init I i)))
    (L.iteratedFDeriv_comp_left hd le_rfl)).symm

theorem smooth (hf : ContDiff ℝ ∞ f) (I : Fin m → Fin d) :
    ContDiff ℝ ∞ (deriv f I) := by
  induction m generalizing f with
  | zero => rwa [deriv_zero]
  | succ m ih =>
    rw [deriv_succ hf]
    exact ih (smooth_partial hf _) _

theorem wall (hf : clamped Ω m f) (hm : 1 ≤ m) : ∀ y ∈ frontier Ω, f y = 0 := by
  intro y hy
  simpa [coordJet,iteratedFDeriv_zero_apply] using hf.2 y hy 0 hm Fin.elim0

theorem lower (hf : clamped Ω (m+1) f) (i : Fin d) : clamped Ω m (partialAt i f) := by
  refine ⟨smooth_partial hf.1 i, fun y hy j hj I => ?_⟩
  have h : deriv f (Fin.snoc I i) y = 0 := hf.2 y hy (j+1) (by omega) _
  rw [deriv_succ hf.1,Fin.init_snoc,Fin.snoc_last] at h
  exact h

theorem transform_deriv (hΩ : Domain Ω) (hf : clamped Ω m f)
    (I : Fin m → Fin d) (ξ : V d) :
    transform Ω (deriv f I) ξ =
      (∏ j, -symbol ξ (I j)) * transform Ω f ξ := by
  induction m generalizing f with
  | zero => simp [deriv_zero]
  | succ m ih =>
    let i := I (Fin.last m)
    have h₁ := smooth_essential hΩ.2.2.1 hΩ.2.2.2.1 (Impact.wall_null hΩ) hf.1
      (wall hf (by omega))
    have h := (h₁.1.2.2 i).2 _ (phase_smooth ξ)
    have ha : Integrable (fun x => partialAt i f x * phase ξ x) (dx Ω) :=
      (h₁.1.2.2 i).1.integrable_mul (bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 (phase_smooth ξ).continuous)
    have hb : Integrable (fun x => f x * partialAt i (phase ξ) x) (dx Ω) :=
      h₁.1.1.integrable_mul (bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1
        (smooth_partial (phase_smooth ξ) i).continuous)
    change (∫ x, partialAt i f x * phase ξ x + f x * partialAt i (phase ξ) x ∂dx Ω) =
      ∫ y, (0 : Func d) y * phase ξ y * ((normal Ω y i : ℝ) : ℂ) ∂area Ω at h
    rw [integral_add ha hb] at h
    simp only [phase_partial,Pi.zero_apply,zero_mul,integral_zero,
      mul_left_comm (f _) (symbol ξ i),integral_const_mul] at h
    rw [deriv_succ hf.1,ih (lower hf _),Fin.prod_univ_castSucc,mul_assoc,
      transform_eq hΩ.2.2.1, transform_eq hΩ.2.2.1,neg_mul]
    exact congrArg (_ * ·) (eq_neg_of_add_eq_zero_left h)

theorem plancherel (hΩ : Domain Ω) (hf : MemLp f 2 (dx Ω)) :
    Integrable (fun ξ => ‖transform Ω f ξ‖ ^ 2) ∧
    (∫ ξ, ‖transform Ω f ξ‖ ^ 2) = mass Ω f := by
  have h := transform_sq hΩ.2.2.1 hΩ.2.2.2.1 (hf.toLp f)
  have he : transform Ω (hf.toLp f) = transform Ω f := by
    funext ξ
    rw [transform_eq hΩ.2.2.1,transform_eq hΩ.2.2.1]
    exact integral_congr_ae (hf.coeFn_toLp.mul EventuallyEq.rfl)
  rw [he, ← L2_sq] at h
  exact ⟨h.1,h.2.trans (integral_congr_ae (hf.coeFn_toLp.mono fun _ hx => by dsimp only; rw [hx]))⟩

def frequency (ξ : V d) : ℝ := ∑ i, ‖symbol ξ i‖ ^ 2

/-- The full tensor energy gives the power of the scalar Fourier multiplier. -/
theorem moment (hΩ : Domain Ω) (hf : clamped Ω m f) :
    Integrable (fun ξ => frequency ξ ^ m * ‖transform Ω f ξ‖ ^ 2) ∧
    (∫ ξ, frequency ξ ^ m * ‖transform Ω f ξ‖ ^ 2) = energy Ω m f := by
  have hp (I : Fin m → Fin d) := bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 (smooth hf.1 I).continuous
  have he : (fun ξ => frequency ξ ^ m * ‖transform Ω f ξ‖ ^ 2) =
      fun ξ => ∑ I : Fin m → Fin d, ‖transform Ω (deriv f I) ξ‖ ^ 2 := by
    funext ξ
    simp only [transform_deriv hΩ hf,norm_mul,norm_prod,norm_neg,mul_pow,← Finset.prod_pow,
      ← Finset.sum_mul]
    have h := Fintype.prod_sum (κ := fun _ : Fin m => Fin d)
      (fun _ i => ‖symbol ξ i‖ ^ 2)
    rw [← h]
    simp [frequency]
  rw [he]
  have hi (I : Fin m → Fin d) (_ : I ∈ Finset.univ) := (plancherel hΩ (hp I)).1
  refine ⟨integrable_finsetSum _ hi,?_⟩
  change _ = ∫ x, ∑ I : Fin m → Fin d, ‖deriv f I x‖ ^ 2 ∂dx Ω
  rw [integral_finsetSum _ hi,integral_finsetSum _ fun I _ => (hp I).norm.integrable_sq]
  exact Finset.sum_congr rfl fun I _ => (plancherel hΩ (hp I)).2

theorem first (hf : clamped Ω m f) (hm : 1 ≤ m) : clamped Ω 1 f :=
  ⟨hf.1,fun y hy j hj => hf.2 y hy j (hj.trans_le hm)⟩

/-- The tangent inequality for the multiplier at any positive cutoff. -/
theorem tangent (hΩ : Domain Ω) (hf : clamped Ω m f) (hm : 1 ≤ m)
    {r : ℝ} (hr : 0 < r) :
    mass Ω f + m * (energy Ω 1 f / r - mass Ω f) ≤ energy Ω m f / r ^ m := by
  have h₀ := plancherel hΩ (bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 hf.1.continuous)
  have h₁ := moment hΩ (first hf hm)
  have h₂ := moment hΩ hf
  have hi : Integrable (fun ξ => (m:ℝ) *
      (frequency ξ ^ 1 * ‖transform Ω f ξ‖ ^ 2 / r - ‖transform Ω f ξ‖ ^ 2)) :=
    ((h₁.1.div_const r).sub h₀.1).const_mul _
  rw [← h₀.2,← h₁.2,← h₂.2,← integral_div,← integral_div,
    ← integral_sub (h₁.1.div_const _) h₀.1,← integral_const_mul,
    ← integral_add h₀.1 hi]
  refine integral_mono (h₀.1.add hi) (h₂.1.div_const (r ^ m)) fun ξ => ?_
  simp only [pow_one]
  have hn : 0 ≤ frequency ξ / r := by unfold frequency; positivity
  have h := mul_le_mul_of_nonneg_right
    (one_add_mul_sub_le_pow ((by norm_num : (-1:ℝ) ≤ 0).trans hn) m)
    (sq_nonneg ‖transform Ω f ξ‖)
  rw [div_pow] at h
  convert h using 1 <;> ring

theorem compare (hΩ : Domain Ω) (hf : clamped Ω m f) (hm : 1 ≤ m)
    {r : ℝ} (hr : 0 < r) {c : Cut} (hc : c.test (energy Ω m f) (r ^ m * mass Ω f)) :
    c.test (energy Ω 1 f) (r * mass Ω f) := by
  have ht := tangent hΩ hf hm hr
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  cases c <;> simp only [Cut.test] at hc ⊢
  · have h := ht.trans ((div_le_iff₀' (by positivity)).mpr hc)
    apply (div_le_iff₀' hr).mp
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right (by linarith) hm')
  · have h := ht.trans_lt ((div_lt_iff₀' (by positivity)).mpr hc)
    apply (div_lt_iff₀' hr).mp
    exact sub_neg.mp (neg_of_mul_neg_right (by linarith) hm'.le)

end Clamped
end Weyl
