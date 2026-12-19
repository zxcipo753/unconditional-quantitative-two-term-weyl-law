module

public import TwoTermWeylLawLean.Entire
public import TwoTermWeylLawLean.Green

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics Metric
open scoped RealInnerProductSpace ContDiff Topology ENNReal NNReal ComplexConjugate

namespace Weyl
namespace Ball

/-- On the punctured ball each first coordinate is xᵢ times this function. -/
def slopeFactor (k : ℕ) (r : ℝ) : ℝ :=
  (freq k * r * Real.cos (freq k * r) - Real.sin (freq k * r)) /
    (Real.sqrt (2 * Real.pi) * r ^ 3)

theorem profile_deriv {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (profile k) (slopeFactor k r * r) r := by
  have ht := ((hasDerivAt_id' r).const_mul (freq k))
  have hh := ht.sin.div ((hasDerivAt_id' r).const_mul (Real.sqrt (2 * Real.pi))) (by positivity)
  have he : profile k =ᶠ[𝓝 r] (fun x => Real.sin (freq k * x) / (Real.sqrt (2 * Real.pi) * x)) :=
    (lt_mem_nhds hr : Ioi 0 ∈ 𝓝 r).mono fun _ hx => profile_ne hk hx
  convert hh.congr_of_eventuallyEq he using 1
  unfold slopeFactor
  field_simp

theorem factor_deriv {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (slopeFactor k)
      ((-(freq k ^ 2) * profile k r - 3 * slopeFactor k r) / r) r := by
  have ht := (hasDerivAt_id' r).const_mul (freq k)
  have hh := ((ht.fun_mul ht.cos).sub ht.sin).div
    (((hasDerivAt_id' r).pow 3).const_mul (Real.sqrt (2 * Real.pi)))
    (by simp only [Pi.pow_apply]; positivity)
  rw [profile_ne hk hr]
  convert hh using 1
  · rfl
  simp only [slopeFactor,Pi.pow_apply,Pi.sub_apply,Nat.cast_ofNat,Nat.reduceSub]
  field_simp
  ring

variable {x : V 3}

theorem norm_along (i : Fin 3) (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => ‖x + t • axis i‖) (x i / ‖x‖) 0 := by
  have ht := ((hasDerivAt_id' (0 : ℝ)).smul_const (axis i)).const_add x
  have hh := ht.norm_sq.sqrt (by simp [hx])
  simp only [Real.sqrt_sq (norm_nonneg _),zero_smul,add_zero,one_smul, axis,
    EuclideanSpace.inner_single_right, conj_trivial,one_mul] at hh
  convert hh using 1 <;> first | rfl | field_simp

theorem coord_along (i : Fin 3) (x : V 3) :
    HasDerivAt (fun t : ℝ => (x + t • axis i) i) 1 0 := by
  simpa [axis] using (hasDerivAt_id' (0 : ℝ)).const_add (x i)

theorem wave_first {k : ℕ} (hk : 1 ≤ k) (i : Fin 3) (hx : x ≠ 0) :
    partialAt i (wave k) x = ((slopeFactor k ‖x‖ * x i : ℝ) : ℂ) := by
  have hr := norm_pos_iff.mpr hx
  have h := ((profile_deriv hk hr).comp_of_eq 0 (norm_along i hx) (by simp)).ofReal_comp
  have he : slopeFactor k ‖x‖ * ‖x‖ * (x i / ‖x‖) = slopeFactor k ‖x‖ * x i := by field_simp
  rw [he] at h
  exact (((wave_smooth k).differentiable (by simp) x).hasFDerivAt.hasLineDerivAt (axis i)).unique h

theorem wave_second {k : ℕ} (hk : 1 ≤ k) (i : Fin 3) (hx : x ≠ 0) :
    partialAt i (partialAt i (wave k)) x =
      (((-(freq k ^ 2) * profile k ‖x‖ - 3 * slopeFactor k ‖x‖) / ‖x‖ ^ 2 *
        (x i)^2 + slopeFactor k ‖x‖ : ℝ) : ℂ) := by
  have hr := norm_pos_iff.mpr hx
  have ht := (factor_deriv hk hr).comp_of_eq 0 (norm_along i hx) (by simp)
  have he : HasLineDerivAt ℝ (fun y : V 3 => ((slopeFactor k ‖y‖ * y i : ℝ) : ℂ))
      (((-(freq k ^ 2) * profile k ‖x‖ - 3 * slopeFactor k ‖x‖) / ‖x‖ ^ 2 *
        (x i)^2 + slopeFactor k ‖x‖ : ℝ) : ℂ) x (axis i) := by
    unfold HasLineDerivAt
    convert (ht.fun_mul (coord_along i x)).ofReal_comp using 1
    · rfl
    simp only [zero_smul,add_zero,Function.comp_apply,mul_one]
    congr 1
    field_simp
  have hloc : partialAt i (wave k) =ᶠ[𝓝 x]
      (fun y : V 3 => ((slopeFactor k ‖y‖ * y i : ℝ) : ℂ)) := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact wave_first hk i hy
  exact (((smooth_partial (wave_smooth k) i).differentiable (by simp) x).hasFDerivAt.hasLineDerivAt
    (axis i)).unique (he.congr_of_eventuallyEq hloc)

theorem wave_pde {k : ℕ} (hk : 1 ≤ k) (hx : x ≠ 0) :
    -(∑ i : Fin 3, partialAt i (partialAt i (wave k)) x) =
      ((freq k ^ 2 : ℝ) : ℂ) * wave k x := by
  have hr := norm_pos_iff.mpr hx
  have hn : (∑ i : Fin 3, x i ^ 2) = ‖x‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using (EuclideanSpace.norm_sq_eq x).symm
  simp_rw [fun i => wave_second hk i hx]
  rw [← Complex.ofReal_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hn, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, wave, ← Complex.ofReal_mul,
    ← Complex.ofReal_neg]
  apply congrArg Complex.ofReal
  push_cast
  field_simp
  ring

theorem radial_mode {k : ℕ} (hk : 1 ≤ k) :
    ScalarMode U (frontier U) 0 (freq k ^ 2) (smoothField (wave k)) := by
  apply smooth_dirichlet_mode isOpen_ball isBounded_ball _
    (wave_smooth k) (fun _ hy => wave_boundary hk hy)
  · have h0 : ∀ᵐ y ∂(volume : Measure (V 3)), y ≠ 0 := ae_iff.mpr (by simp)
    exact (ae_restrict_of_ae h0).mono (fun _ hy => wave_pde hk hy)
  · simp [frontier_ball, Measure.addHaar_sphere]

theorem center_iff_basis : CenterE ↔ ∃ S, BasisFor U (frontier U) 0 S := by
  refine ⟨fun h => h.1, fun hs => center_of_radial hs ?_⟩
  exact fun k hk => ⟨_, radial_mode hk, rfl⟩

end Ball

end Weyl

