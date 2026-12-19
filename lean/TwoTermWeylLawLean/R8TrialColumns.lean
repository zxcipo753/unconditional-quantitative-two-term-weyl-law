module
public import TwoTermWeylLawLean.R8MassBasis
public import TwoTermWeylLawLean.R6LowBall

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Windows Module

variable {d n : ℕ} {Ω : Set (V d)} {S : Spectrum d} {f g k : Func d}

theorem trial_column (hΩ : Domain Ω) {u : Fin n → Func d}
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (ho : Orthonormal ℂ (fun i => ambient Ω (u i)))
    (hk : ContDiff ℝ ∞ k) (ξ : V d) :
    ∑ i, ‖transform Ω (k * u i) ξ‖^2 ≤ mass Ω k := by
  let p := k * phase ξ
  have hp : MemLp p 2 (dx Ω) := bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1
    (hk.mul (phase_smooth ξ)).continuous
  have hn : ‖test Ω p‖^2 = mass Ω k := by
    rw [test_norm hp]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by simp [p,phase]
  rw [← hn]
  refine le_trans ?_ (ho.sum_inner_products_le (s := Finset.univ) (test Ω p))
  refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
  have he : transform Ω (k * u i) ξ = ⟪test Ω p,ambient Ω (u i)⟫ := by
    rw [transform_eq hΩ.2.2.1,test_eq hp]
    apply integral_congr_ae
    filter_upwards [ambient_ae hΩ (hu i)] with x hx
    rw [hx]
    simp only [p,Pi.mul_apply]
    ring
  rw [he,norm_inner_symm]

theorem trial_columns (hΩ : Domain Ω) {u : Fin n → Func d}
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (ho : Orthonormal ℂ (fun i => ambient Ω (u i)))
    (hk : ContDiff ℝ ∞ k) (hz : ∀ y ∈ frontier Ω, k y = 0) {R : ℝ} (hr : 0 < R) :
    R^2 * (∑ i, mass Ω (k * u i)) ≤
      (∑ i, energy Ω 1 (k * u i)) + R^2 * (a d * mass Ω k * R^d) := by
  have hv (i) : clamped Ω 1 (k * u i) := by
    refine ⟨hk.mul (hu i),fun y h' j hj I => ?_⟩
    obtain rfl : j = 0 := by omega
    simp [coordJet,iteratedFDeriv_zero_apply,hz y h']
  have ha (i) := Clamped.plancherel hΩ
    (bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 (hv i).1.continuous)
  have hb (i) := Clamped.moment hΩ (hv i)
  obtain ⟨hi,he⟩ := small_flat (d:=d) (by have := hΩ.1; omega) (mass Ω k) hr
  simp_rw [← (ha _).2,← (hb _).2]
  rw [← integral_finsetSum _ (fun i _ => (ha i).1),← integral_finsetSum _ (fun i _ => (hb i).1),
    ← he,← integral_const_mul,← integral_const_mul,← integral_add
    (integrable_finsetSum _ (fun i _ => (hb i).1)) (hi.const_mul _)]
  refine integral_mono ((integrable_finsetSum _ (fun i _ => (ha i).1)).const_mul _)
    ((integrable_finsetSum _ (fun i _ => (hb i).1)).add (hi.const_mul _)) fun ξ => ?_
  simp only [frequency_eq,pow_one,← Finset.mul_sum,flat]
  by_cases h : ξ ∈ ball (0 : V d) (radius R)
  · rw [indicator_of_mem h]
    exact (mul_le_mul_of_nonneg_left (trial_column hΩ hu ho hk ξ) (sq_nonneg R)).trans
      (le_add_of_nonneg_left (by positivity))
  rw [indicator_of_notMem h,mul_zero,add_zero]
  rw [mem_ball,dist_zero_right,not_lt] at h
  have hl : R ≤ rho ξ := by
    simpa only [rho,radius_eq] using mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*Real.pi)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hl _) (by positivity)

end Weyl.Packets
