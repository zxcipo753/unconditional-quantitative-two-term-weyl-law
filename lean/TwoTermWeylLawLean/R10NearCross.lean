module
public import TwoTermWeylLawLean.R10ClippedBall
public import TwoTermWeylLawLean.R10CrossKernel
public import TwoTermWeylLawLean.R10FarCross

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Fringe
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Packets
variable {d : ℕ} {Ω D : Set (V d)} {S : Spectrum d} {φ : Func d}


theorem near_small (hΩ : Domain Ω) {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ {D : Set (V d)} {S : Spectrum d} (h : BasisFor Ω D 0 S)
      {φ : Func d}, ContDiff ℝ ∞ φ → (∀ y ∈ frontier Ω, φ y = 0) →
      mass Ω φ ≤ η → (∑ i, mass Ω (partialAt i φ)) ≤ B →
      ∀ t : ℝ, 1 ≤ t →
        (∫ ξ in ball (0 : V d) (2*radius t), |polarized h φ t ξ|) ≤ δ*t^(d-1) := by
  obtain ⟨A,hA,ha⟩ := cross_kernel hΩ hB
  have ht := (clipped_small hA).const_mul (multiplier d)
  rw [mul_zero] at ht
  obtain ⟨u,hu,he⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and (ht.eventually (gt_mem_nhds hδ))).exists
  change 0 < u at hu
  let M := Real.sqrt (mass Ω 1)
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  let z := u/(4*(M+1))
  have hz : 0 < z := by unfold z; positivity
  refine ⟨min 1 (z^2),by positivity,?_⟩
  intro D S h φ hp hφ hm hc t ht
  have hd : 0 < d := by have := hΩ.1; omega
  have hr : 0 ≤ radius t := by unfold radius; exact div_nonneg (by linarith) (by positivity)
  have hy : 4*(Real.sqrt (mass Ω φ)*M) ≤ u := by
    have hh : Real.sqrt (mass Ω φ) ≤ z := Real.sqrt_le_iff.mpr ⟨hz.le,(le_min_iff.mp hm).2⟩
    refine le_trans (b:=4*(z*(M+1))) (by gcongr; linarith) ?_
    unfold z
    field_simp
    exact le_rfl
  have hi : IntegrableOn (fun ξ : V d => clipped A u (‖ξ‖-radius t))
      (ball 0 (2*radius t)) :=
    (((clipped_cont A u).comp (continuous_norm.sub continuous_const)).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  refine (integral_mono (polar_int hΩ h hp ht).abs.restrict hi (fun ξ =>
    (ha h hp hφ (le_min_iff.mp hm).1 hc .closed t ht ξ).trans
      (min_le_min hy le_rfl))).trans ((clipped_ball hA hu.le hd hr).trans ?_)
  exact (mul_le_mul_of_nonneg_right (le_of_lt he) (pow_nonneg hr _)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr (radius_le ht) _) hδ.le)


end Weyl.Fringe
