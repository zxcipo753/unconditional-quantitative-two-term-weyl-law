module
public import TwoTermWeylLawLean.R6Plate

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Windows Module

variable {d n : ℕ} {Ω : Set (V d)} {S : Spectrum d} {f g k : Func d}

theorem cut_gradient_on (hΩ : Domain Ω) (hf : ContDiff ℝ ∞ f)
    {k : Func d} (hk : ContDiff ℝ ∞ k) (hn : ∀ x, ‖k x‖ ≤ 1) {L : ℝ}
    (hl : ∀ i x, x ∈ Ω → ‖partialAt i k x‖ ≤ L) :
    energy Ω 1 (k*f) ≤ 2 * energy Ω 1 f + d * (2 * L^2 * mass Ω f) := by
  have hi {g : Func d} (hg : ContDiff ℝ ∞ g) :=
    (bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 hg.continuous).norm.integrable_sq
  have h (i : Fin d) : mass Ω (partialAt i (k*f)) ≤
      2 * mass Ω (partialAt i f) + 2 * L^2 * mass Ω f := by
    unfold mass
    rw [← integral_const_mul,← integral_const_mul,← integral_add
      ((hi (smooth_partial hf i)).const_mul _) ((hi hf).const_mul _)]
    refine integral_mono_ae (hi (smooth_partial (hk.mul hf) i))
      (((hi (smooth_partial hf i)).const_mul _).add ((hi hf).const_mul _)) ?_
    filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with x hx
    have he : partialAt i (k*f) x = k x * partialAt i f x + f x * partialAt i k x := by
      rw [partialAt,((hk.differentiable (by simp) x).hasFDerivAt.mul
        (hf.differentiable (by simp) x).hasFDerivAt).fderiv]; rfl
    rw [he]
    have hh : ‖k x * partialAt i f x + f x * partialAt i k x‖ ≤
        ‖partialAt i f x‖ + ‖f x‖ * L := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,norm_mul]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (hn x))
        (mul_le_mul_of_nonneg_left (hl i x hx) (norm_nonneg _))
    refine (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans ?_
    linarith only [sq_nonneg (‖partialAt i f x‖ - ‖f x‖ * L)]
  rw [Clamped.energy_one (f:=k*f) hΩ (hk.mul hf),Clamped.energy_one hΩ hf]
  rw [mul_left_comm (d:ℝ) (2*L^2)]
  simpa only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)



theorem partial_bound (hΩ : Domain Ω) (hk : ContDiff ℝ ∞ k) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i x, x ∈ Ω → ‖partialAt i k x‖ ≤ B := by
  have hc (i) := (smooth_partial hk i).continuous
  choose C hC using fun i => hΩ.2.2.2.1.isCompact_closure.exists_bound_of_continuousOn
    (hc i).continuousOn
  refine ⟨∑ i, |C i|,by positivity,fun i x hx => ?_⟩
  exact ((hC i x (subset_closure hx)).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f:=fun i => |C i|) (fun i _ => abs_nonneg _) (Finset.mem_univ _))

theorem scaled_gradient (hΩ : Domain Ω) (hk : ContDiff ℝ ∞ k) (hn : ∀ x, ‖k x‖ ≤ 1)
    {H : ℝ} : ∀ᶠ t : ℝ in atTop, ∀ f : Func d, ContDiff ℝ ∞ f →
    energy Ω 1 f ≤ H*t^2 * mass Ω f →
    energy Ω 1 (k*f) ≤ (2*H+2*d)*t^2 * mass Ω f := by
  obtain ⟨B,_,hb⟩ := partial_bound hΩ hk
  filter_upwards [eventually_ge_atTop B] with t ht
  intro f hf he
  refine (cut_gradient_on hΩ hf hk hn (fun i x hx => (hb i x hx).trans ht)).trans ?_
  linarith only [he]

end Weyl.Packets
