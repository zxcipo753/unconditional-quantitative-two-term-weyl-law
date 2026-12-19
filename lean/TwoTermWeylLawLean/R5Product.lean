module
public import TwoTermWeylLawLean.WindowSystems

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Plate
open Dirichlet Boundary Upgrade58.NonlocalRobinTraceNorm
open scoped ComplexConjugate
variable {d : ℕ} {Ω : Set (V d)} {f : Func d} {S : Spectrum d}

theorem smooth_cut (hΩ : Domain Ω) :
    ∃ L : ℝ, 0 < L ∧ ∀ t : ℝ, 0 < t → ∃ k : Func d, ContDiff ℝ ∞ k ∧
      (∀ x, ‖k x‖ ≤ 1) ∧ (∀ y ∈ frontier Ω, k y = 0) ∧
      (∀ x ∈ Ω, t ≤ sd Ω x → k x = 1) ∧ ∀ i x, ‖partialAt i k x‖ ≤ L/t := by
  obtain ⟨L,hL,h⟩ := inner_cut hΩ
  refine ⟨L,hL,fun t ht => ?_⟩
  obtain ⟨k,hk,hn,hz,he,hl⟩ := h t ht
  refine ⟨Complex.ofRealCLM ∘ k,Complex.ofRealCLM.contDiff.comp hk,fun x => ?_,
    fun x hx => ?_,fun x hx h' => ?_,fun i x => ?_⟩
  · simpa using hn x
  · simp [hz x hx]
  · simp [he x hx h']
  · rw [partialAt,(Complex.ofRealCLM.comp_hasFDerivAt
      (hk.differentiable (by simp) x).hasFDerivAt).fderiv]
    change ‖(slope k i x : ℂ)‖ ≤ _
    simpa using hl i x

theorem cut_gradient (hΩ : Domain Ω) (hf : ContDiff ℝ ∞ f)
    {k : Func d} (hk : ContDiff ℝ ∞ k) (hn : ∀ x, ‖k x‖ ≤ 1) {L : ℝ}
    (hl : ∀ i x, ‖partialAt i k x‖ ≤ L) :
    energy Ω 1 (k*f) ≤ 2 * energy Ω 1 f + d * (2 * L^2 * mass Ω f) := by
  have hi {g : Func d} (hg : ContDiff ℝ ∞ g) :=
    (bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 hg.continuous).norm.integrable_sq
  have h (i : Fin d) : mass Ω (partialAt i (k*f)) ≤
      2 * mass Ω (partialAt i f) + 2 * L^2 * mass Ω f := by
    unfold mass
    rw [← integral_const_mul,← integral_const_mul,← integral_add
      ((hi (smooth_partial hf i)).const_mul _) ((hi hf).const_mul _)]
    refine integral_mono (hi (smooth_partial (hk.mul hf) i))
      (((hi (smooth_partial hf i)).const_mul _).add ((hi hf).const_mul _)) ?_
    intro x
    have he : partialAt i (k*f) x = k x * partialAt i f x + f x * partialAt i k x := by
      rw [partialAt,((hk.differentiable (by simp) x).hasFDerivAt.mul
        (hf.differentiable (by simp) x).hasFDerivAt).fderiv]; rfl
    dsimp only
    rw [he]
    have hh : ‖k x * partialAt i f x + f x * partialAt i k x‖ ≤
        ‖partialAt i f x‖ + ‖f x‖ * L := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,norm_mul]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (hn x))
        (mul_le_mul_of_nonneg_left (hl i x) (norm_nonneg _))
    refine (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans ?_
    linarith only [sq_nonneg (‖partialAt i f x‖ - ‖f x‖ * L)]
  rw [Clamped.energy_one (f:=k*f) hΩ (hk.mul hf),Clamped.energy_one hΩ hf]
  rw [mul_left_comm (d:ℝ) (2*L^2)]
  simpa only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)


end Weyl.Plate
