module
public import TwoTermWeylLawLean.R8CutGradient

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Windows Module

variable {d n : ℕ} {Ω : Set (V d)} {S : Spectrum d} {f g k : Func d}

theorem mass_contraction (hΩ : Domain Ω) (hk : ContDiff ℝ ∞ k)
    (hn : ∀ x, ‖k x‖ ≤ 1) (hf : ContDiff ℝ ∞ f) :
    mass Ω (k*f) ≤ mass Ω f := by
  have hi {g : Func d} (hg : ContDiff ℝ ∞ g) :=
    (bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 hg.continuous).norm.integrable_sq
  refine integral_mono (hi (hk.mul hf)) (hi hf) fun x => ?_
  rw [Pi.mul_apply,norm_mul]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (hn x)) _

theorem trim_layer (hΩ : Domain Ω) {A : ℝ} (hA : 0 < A) :
    ∃ C H : ℝ, 0 < C ∧ 0 < H ∧ ∀ᶠ t : ℝ in atTop,
      ∃ k : Func d, ContDiff ℝ ∞ k ∧ (∀ x, ‖k x‖ ≤ 1) ∧
      (∀ y ∈ frontier Ω, k y = 0) ∧
      ∀ f : Func d, ContDiff ℝ ∞ f → energy Ω 1 f ≤ A*t^2 * mass Ω f →
        mass Ω f ≤ C * mass Ω (k*f) ∧ energy Ω 1 (k*f) ≤ H*t^2 * mass Ω f := by
  obtain ⟨C,a,hC,ha,h⟩ := Plate.retained hΩ
  obtain ⟨L,_,hk⟩ := Plate.smooth_cut hΩ
  let r := √A
  have hr : 0 < r := Real.sqrt_pos.mpr hA
  refine ⟨C,2*A + d*(2*(L*r/a)^2),hC,by positivity,?_⟩
  filter_upwards [(tendsto_id.const_mul_atTop hr).eventually h,eventually_gt_atTop 0] with t ht hp
  obtain ⟨k,hk',hn,hz,he,hl⟩ := hk (a/(r*t)) (by positivity)
  refine ⟨k,hk',hn,hz,fun f hf h₁ => ⟨ht k hk' he f hf ?_,?_⟩⟩
  · change energy Ω 1 f ≤ (r*t)^2 * _
    rwa [mul_pow,show r^2 = A from Real.sq_sqrt hA.le]
  refine (Plate.cut_gradient hΩ hf hk' hn hl).trans ?_
  rw [show L/(a/(r*t)) = L*r/a*t by field_simp]
  linarith only [h₁]

end Weyl.Packets
