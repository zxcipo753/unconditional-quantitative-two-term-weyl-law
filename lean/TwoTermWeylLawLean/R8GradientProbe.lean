module
public import TwoTermWeylLawLean.R8TrialProbes

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Windows Module

variable {d n : ℕ} {Ω : Set (V d)} {S : Spectrum d} {f g k : Func d}

variable {α c r t : ℝ}

theorem grad_probe (hΩ : Domain Ω) (hf : ContDiff ℝ ∞ f) (hc : 0 < c)
    (hco : c * energy Ω 2 f ≤ plateEnergy Ω α f)
    (he : plateEnergy Ω α f ≤ t^4 * mass Ω f)
    (hr : 0 < r) (ht : 0 < t)
    (hg : ∀ i, (r*t)^2 * mass Ω (partialAt i f) ≤ energy Ω 1 (partialAt i f)) :
    energy Ω 1 f ≤ (1/(c*r^2))*t^2 * mass Ω f := by
  have hh : (r*t)^2 * energy Ω 1 f ≤ energy Ω 2 f := by
    rw [Clamped.energy_one hΩ hf,Plate.hessian hΩ hf,Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => hg i)
  apply le_of_mul_le_mul_left _ (show 0 < c*(r*t)^2 by positivity)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hh hc.le).trans (hco.trans (he.trans_eq ?_))
  field_simp

theorem gradient_trap (hΩ : Domain Ω) (hS : BasisFor Ω (frontier Ω) 0 S)
    (ha : -1 / ((d:ℝ)-1) < α) (hb : α < 1) {δ : ℝ} (hd : 0 < δ) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ t : ℝ in atTop, ∃ k : Func d, ContDiff ℝ ∞ k ∧
      ∀ f : Func d, ContDiff ℝ ∞ f → plateEnergy Ω α f ≤ t^4 * mass Ω f →
        (∀ i, ∀ j ∈ below S .closed (δ*t), pair Ω (k*partialAt i f) (S.φ j).f = 0) →
        energy Ω 1 f ≤ A*t^2 * mass Ω f := by
  obtain ⟨c,hc,hco⟩ := Plate.coercive hΩ ha hb
  obtain ⟨F,hF,h⟩ := Plate.spectral_probe hΩ hS
  let r := δ/F
  have hr : 0 < r := by unfold r; positivity
  refine ⟨1/(c*r^2),by positivity,?_⟩
  filter_upwards [(tendsto_id.const_mul_atTop hr).eventually h,eventually_gt_atTop 0] with t ht hp
  obtain ⟨k,hk,hk'⟩ := ht
  refine ⟨k,hk,fun f hf he hg => grad_probe hΩ hf hc (hco _ hf) he hr hp fun i =>
    hk' _ (smooth_partial hf i) ?_⟩
  change ∀ j ∈ below S .closed (F*(r*t)), _
  rw [← mul_assoc,show F*r=δ from mul_div_cancel₀ _ hF.ne']
  exact hg i

end Weyl.Packets
