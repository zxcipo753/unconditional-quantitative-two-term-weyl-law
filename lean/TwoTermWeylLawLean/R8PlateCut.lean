module
public import TwoTermWeylLawLean.R8HessianLoss
public import TwoTermWeylLawLean.R8PlateIntegral

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Windows Module

variable {d n : ℕ} {Ω : Set (V d)} {S : Spectrum d} {f g k : Func d}

theorem gradient_integral (hΩ : Domain Ω) (hf : ContDiff ℝ ∞ f) :
    Integrable (fun x => ‖f x‖^2+2*gradSq f x) (dx Ω) ∧
    (∫ x, ‖f x‖^2+2*gradSq f x ∂dx Ω) = mass Ω f + 2*energy Ω 1 f := by
  have hi {g : Func d} (hg : ContDiff ℝ ∞ g) :=
    (bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 hg.continuous).norm.integrable_sq
  have hg : Integrable (gradSq f) (dx Ω) :=
    integrable_finsetSum _ fun i _ => hi (smooth_partial hf i)
  refine ⟨(hi hf).add (hg.const_mul _),?_⟩
  rw [integral_add (hi hf) (hg.const_mul _),integral_const_mul,Clamped.energy_one hΩ hf]
  unfold gradSq
  rw [integral_finsetSum _ (fun i _ => hi (smooth_partial hf i))]
  rfl

variable {α s : ℝ}

theorem plate_cut (hΩ : Domain Ω) (ha : -1 / ((d:ℝ)-1) < α) (hb : α < 1)
    (hs : 0 < s) (hk : ContDiff ℝ ∞ k) (hn : ∀ x ∈ Ω, ‖k x‖^2 ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ f : Func d, ContDiff ℝ ∞ f →
      plateEnergy Ω α (k*f) ≤
        (1+s)*plateEnergy Ω α f + B*(mass Ω f + 2*energy Ω 1 f) := by
  obtain ⟨C,hC,h⟩ := hessian_loss hΩ hk
  let D := |1-α|+|α| * d
  have hD : 0 ≤ D := by unfold D; positivity
  let B := (1+s)/s * D * C
  refine ⟨B,by unfold B; positivity,fun f hf => ?_⟩
  obtain ⟨hi,he⟩ := plate_integral hΩ hf α
  obtain ⟨hj,hj'⟩ := plate_integral (f:=k*f) hΩ (hk.mul hf) α
  obtain ⟨hg,hg'⟩ := gradient_integral hΩ hf
  rw [← he,← hj',← hg',← integral_const_mul,← integral_const_mul,
    ← integral_add (hi.const_mul _) (hg.const_mul _)]
  refine integral_mono_ae hj ((hi.const_mul _).add (hg.const_mul _)) ?_
  filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with x hx
  let v := coordJet (k*f) x 2 - k x • coordJet f x 2
  have hh := plateQ_young hΩ.1 ha hb hs (k x • coordJet f x 2) v
  rw [show k x • coordJet f x 2 + v = coordJet (k*f) x 2 from add_sub_cancel _ _,
    plateQ_scale] at hh
  refine hh.trans (add_le_add (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
    (plateQ_nonneg hΩ.1 ha hb _) (hn x hx)) (by positivity)) ?_)
  have ht := (plateQ_upper α v).trans (mul_le_mul_of_nonneg_left (h f hf x hx) hD)
  exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (1+s)/s)).trans_eq
    (by unfold B D; ring)

end Weyl.Packets
