module
public import TwoTermWeylLawLean.R6Budget
public import TwoTermWeylLawLean.R6Interior
public import TwoTermWeylLawLean.WindowWeights

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}

open Windows
variable {k j w : V d → ℝ}

theorem weighted_loss (hΩ : Domain Ω) {f : V d → ℝ} {M : ℝ}
    (hf : ∀ x, 0 ≤ f x) (h₁ : Integrable (fun x => w x^2 * f x) (dx Ω))
    (h₂ : Integrable (fun x => (w*j) x^2 * f x) (dx Ω))
    (h₃ : Integrable (fun x => k x^2 * f x) (dx Ω))
    (hm : ∀ x ∈ closure Ω, ‖w x‖ ≤ M)
    (hj : ∀ x ∈ Ω, 0 ≤ 1-j x^2 ∧ 1-j x^2 ≤ 4*k x^2) :
    |(∫ x, w x^2 * f x ∂dx Ω) - ∫ x, (w*j) x^2 * f x ∂dx Ω| ≤
      4*M^2*(∫ x, k x^2 * f x ∂dx Ω) := by
  rw [← integral_sub h₁ h₂,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae (h₁.sub h₂).abs
    (h₃.const_mul _) ?_)
  filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with x hx
  have hw : w x^2 ≤ M^2 := by
    simpa only [Real.norm_eq_abs,sq_abs] using
      pow_le_pow_left₀ (norm_nonneg _) (hm x (subset_closure hx)) 2
  rw [Pi.mul_apply,mul_pow,show w x^2*f x - w x^2*j x^2*f x =
    w x^2*(1-j x^2)*f x by ring,abs_of_nonneg
      (mul_nonneg (mul_nonneg (sq_nonneg _) (hj x hx).1) (hf x))]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul hw (hj x hx).2 (hj x hx).1
    (sq_nonneg _)) (hf x)).trans_eq (by ring)

theorem square_int (hΩ : Domain Ω) (hw : Continuous w) :
    Integrable (fun x => w x^2) (dx Ω) :=
  ((hw.pow 2).continuousOn.integrableOn_compact hΩ.2.2.2.1.isCompact_closure).mono_set
    subset_closure

theorem weight_compare (hΩ : Domain Ω) (h : BasisFor Ω D σ S)
    (hw : Continuous w) (hj : Continuous j) (hk : Continuous k) {M : ℝ}
    (hm : ∀ x ∈ closure Ω, ‖w x‖ ≤ M)
    (he : ∀ x ∈ Ω, 0 ≤ 1-j x^2 ∧ 1-j x^2 ≤ 4*k x^2) (t : ℝ) :
    |bulkTest Ω S (fun x => w x^2) t - bulkTest Ω S (fun x => (w*j) x^2) t| ≤
      4*M^2*bulkTest Ω S (fun x => k x^2) t ∧
    |(∫ x, w x^2 ∂dx Ω) - ∫ x, (w*j) x^2 ∂dx Ω| ≤ 4*M^2*(∫ x, k x^2 ∂dx Ω) := by
  have hwj : Continuous (w*j) := hw.mul hj
  constructor
  · exact weighted_loss hΩ (fun x => by
      rw [diagonal_finite .closed t x (finite_below h .closed t)]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (real_int hΩ h (hw.pow 2) t) (real_int hΩ h (hwj.pow 2) t)
      (real_int hΩ h (hk.pow 2) t) hm he
  simpa only [mul_one] using weighted_loss hΩ (f:=fun _ => 1) (fun _ => zero_le_one)
    ((square_int hΩ hw).mul_const 1) ((square_int hΩ hwj).mul_const 1)
    ((square_int hΩ hk).mul_const 1) hm he

end Weyl.Packets
