module
public import TwoTermWeylLawLean.R6Variance
public import TwoTermWeylLawLean.R5Rise

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}


open Windows
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {f : ℕ → X → ℝ}

theorem square_ae (hf : ∀ i, Integrable (fun x => (f i x)^2) μ)
    (hs : Summable fun i => ∫ x, (f i x)^2 ∂μ) :
    ∀ᵐ x ∂μ, Summable (fun i => (f i x)^2) := by
  have hm i := (hf i).aemeasurable
  have h (i) : ∫⁻ x, ENNReal.ofReal ((f i x)^2) ∂μ =
      ENNReal.ofReal (∫ x, (f i x)^2 ∂μ) :=
    ofReal_integral_eq_lintegral_ofReal (hf i) (Eventually.of_forall fun x => sq_nonneg _) |>.symm
  have hn : (∫⁻ x, ∑' i, ENNReal.ofReal ((f i x)^2) ∂μ) ≠ ⊤ := by
    rw [lintegral_tsum (fun i => (hm i).ennreal_ofReal),funext h]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg fun _ => sq_nonneg _) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum (fun i => (hm i).ennreal_ofReal)) hn] with x hx
  exact (ENNReal.summable_toReal hx.ne).congr fun i => ENNReal.toReal_ofReal (sq_nonneg _)

theorem square_rises (hf : ∀ i, Integrable (fun x => (f i x)^2) μ)
    (hs : Summable fun i => ∫ x, (f i x)^2 ∂μ) : Rises μ f 0 := by
  intro e he
  refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun _ => le_max_right _ _) ?_
    ((hs.comp_injective (show Function.Injective (fun i : ℕ => i+1) from Nat.succ_injective)).div_const e)
  intro i
  simp only [Function.comp_apply,← integral_div]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => le_max_right _ _) ((hf _).div_const e)
  filter_upwards with x
  refine max_le (le_trans (sub_le_self _ (le_max_right _ _)) ?_) (by positivity)
  rw [excess,sub_zero]
  refine max_le ((le_div_iff₀ he).mpr ?_) (by positivity)
  nlinarith [sq_nonneg (|f (i+1) x|-e),sq_abs (f (i+1) x), mul_nonneg (abs_nonneg (f (i+1) x)) he.le]

end Weyl.Packets
