module
public import TwoTermWeylLawLean.R7MeanL2
public import TwoTermWeylLawLean.R6Samples

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}


variable {w : V d → ℝ} {T r : ℕ → ℝ}

def meanTest (h : BasisFor Ω D σ S) (w : V d → ℝ) (c : Cut) (T r : ℕ → ℝ) (n : ℕ) (x : V d) :=
  w x * meanError h c (T n) x / (T n)^d * r n

theorem mean_test_summable (hΩ : Domain Ω) (h : BasisFor Ω D σ S)
    (hw : ContDiff ℝ ∞ w) (hs : tsupport w ⊆ Ω) (c : Cut)
    (ht : ∀ n, 1 ≤ T n) (hr : Summable fun n => (r n)^2) :
    (∀ n, Integrable (fun x => (meanTest h w c T r n x)^2) (dx Ω)) ∧
      Summable (fun n => ∫ x, (meanTest h w c T r n x)^2 ∂dx Ω) := by
  obtain ⟨B,hB,hb⟩ := mean_L2 hΩ h hw hs
  constructor
  · intro n
    exact square_int hΩ (((error_smooth hΩ h hw hs c (T n)).continuous.div_const _).mul continuous_const)
  refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
    (hr.mul_left (B^2))
  intro n
  have hp := zero_lt_one.trans_le (ht n)
  have he := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hb c _ (ht n)) 2
  rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),mul_pow] at he
  simp only [meanTest,mul_pow,div_pow,integral_mul_const,integral_div]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact (div_le_iff₀ (by positivity)).mpr (by simpa only [mul_pow] using he)

theorem mean_samples (hΩ : Domain Ω) (h : BasisFor Ω D σ S) (c : Cut)
    (ht : ∀ n, 1 ≤ T n) (hr : Summable fun n => (r n)^2) :
    ∀ᵐ x ∂dx Ω, Summable (fun n => (meanError h c (T n) x / (T n)^d * r n)^2) := by
  obtain ⟨w,hw,he⟩ := exhaust hΩ
  have hf (i) : ∀ᵐ x ∂dx Ω, Summable (fun n => (meanTest h (w i) c T r n x)^2) := by
    obtain ⟨hi,hh⟩ := mean_test_summable hΩ h (hw i).1 (hw i).2 c ht hr
    exact square_ae hi hh
  filter_upwards [ae_all_iff.mpr hf,ae_restrict_mem hΩ.2.2.1.measurableSet] with x hx hx'
  obtain ⟨i,hi⟩ := he x hx'
  simpa only [meanTest,hi,one_mul] using hx i


end Weyl.Packets
