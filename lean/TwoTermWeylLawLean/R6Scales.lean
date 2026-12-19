module
public import TwoTermWeylLawLean.R6Variance

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}


variable {w : V d → ℝ} {T r : ℕ → ℝ}

def tested (S : Spectrum d) (w : V d → ℝ) (c : Cut) (T r : ℕ → ℝ) (n : ℕ) (x : V d) :=
  w x * residual S c (T n) x / (T n)^(d-1) * r n

theorem summable_test (hΩ : Domain Ω) (h : BasisFor Ω D σ S)
    (hw : ContDiff ℝ ∞ w) (hs : tsupport w ⊆ Ω) (c : Cut)
    (ht : ∀ n, 1 ≤ T n) (hr : Summable fun n => (r n)^2) :
    (∀ n, Integrable (fun x => (tested S w c T r n x)^2) (dx Ω)) ∧
      Summable (fun n => ∫ x, (tested S w c T r n x)^2 ∂dx Ω) := by
  obtain ⟨B,hB,hb⟩ := local_L2 hΩ h hw hs
  constructor
  · intro n
    exact square_int hΩ (((localized hΩ h hw hs c (T n)).continuous.div_const _).mul continuous_const)
  refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
    (hr.mul_left (B^2))
  intro n
  have hp := zero_lt_one.trans_le (ht n)
  have he := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hb c _ (ht n)) 2
  rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),mul_pow] at he
  simp only [tested,mul_pow,div_pow,integral_mul_const,integral_div]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact (div_le_iff₀ (by positivity)).mpr (by simpa only [mul_pow] using he)

end Weyl.Packets
