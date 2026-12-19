module
public import TwoTermWeylLawLean.R8TrialColumns
public import TwoTermWeylLawLean.R8Layer

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Windows Module

variable {d n : ℕ} {Ω : Set (V d)} {S : Spectrum d} {f g k : Func d}

theorem column_count (hΩ : Domain Ω) {u : Fin n → Func d}
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (ho : Orthonormal ℂ (fun i => ambient Ω (u i)))
    (hk : ContDiff ℝ ∞ k) (hz : ∀ y ∈ frontier Ω, k y = 0)
    {C H ε t : ℝ} (hc : 0 < C) (hh : 0 < H) (he : 0 < ε) (ht : 0 < t)
    (hm : ∀ i, ε ≤ C * mass Ω (k * u i)) (hg : ∀ i, energy Ω 1 (k * u i) ≤ H*t^2) :
    (n:ℝ) ≤ (C*(2*a d*(√(2*C*H/ε))^d)/ε) * mass Ω k * t^d := by
  let R := √(2*C*H/ε)
  have hr : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hr' : R^2 * ε = 2*C*H := by
    rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ he.ne']
  have hv := trial_columns hΩ hu ho hk hz (mul_pos hr ht)
  have h1 : (n:ℝ)*ε ≤ C * ∑ i, mass Ω (k * u i) := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← Finset.mul_sum] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hm i)
  have h2 : (∑ i, energy Ω 1 (k * u i)) ≤ n*(H*t^2) := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hg i)
  change _ ≤ C*(2*a d*R^d)/ε * mass Ω k * t^d
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ he]
  apply le_of_mul_le_mul_left _ (show 0 < (R*t)^2 by positivity)
  rw [mul_pow R t d] at hv
  linarith only [mul_le_mul_of_nonneg_left hv hc.le,mul_le_mul_of_nonneg_left h1
    (sq_nonneg (R*t)),mul_le_mul_of_nonneg_left h2 hc.le,
    congrArg (fun z : ℝ => z*t^2*n) hr']

end Weyl.Packets
