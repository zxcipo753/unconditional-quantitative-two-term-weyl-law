module
public import TwoTermWeylLawLean.R6Packets
public import TwoTermWeylLawLean.R6Gap

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}

def power (h : BasisFor Ω D σ S) (φ : Func d) (ξ : V d) (I : Finset ℕ) :=
  ∑ i ∈ I, ‖locF (vec h i) φ ξ‖^2

theorem power_le (hΩ : Domain Ω) (h : BasisFor Ω D σ S)
    (hp : ContDiff ℝ ∞ φ) (ξ : V d) (I : Finset ℕ) :
    power h φ ξ I ≤ mass Ω φ :=
  ((packet_sum hΩ h hp ξ).summable.sum_le_tsum I (fun _ _ => sq_nonneg _)).trans_eq
    (packet_sum hΩ h hp ξ).tsum_eq

theorem power_step (hΩ : Domain Ω) (h : BasisFor Ω D σ S)
    (hp : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Ω) (ξ : V d) (I : Finset ℕ)
    {w : ℝ} (hw : 0 ≤ w) (he : ∀ j ∈ I, w * (1 + rho ξ) ≤ |rho ξ ^ 2 - S.μ j|) :
    w^2 * power h φ ξ I ≤ (d:ℝ) * ∑ i : Fin d,
      (2 * power h (partialAt i (partialAt i φ)) ξ I + 8 * power h (partialAt i φ) ξ I) := by
  unfold power
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  rw [Finset.sum_comm (s:=Finset.univ)]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [← mul_pow,← Finset.mul_sum]
  have hx := gap_step hΩ (interior hΩ h j) hp hs ξ (he j hj)
  exact (pow_le_pow_left₀ (mul_nonneg hw (norm_nonneg _)) hx 2).trans
    (square_sum (fun i => ‖locF (vec h j) (partialAt i (partialAt i φ)) ξ‖)
      (fun i => ‖locF (vec h j) (partialAt i φ) ξ‖))

/-- Every power of the distance to the characteristic sphere is available
in the sum over modes, without a factor counting the modes. -/
theorem decay (hΩ : Domain Ω) (h : BasisFor Ω D σ S) (n : ℕ)
    (hp : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ξ : V d) (I : Finset ℕ) (w : ℝ), 0 ≤ w →
      (∀ j ∈ I, w * (1 + rho ξ) ≤ |rho ξ ^ 2 - S.μ j|) →
      (w^2)^n * power h φ ξ I ≤ C := by
  induction n generalizing φ with
  | zero =>
    refine ⟨mass Ω φ,integral_nonneg fun _ => sq_nonneg _,fun ξ I _ _ _ => ?_⟩
    rw [pow_zero,one_mul]
    exact power_le hΩ h hp ξ I
  | succ n ih =>
    have hd (i : Fin d) := smooth_partial hp i
    have hds (i : Fin d) : tsupport (partialAt i φ) ⊆ Ω :=
      (tsupport_fderiv_apply_subset ℝ (axis i)).trans hs
    choose A ha ha' using fun i => ih (hd i) (hds i)
    choose B hb hb' using fun i => ih (smooth_partial (hd i) i)
      ((tsupport_fderiv_apply_subset ℝ (axis i)).trans (hds i))
    refine ⟨(d:ℝ) * ∑ i, (2 * B i + 8 * A i),mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ => add_nonneg (mul_nonneg (by norm_num) (hb i))
        (mul_nonneg (by norm_num) (ha i))),fun ξ I w hw he => ?_⟩
    rw [pow_succ,mul_assoc]
    refine (mul_le_mul_of_nonneg_left (power_step hΩ h hp hs ξ I hw he)
      (by positivity : 0 ≤ (w^2)^n)).trans ?_
    rw [mul_left_comm,Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)
    rw [mul_add,mul_left_comm _ 2,mul_left_comm _ 8]
    exact add_le_add (mul_le_mul_of_nonneg_left (hb' i ξ I w hw he) (by norm_num))
      (mul_le_mul_of_nonneg_left (ha' i ξ I w hw he) (by norm_num))

end Weyl.Packets
