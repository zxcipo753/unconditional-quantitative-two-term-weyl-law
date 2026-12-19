module
public import TwoTermWeylLawLean.R6Interior

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}

theorem root_tail (hΩ : Domain Ω) (h : BasisFor Ω D σ S)
    (hp : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ), 1 ≤ t → ∀ (ξ : V d) (I : Finset ℕ),
      (∀ j ∈ I, (S.μ j ≤ t^2 ∧ t ≤ rho ξ) ∨ (t^2 ≤ S.μ j ∧ rho ξ ≤ t)) →
      √(power h φ ξ I) ≤ C * kernel d (radius t) ‖ξ‖ := by
  let n := d-1+2
  obtain ⟨C,hC,hc⟩ := decay hΩ h n hp hs
  have hm : 0 ≤ mass Ω φ := integral_nonneg fun _ => sq_nonneg _
  refine ⟨2^n * √(C + mass Ω φ),by positivity,fun t ht ξ I he => ?_⟩
  let w := |‖ξ‖-radius t|
  have hw : 0 ≤ w := abs_nonneg _
  have hn : 0 ≤ power h φ ξ I := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold kernel
  rw [mul_one_div,le_div_iff₀ (by positivity),mul_comm]
  change (1+w)^n * √(power h φ ξ I) ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hn,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ C + mass Ω φ),
    ← pow_mul,Nat.mul_comm, pow_mul,← pow_mul (2:ℝ),Nat.mul_comm n,pow_mul]
  rcases le_total w 1 with hw'|hw'
  · exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by nlinarith : (1+w)^2 ≤ (2:ℝ)^2) _)
      ((power_le hΩ h hp ξ I).trans (le_add_of_nonneg_left hC)) hn (by positivity)
  have hg := hc ξ I w hw (fun j hj => (mul_le_mul_of_nonneg_right
    (distance_le ξ t) (add_nonneg zero_le_one (rho_nonneg ξ))).trans
      (crossing (rho_nonneg ξ) ht (he j hj)))
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by nlinarith : (1+w)^2 ≤ 2^2*w^2) n) hn).trans ?_
  rw [mul_pow (2^2:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (hg.trans (le_add_of_nonneg_right hm)) (by positivity)

end Weyl.Packets
