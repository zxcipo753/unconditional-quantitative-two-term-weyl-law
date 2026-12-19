module
public import TwoTermWeylLawLean.R6Radial
public import TwoTermWeylLawLean.R6Decay

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}

def radius (t : ℝ) := t / (2 * Real.pi)

theorem radius_le {t : ℝ} (ht : 1 ≤ t) : radius t ≤ t :=
  div_le_self (by linarith) (by linarith [Real.pi_gt_three])

theorem radius_eq (t : ℝ) : 2 * Real.pi * radius t = t :=
  mul_div_cancel₀ _ (by positivity)

theorem distance_le (ξ : V d) (t : ℝ) : |‖ξ‖-radius t| ≤ |rho ξ-t| := by
  have hh : rho ξ-t = 2 * Real.pi * (‖ξ‖-radius t) := by
    rw [mul_sub,radius_eq]; rfl
  rw [hh,abs_mul,abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])

theorem tails (hΩ : Domain Ω) (h : BasisFor Ω D σ S)
    (hp : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ), 1 ≤ t → ∀ (ξ : V d) (I : Finset ℕ),
      (∀ j ∈ I, (S.μ j ≤ t^2 ∧ t ≤ rho ξ) ∨ (t^2 ≤ S.μ j ∧ rho ξ ≤ t)) →
      power h φ ξ I ≤ C * kernel d (radius t) ‖ξ‖ := by
  let n := d-1+2
  obtain ⟨C,hC,hc⟩ := decay hΩ h n hp hs
  have hm : 0 ≤ mass Ω φ := integral_nonneg fun _ => sq_nonneg _
  refine ⟨2^n * (C + mass Ω φ),by positivity,fun t ht ξ I he => ?_⟩
  let w := |‖ξ‖-radius t|
  have hw : 0 ≤ w := abs_nonneg _
  have hn : 0 ≤ power h φ ξ I := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold kernel
  rw [mul_one_div,le_div_iff₀ (by positivity),mul_comm]
  change (1+w)^n * power h φ ξ I ≤ _
  rcases le_total w 1 with hw'|hw'
  · exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith : 1+w ≤ 2) _)
      ((power_le hΩ h hp ξ I).trans (le_add_of_nonneg_left hC)) hn (by positivity)
  have hg := hc ξ I w hw (fun j hj => (mul_le_mul_of_nonneg_right
    (distance_le ξ t) (add_nonneg zero_le_one (rho_nonneg ξ))).trans
      (crossing (rho_nonneg ξ) ht (he j hj)))
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by nlinarith : 1+w ≤ 2*w^2) n) hn).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hg.trans (le_add_of_nonneg_right hm)) (by positivity)

end Weyl.Packets
