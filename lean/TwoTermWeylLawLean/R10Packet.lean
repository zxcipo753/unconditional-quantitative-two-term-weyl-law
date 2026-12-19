module
public import TwoTermWeylLawLean.R10Commutator

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Fringe
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Packets
variable {d : ℕ} {Ω D : Set (V d)} {S : Spectrum d} {φ : Func d}


def derivativeTest (Ω : Set (V d)) (φ : Func d) (ξ : V d) : Data Ω :=
  WithLp.toLp 2 (fun a => match a with
    | none => 0
    | some i => test Ω (partialAt i φ * phase ξ))

theorem derivative_test (hΩ : Domain Ω) (h : BasisFor Ω D 0 S)
    (hp : ContDiff ℝ ∞ φ) (ξ : V d) (j : ℕ) :
    ⟪derivativeTest Ω φ ξ,data h j⟫ =
      ∑ i, locF (grad h j i) (partialAt i φ) ξ := by
  rw [PiLp.inner_apply,Fintype.sum_option,show derivativeTest Ω φ ξ none = 0 from rfl,
    inner_zero_left,zero_add]
  apply Finset.sum_congr rfl
  intro i _
  exact test_eq (bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1
    ((smooth_partial hp i).mul (phase_smooth ξ)).continuous) _

theorem derivative_norm (hΩ : Domain Ω) (hp : ContDiff ℝ ∞ φ) (ξ : V d) :
    ‖derivativeTest Ω φ ξ‖^2 = ∑ i, mass Ω (partialAt i φ) := by
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_option,show derivativeTest Ω φ ξ none = 0 from rfl,
    norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add]
  apply Finset.sum_congr rfl
  intro i _
  have hm : MemLp (partialAt i φ * phase ξ) 2 (dx Ω) :=
    bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 ((smooth_partial hp i).mul (phase_smooth ξ)).continuous
  change ‖test Ω (partialAt i φ * phase ξ)‖^2 = _
  rw [test_norm hm]
  simp [mass,phase,dx]

theorem directional (ξ : V d) (f : Fin d → ℂ) :
    ‖∑ i, symbol ξ i * f i‖ ≤ rho ξ * Real.sqrt (∑ i, ‖f i‖^2) := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖symbol ξ i‖)
    (fun i => ‖f i‖)
  rw [show (∑ i, ‖symbol ξ i‖^2) = rho ξ^2 from frequency_eq ξ] at hc
  have hr := rho_nonneg ξ
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact hc


end Weyl.Fringe
