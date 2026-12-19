module
public import TwoTermWeylLawLean.R7SpectralTail

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ ψ : Func d}

/-- Multipliers of order t on the characteristic sphere with at most
quadratic growth in its distance. -/
def Moderate (g : ℝ → V d → ℝ) : Prop :=
  (∀ t, Continuous (g t)) ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 1 ≤ t → ∀ ξ,
    |g t ξ| ≤ B * t * (1+|‖ξ‖-radius t|)^2

theorem moderate_gap :
    Moderate (d:=d) (fun t ξ => t^2 - rho ξ^2) := by
  refine ⟨fun t => by unfold rho; fun_prop,
    2 * Real.pi * (2 + 2*Real.pi),by positivity,fun t ht ξ => ?_⟩
  have hr := rho_nonneg ξ
  have he : |t-rho ξ| = 2*Real.pi*|‖ξ‖-radius t| := by
    rw [abs_sub_comm,← abs_of_pos (by positivity : 0 < 2*Real.pi),← abs_mul,mul_sub,radius_eq]
    rfl
  dsimp only
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (by linarith : 0 ≤ t+rho ξ),he]
  let y := |‖ξ‖-radius t|
  have hy : 0 ≤ y := abs_nonneg _
  have hx : rho ξ - t ≤ 2*Real.pi*y := by
    unfold y
    rw [← he,abs_sub_comm]
    exact le_abs_self _
  have hu : t+rho ξ ≤ (2+2*Real.pi)*t*(1+y) := by
    have h1 : 0 ≤ (2*Real.pi)*(t*y-y) := mul_nonneg (by positivity) (by nlinarith)
    nlinarith [mul_nonneg Real.pi_pos.le (by linarith : 0 ≤ t)]
  refine (mul_le_mul hu (mul_le_mul_of_nonneg_left (show y ≤ 1+y by linarith)
    (by positivity : 0 ≤ 2 * Real.pi)) (by positivity) (by have : 0 < t := zero_lt_one.trans_le ht; positivity)).trans_eq ?_
  unfold y
  ring

theorem kernel_cancel (r x : ℝ) (d : ℕ) :
    (1+|x-r|)^2 * (kernel d r x)^2 ≤ kernel d r x := by
  have hp : 0 < kernel d r x := by unfold kernel; positivity
  rw [sq (kernel _ _ _),← mul_assoc]
  apply mul_le_of_le_one_left hp.le
  rw [kernel,mul_one_div,div_le_one (by positivity)]
  exact pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) (by omega)

end Weyl.Packets
