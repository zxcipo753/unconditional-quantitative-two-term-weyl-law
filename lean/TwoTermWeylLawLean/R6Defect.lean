module
public import TwoTermWeylLawLean.R6CrossTail
public import TwoTermWeylLawLean.R6Leading

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}


def residual (S : Spectrum d) (c : Cut) (t : ℝ) (x : V d) :=
  diagonal S c t x - a d * t^d

theorem defect_energy (hΩ : Domain Ω) (h : BasisFor Ω D σ S)
    (hp : ContDiff ℝ ∞ φ) (c : Cut) {t : ℝ} (ht : 1 ≤ t) :
    Integrable (defect h φ c t) ∧
    Integrable (fun x => ‖φ x‖^2 * residual S c t x) (dx Ω) ∧
    (∫ ξ, defect h φ c t ξ) = ∫ x, ‖φ x‖^2 * residual S c t x ∂dx Ω := by
  obtain ⟨hi,he⟩ := density_energy hΩ h hp c t
  obtain ⟨hj,hf⟩ := flat_integral (lt_of_lt_of_le (by decide) hΩ.1) (mass Ω φ) ht
  have hx : Integrable (fun x => ‖φ x‖^2 * diagonal S c t x) (dx Ω) := by
    simp only [diagonal_finite c t _ (finite_below h c t),Finset.mul_sum]
    exact integrable_finsetSum _ fun j _ => (packet_energy hΩ h hp j).2.1
  have hy := (square_int hΩ hp.continuous.norm).mul_const (a d * t^d)
  simp only [defect,residual,mul_sub]
  refine ⟨hi.sub hj,hx.sub hy,?_⟩
  rw [integral_sub hi hj,integral_sub hx hy,he,hf,integral_mul_const,mass]
  ring

end Weyl.Packets
