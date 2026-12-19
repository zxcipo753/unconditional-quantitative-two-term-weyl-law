module
public import TwoTermWeylLawLean.R7Cancellation
public import TwoTermWeylLawLean.R7BallMoment

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ ψ : Func d}

def localMean (h : BasisFor Ω D σ S) (φ : Func d) (c : Cut) (t : ℝ) :=
  ∑ j ∈ (finite_below h c t).toFinset, (t^2-S.μ j) * mass Ω (φ * (S.φ j).f)

theorem mean_energy (hΩ : Domain Ω) (h : BasisFor Ω D σ S) (hp : ContDiff ℝ ∞ φ)
    (c : Cut) (t : ℝ) :
    Integrable (rieszDensity h φ c t) ∧
    (∫ ξ, rieszDensity h φ c t ξ) = localMean h φ c t := by
  have hi (j : ℕ) (_ : j ∈ (finite_below h c t).toFinset) :=
    (packet_energy hΩ h hp j).1.const_mul (t^2-S.μ j)
  refine ⟨integrable_finsetSum _ hi,?_⟩
  unfold rieszDensity localMean
  rw [integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul,(packet_energy hΩ h hp j).2.2,mass]
  simp only [Pi.mul_apply,norm_mul,mul_pow]

/-- A full power beyond the surface scale for the interior first Riesz
mean. No billiard condition or boundary regularity of the modes is used. -/
theorem interior_mean (hΩ : Domain Ω) (h : BasisFor Ω D σ S)
    (hp : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c : Cut, ∀ t : ℝ, 1 ≤ t →
      |localMean h φ c t - 2 / ((d:ℝ)+2) * a d * mass Ω φ * t^(d+2)| ≤ C*t^d := by
  obtain ⟨C,hC,hc⟩ := cancellation hΩ h hp hs
  refine ⟨C,hC,fun c t ht => ?_⟩
  obtain ⟨hi,he⟩ := mean_energy hΩ h hp c t
  obtain ⟨hj,hf⟩ := riesz_flat (d:=d) (lt_of_lt_of_le (by decide) hΩ.1) (mass Ω φ) ht
  have hh := (hc c t ht).2
  rwa [integral_sub hi hj,he,hf] at hh

end Weyl.Packets
