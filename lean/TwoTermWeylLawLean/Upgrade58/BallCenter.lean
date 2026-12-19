module

public import TwoTermWeylLawLean.DirichletBasis
public import TwoTermWeylLawLean.Upgrade58.BallEvaluation
public import TwoTermWeylLawLean.Upgrade58.Diameter
public import TwoTermWeylLawLean.Upgrade58.Maximal

@[expose] public section
noncomputable section

open Set Real
open scoped ENNReal

namespace Weyl

/-- The exceptional point of the Dirichlet unit ball in dimension three. -/
theorem centerE : CenterE :=
  Ball.center_iff_basis.mpr (Dirichlet.basis Ball.unit_domain)

namespace Upgrade58

/-- Section 16.5, with existence and both frequency conventions. -/
theorem ball_center :
    Spectral Ball.U (frontier Ball.U) 0 fun S =>
      (∀ c, ¬ LocalLaw S c 0 ∧ maximal S c 0 = ⊤) ∧
      (∀ t : ℝ, 0 ≤ t →
        diagonal S .closed t 0 = π / 2 * ∑ j ∈ Finset.range (⌊t / π⌋₊ + 1), (j : ℝ) ^ 2 ∧
        diagonal S .strict t 0 = π / 2 * ∑ j ∈ Finset.range ⌈t / π⌉₊, (j : ℝ) ^ 2) ∧
      ∀ k, let t := Ball.freq k
        diagonal S .closed t 0 - a 3 * t ^ 3 = t ^ 2 / (4 * π) + t / 12 ∧
        diagonal S .strict t 0 - a 3 * t ^ 3 = -(t ^ 2 / (4 * π)) + t / 12 ∧
        diagonal S .closed t 0 - diagonal S .strict t 0 = t ^ 2 / (2 * π) :=
  ⟨centerE.1, fun S hs => ⟨fun c => ⟨centerE.2 S hs c,ball_center_infinite hs c⟩,
    fun _ ht => ⟨Ball.center_count hs ht,Ball.center_count_strict hs ht⟩,
    Ball.center_remainders hs⟩⟩

end Upgrade58
end Weyl
