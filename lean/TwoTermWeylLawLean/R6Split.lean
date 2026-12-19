module
public import TwoTermWeylLawLean.R6Leakage

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}


def spill (h : BasisFor Ω D σ S) (c : Cut) (t : ℝ) :=
  ∫ ξ in (ball (0 : V d) (radius t))ᶜ, density h 1 c t ξ

def hole (h : BasisFor Ω D σ S) (c : Cut) (t : ℝ) :=
  ∫ ξ in ball (0 : V d) (radius t), mass Ω 1 - density h 1 c t ξ

theorem split (hΩ : Domain Ω) (h : BasisFor Ω D σ S) (c : Cut) {t : ℝ} (ht : 1 ≤ t) :
    spill h c t - hole h c t = count S.μ c 1 t - a d * vol Ω * t^d ∧
    spill h c t + hole h c t = leakage h c t := by
  have hi := (defect_energy hΩ h (φ:=1) contDiff_const c ht).1
  let U := ball (0 : V d) (radius t)
  have ho (ξ) (hx : ξ ∉ U) : defect h 1 c t ξ = density h 1 c t ξ := by
    rw [defect,flat,indicator_of_notMem hx,sub_zero]
  have hn (ξ) (hx : ξ ∈ U) : defect h 1 c t ξ = -(mass Ω 1 - density h 1 c t ξ) := by
    rw [defect,flat,indicator_of_mem hx,neg_sub]
  have hu : MeasurableSet U := measurableSet_ball
  constructor
  · rw [← signed hΩ h c ht,← integral_add_compl hu hi,add_comm,sub_eq_add_neg,
      hole,← integral_neg]
    exact congrArg₂ (· + ·) (setIntegral_congr_fun hu.compl ho).symm
      (setIntegral_congr_fun hu hn).symm
  rw [leakage,← integral_add_compl hu hi.abs]
  conv_rhs => rw [add_comm]
  refine congrArg₂ (· + ·) (setIntegral_congr_fun hu.compl ?_) (setIntegral_congr_fun hu ?_)
  · intro ξ hx
    dsimp only
    rw [ho ξ hx,abs_of_nonneg (show 0 ≤ density h 1 c t ξ from
      Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  intro ξ hx
  dsimp only
  rw [hn ξ hx,abs_neg,abs_of_nonneg (show 0 ≤ mass Ω 1 - density h 1 c t ξ from
    sub_nonneg.mpr (power_le hΩ h (φ:=1) contDiff_const ξ (finite_below h c t).toFinset))]

end Weyl.Packets
