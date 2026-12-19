module
public import TwoTermWeylLawLean.R10Near
public import TwoTermWeylLawLean.R10Far

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Fringe
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Packets
variable {d : ℕ} {Ω D : Set (V d)} {S : Spectrum d} {φ : Func d}


def factor (r : ℝ) := 1 + Real.log (1+r)

theorem factor_one {r : ℝ} (hr : 0 ≤ r) : 1 ≤ factor r :=
  le_add_of_nonneg_right (Real.log_nonneg (by linarith))

theorem leakage_log (hΩ : Domain Ω) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ r : ℝ in atTop,
      ∀ {D : Set (V d)} {S : Spectrum d}, MeasurableSet D →
      ∀ (h : BasisFor Ω D 0 S) (c : Cut), leakage h c r ≤ K*r^(d-1)*factor r := by
  obtain ⟨A,hA,ha⟩ := near hΩ
  obtain ⟨B,hB,hb⟩ := far hΩ
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [hb,eventually_ge_atTop 1] with r he hr
  intro D S hD h c
  have hp : 0 < r := by linarith
  have hh := (defect_energy hΩ h (φ:=1) contDiff_const c hr).1.abs
  unfold leakage
  rw [← integral_add_compl (measurableSet_ball (x:=(0:V d)) (ε:=2*radius r)) hh]
  refine (add_le_add (ha h c r hr) (he hD h c)).trans ?_
  have hl : 0 ≤ Real.log (1+r) := Real.log_nonneg (by linarith)
  unfold factor
  linarith only [show 0 ≤ A*r^(d-1) by positivity,show 0 ≤ B*r^(d-1)*Real.log (1+r) by positivity]

/-- Both endpoint conventions, with constants independent of the essential set. -/
theorem count_log (hΩ : Domain Ω) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ r : ℝ in atTop,
      ∀ {D : Set (V d)} {S : Spectrum d}, MeasurableSet D →
      BasisFor Ω D 0 S → ∀ c : Cut,
        |count S.μ c 1 r - a d*vol Ω*r^d| ≤ K*r^(d-1)*factor r := by
  obtain ⟨K,hK,hk⟩ := leakage_log hΩ
  refine ⟨K,hK,?_⟩
  filter_upwards [hk,eventually_ge_atTop 1] with r he hr
  intro D S hD h c
  rw [← signed hΩ h c hr]
  exact abs_integral_le_integral_abs.trans (he hD h c)


end Weyl.Fringe
