module
public import TwoTermWeylLawLean.R9FiniteDifference

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Riesz
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Packets
variable {d : ℕ} {Ω D : Set (V d)} {T : Operator Ω} {S : Spectrum d}
  {w k : V d → ℝ} {r : ℝ}

theorem recover_count (hΩ : Domain Ω) (h : Realization Ω D T S)
    {C x : ℝ} (hC : 0 ≤ C) (hx : 4 ≤ x)
    (hb : ∀ u, x/2 ≤ u → |total h u - bulk d (vol Ω) u| ≤ C*u^(d+1))
    (c : Cut) :
    |count S.μ c 1 x - a d*vol Ω*x^d| ≤ loss d C (vol Ω)*x^(d-1)*Real.sqrt x := by
  have hp : 0 < x := by linarith
  have hr := Real.sqrt_pos.mpr hp
  have hs : Real.sqrt x ≤ x/2 := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  have hl : 0 ≤ x - Real.sqrt x := by linarith
  have hi := hb x (by linarith)
  have ht := difference hΩ hC (by linarith : 1 ≤ x) hp.le le_rfl
    (show x ≤ x+Real.sqrt x by linarith) (by ring) h hi (hb _ (by linarith))
  have hu := difference hΩ hC (by linarith : 1 ≤ x) hl (by linarith) le_rfl
    (by ring) h (hb _ (by linarith)) hi
  rw [abs_sub_le_iff]
  constructor
  · apply le_of_mul_le_mul_right _ (show 0 < (x+Real.sqrt x)^2-x^2 by nlinarith)
    linarith only [(bracket h c hp.le (show x < x+Real.sqrt x by linarith)).1,(abs_le.mp ht).2]
  apply le_of_mul_le_mul_right _ (show 0 < x^2-(x-Real.sqrt x)^2 by nlinarith)
  linarith only [(bracket h c hl (show x-Real.sqrt x < x by linarith)).2,(abs_le.mp hu).1]

theorem count_uniform (hΩ : Domain Ω) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ x : ℝ in atTop,
      ∀ {D : Set (V d)} {S : Spectrum d}, MeasurableSet D →
      Realization Ω D (constantOp Ω 0) S → ∀ c : Cut,
      |count S.μ c 1 x - a d*vol Ω*x^d| ≤ K*x^(d-1)*Real.sqrt x := by
  obtain ⟨C,hC,h⟩ := mixed_surface hΩ
  obtain ⟨u,hu⟩ := eventually_atTop.1 h
  have hv : 0 ≤ vol Ω := measureReal_nonneg
  have ha := coefficient_pos d
  refine ⟨loss d C (vol Ω),by unfold loss; positivity,?_⟩
  filter_upwards [eventually_ge_atTop 4,eventually_ge_atTop (2*u)] with x hx hu'
  intro D S hD hS c
  exact recover_count hΩ hS hC hx (fun r hr => hu r (by linarith) hD hS) c

theorem count_operator (hΩ : Domain Ω) (hD : MeasurableSet D)
    (ht : T.IsSymmetric) (hS : Realization Ω D T S) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ x : ℝ in atTop, ∀ c : Cut,
      |count S.μ c 1 x - a d*vol Ω*x^d| ≤ K*x^(d-1)*Real.sqrt x := by
  obtain ⟨C,hC,h⟩ := operator_surface hΩ hD ht hS
  obtain ⟨u,hu⟩ := eventually_atTop.1 h
  have hv : 0 ≤ vol Ω := measureReal_nonneg
  have ha := coefficient_pos d
  refine ⟨loss d C (vol Ω),by unfold loss; positivity,?_⟩
  filter_upwards [eventually_ge_atTop 4,eventually_ge_atTop (2*u)] with x hx hu'
  exact recover_count hΩ hS hC hx (fun r hr => hu r (by linarith))

end Weyl.Riesz
