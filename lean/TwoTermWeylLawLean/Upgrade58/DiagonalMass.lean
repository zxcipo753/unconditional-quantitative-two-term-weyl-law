module
public import TwoTermWeylLawLean.Upgrade58.FamilyTrace
public import TwoTermWeylLawLean.Upgrade58.CumulativeWeighted
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet Real Asymptotics

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}


theorem diagonal_mass (hΩ : Domain Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Set (V d)) (T : Operator Ω) (S : Spectrum d)
      (hS : Realization Ω D T S) (I : Finset ℕ) (M : ℝ), 0 ≤ M →
      (∀ᵐ x ∂dx Ω, ∑ i ∈ I, ‖(S.φ i).f x‖^2 ≤ M) →
      bandMass hS I ≤ C*M := by
  obtain ⟨C,hC,h⟩ := family_trace hΩ
  refine ⟨C,hC,fun D T S hS I M hM hm => ?_⟩
  let v := fun i => (⟨_,mem_traceGraph hΩ (hS.1 i).1.choose.1⟩ : traceGraph Ω)
  have ha : ∀ᵐ x ∂dx Ω, ∀ i, (v i).val.1 none x = (S.φ i).f x := by
    exact ae_all_iff.mpr fun i => (hS.1 i).1.choose.1.1.coeFn_toLp
  apply h v I _ hM
  filter_upwards [ha,hm] with x hx hx'
  simp only [hx]
  exact hx'

def BulkGrowth (Ω : Set (V d)) (S : Spectrum d) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ᶠ r : ℝ in atTop, ∀ᵐ x ∂dx Ω,
    diagonal S .closed r x ≤ A*r^d

theorem BulkGrowth.cumulative (hΩ : Domain Ω) (hS : Realization Ω D T S)
    (h : BulkGrowth Ω S) : Cumulative hS := by
  obtain ⟨A,hA,ha⟩ := h
  obtain ⟨C,hC,h⟩ := diagonal_mass hΩ
  refine ⟨C*A,by positivity,?_⟩
  filter_upwards [ha,eventually_gt_atTop 0] with r hr hp
  rw [mul_assoc]
  refine h D T S hS _ _ (by positivity) ?_
  filter_upwards [hr] with x hx
  rw [diagonal_finite _ _ _ (hS.finite _ _)] at hx
  exact hx

theorem bulk_window (hΩ : Domain Ω) (hS : Realization Ω D T S)
    {A : ℝ} (hA : 0 ≤ A) (ha : ∀ n : ℕ, ∀ I : Finset ℕ,
      (∀ i ∈ I, ⌊√(S.μ i)⌋₊ = n) → ∀ᵐ x ∂dx Ω,
        ∑ i ∈ I, ‖(S.φ i).f x‖^2 ≤ A*(1+n)^(d-1)) : UnitWindow hS := by
  obtain ⟨C,hC,h⟩ := diagonal_mass hΩ
  refine ⟨C*A,by positivity,fun n I hi => ?_⟩
  rw [mul_assoc]
  exact h D T S hS I _ (by positivity) (ha n I hi)

theorem cumulative_of_bulk (hΩ : Domain Ω) (hD : MeasurableSet D)
    (hs : BasisFor Ω D 0 S) (hb : BulkGrowth Ω S)
    (h : ∀ ψ, ContDiff ℝ ∞ ψ → WeightedLaw Ω D S .closed ψ) :
    CumulativeData Ω D := by
  have hS := (constantOp_iff hD 0).mpr hs
  exact ⟨S,hS,hb.cumulative hΩ hS,h⟩

end Weyl.Upgrade58.NonlocalRobinTraceNorm

