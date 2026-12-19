module
public import TwoTermWeylLawLean.R8Pairing
public import TwoTermWeylLawLean.R8ResidualBound

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Riesz
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

def gapVector (hS : Realization Ω D T S) (hR : Realization Ω D U R)
    (t : ℝ) (j : ℕ) : Space Ω :=
  ((t^2-R.μ j:ℝ):ℂ) • modeVector hR j -
    ∑ i ∈ lowSet hS .strict t, ((min (t^2-R.μ j) (t^2-S.μ i):ℝ):ℂ) •
      ⟪modeVector hS i,modeVector hR j⟫ • modeVector hS i

theorem gap_estimate (hΩ : Domain Ω) (ht : T.IsSymmetric) (hu : U.IsSymmetric)
    (hS : Realization Ω D T S) (hR : Realization Ω D U R) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop, ∀ j ∈ lowSet hR .strict t,
      ‖gapVector hS hR t j‖^2 ≤ C*t*(‖T-U‖*‖wallVector hR j‖)^2 := by
  obtain ⟨G,hg⟩ := bounded_trace hΩ
  obtain ⟨a,A,ha,hA,hc⟩ := mixed_form hΩ hg D T ht
  obtain ⟨C,hC,htr⟩ := multiplicative_trace hΩ
  obtain ⟨c,hl⟩ := spectrum_floor hΩ hu hR
  have hd := hS.decomposition hΩ hg ha
  let J := entry G D
  let u := fun i => insertField hΩ hg (hS.1 i).1.choose
  have hz : Tendsto (fun t : ℝ => t^2) atTop atTop := tendsto_pow_atTop (by decide)
  refine ⟨3*C,by positivity,?_⟩
  filter_upwards [hz.eventually (eventually_ge_atTop a),hz.eventually (eventually_ge_atTop c),
    eventually_gt_atTop 0] with t ha' hc' hp
  intro j hj
  let y := insertField hΩ hg (hR.1 j).1.choose
  let x := residual J S.μ u (lowSet hS .strict t) (t^2) (R.μ j) y
  have hj' : R.μ j < t^2 := (hR.finite .strict t).mem_toFinset.mp hj
  have hg' : gapVector hS hR t j = J x := by
    simp only [x,residual,matched,map_sub,map_sum,map_smul]
    rfl
  rw [hg']
  obtain ⟨h₁,h₂⟩ := residual_bound hd hc hA
    (I:=lowSet hS .strict t) (fun i => (hS.finite .strict t).mem_toFinset.mpr)
    (fun _ => in_low hS .strict t) y hj' ha' (sq_nonneg _) (by linarith [hl j])
  have h₃ : ‖wallMap G D x‖^2 ≤ C * ‖x‖ * ‖J x‖ := htr ⟨_,hg (toBulk G D x)⟩
  exact trace_cost hp hC (norm_nonneg _) ((sq_nonneg _).trans h₁) h₁ h₂ h₃
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (test_change hΩ hg ha hR j x)

end Weyl.Riesz
