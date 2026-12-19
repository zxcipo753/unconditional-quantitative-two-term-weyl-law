module

public import TwoTermWeylLawLean.JetReversal
public import TwoTermWeylLawLean.JetLineForm
public import TwoTermWeylLawLean.JetSymmetry

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Jet

open Variation

variable {d k j : ℕ}

/-- In fact the normal equation at just the first vertex suffices.
The rank hypotheses and the higher equations are not used. -/
theorem two_infeasible (hd : 2 ≤ d) (hj : 2 ≤ j) : ¬ feasible d 2 j := by
  rintro ⟨T,ha,hb,hu,hc,hs,ht,hz,hi,he⟩
  obtain ⟨hp,hl,h₁,hn,hL,_,_⟩ := he 1 ⟨le_rfl,by decide⟩
  obtain ⟨hq,hm,h₂,_,hM,_,_⟩ := he 2 ⟨by decide,le_rfl⟩
  simp only [show (1 : ℕ) ≠ 2 by decide,ite_false] at h₁
  simp only [ite_true] at h₂
  obtain ⟨hu₀,hU₀⟩ := hu 0 (by decide)
  obtain ⟨hu₁,hU₁⟩ := hu 1 (by decide)
  obtain ⟨hu₂,hU₂⟩ := hu 2 le_rfl
  have hpos : 1 ≤ j := by omega
  have hr := reversal_derivative hpos hu₁.smooth hu₂.smooth hq.smooth hp.smooth
    hl.smooth hm.smooth hU₁ hU₂ h₁ h₂ hL hM
  have hJ : ContDiff ℝ ∞ (T.jump 1) := hu₀.smooth.sub hu₁.smooth
  have hdJ (x : Lines d) : fderiv ℝ (T.jump 1) 0 x = (2 : ℝ) • fderiv ℝ (T.u 0) 0 x := by
    have hj' := (first_test hu₀.smooth x).sub (first_test hu₁.smooth x)
    obtain ⟨D,hD,hx⟩ := hj'
    change HasFDerivAt (T.jump 1) D 0 at hD
    rw [hD.fderiv,hx,hr x,hc.fst hpos,sub_neg_eq_add,two_smul]
  obtain ⟨x,y,hxy⟩ := line_asymmetry hd hpos hu₀.smooth hp.smooth ha.smooth hb.smooth
    hs ht hU₀ hz hi
  have H := normal_symmetry hp.smooth hJ hj hn x y
  rw [hdJ,hdJ,real_inner_smul_left,real_inner_smul_left] at H
  exact hxy (mul_left_cancel₀ two_ne_zero H)

theorem two_failure (hd : 2 ≤ d) : 2 ∈ failures d 2 :=
  ⟨by decide,two_infeasible hd le_rfl⟩

end Jet
end Weyl
