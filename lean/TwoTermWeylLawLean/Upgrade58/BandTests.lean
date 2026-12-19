module
public import TwoTermWeylLawLean.Upgrade58.FixedIncrement
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet Real Asymptotics

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}


def bulkTest (Ω : Set (V d)) (S : Spectrum d) (w : V d → ℝ) (r : ℝ) :=
  ∫ x, w x * diagonal S .closed r x ∂dx Ω

def BandTests (Ω : Set (V d)) (S : Spectrum d) : Prop :=
  ∀ w : V d → ℝ, ContDiff ℝ ∞ w → (∀ x, w x ∈ Icc (0:ℝ) 1) → ∀ s : ℝ, 0 < s →
    Tendsto (fun r : ℝ => (bulkTest Ω S w (r+s) - bulkTest Ω S w (r-s)) / r^(d-1))
      atTop (𝓝 ((a d * (∫ x, w x ∂dx Ω)) * (2*d*s)))

theorem real_weight {w : V d → ℝ}
    (h : WeightedLaw Ω D S .closed (fun y => (w y : ℂ))) :
    twoTerms d (bulkTest Ω S w) (a d * (∫ x, w x ∂dx Ω))
      (b d * ((∫ x in frontier Ω \ D, w x ∂area Ω) - ∫ x in D, w x ∂area Ω)) := by
  have hc : (fun r : ℝ => ((bulkTest Ω S w r - a d * (∫ x, w x ∂dx Ω) * r^d -
      b d * ((∫ x in frontier Ω \ D, w x ∂area Ω) - ∫ x in D, w x ∂area Ω) *
      r^(d-1) : ℝ) : ℂ)) =o[atTop] (fun r : ℝ => r^(d-1)) := by
    refine IsLittleO.congr' h (Eventually.of_forall fun r => ?_) (EventuallyEq.refl ..)
    simp only [bulkTest,← Complex.ofReal_mul,integral_complex_ofReal]
    push_cast
    ring
  exact isLittleO_iff.mpr fun ε hε => by
    simpa only [Complex.norm_real] using isLittleO_iff.mp hc hε

theorem tests_of_weighted (hd : 1 ≤ d)
    (h : ∀ ψ, ContDiff ℝ ∞ ψ → WeightedLaw Ω D S .closed ψ) : BandTests Ω S := by
  intro w hw _ s _
  exact (real_weight (w := w) (h _ (Complex.ofRealCLM.contDiff.comp hw))).band hd s

end Weyl.Upgrade58.NonlocalRobinTraceNorm

