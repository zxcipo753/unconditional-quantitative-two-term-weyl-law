module
public import TwoTermWeylLawLean.R9Ivrii.NonCircularWord
public import TwoTermWeylLawLean.R9Ivrii.QuadricTaylor

/-! ## Lifting a local polynomial boundary equation and its regularity -/

@[expose] public section
noncomputable section
open Filter Set MvPowerSeries Ivrii.Formal Ivrii.Formal.NullArc
open scoped Topology ContDiff
namespace Ivrii

variable {n : ℕ} {Ω : Set (E (n+1))}
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x : Z} {P : Z → E (n+1)}

def NonCircularPatch (Ω : Set (E (n+1))) (p : E (n+1)) : Prop :=
  ∃ F : MvPolynomial (Axis n) ℝ, NonCircular F ∧
    NullArc.gradient F (fun i => p i) ≠ 0 ∧
    ∀ᶠ y in 𝓝 p, y ∈ frontier Ω → MvPolynomial.aeval (fun i => y i) F = 0

theorem expand_polynomial (F : MvPolynomial (Axis n) ℝ) (v : Vars n → Z)
    (hp : ContDiffAt ℝ ∞ P x) :
    Expands v x (fun y => MvPolynomial.aeval (fun i => P y i) F)
      (MvPolynomial.aeval (vectorTaylor v x P) F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.aeval_C]; exact Expands.const c
  | add f g hf hg => simp only [map_add]; exact hf.add hg
  | mul_X f i hf =>
    simp only [map_mul,MvPolynomial.aeval_X]
    exact hf.mul ⟨coord_smooth hp _,rfl⟩

theorem NonCircularPatch.lift (hg : NonCircularPatch Ω (P x)) (v : Vars n → Z)
    (hp : ContDiffAt ℝ ∞ P x) (hb : ∀ᶠ y in 𝓝 x, P y ∈ frontier Ω) :
    RegularMark (vectorTaylor v x P) := by
  obtain ⟨F,hF,hn,hz⟩ := hg
  refine ⟨F,hF,?_,?_⟩
  · have he : (fun y => MvPolynomial.aeval (fun i => P y i) F) =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [hp.continuousAt.eventually hz,hb] with y hy hy'
      exact hy hy'
    rw [← (expand_polynomial F v hp).2,taylorAt_congr v he,taylorAt_zero]
  · intro he
    apply hn
    funext i
    have hh := congrArg constantCoeff (congrFun he i)
    change constantCoeff (MvPolynomial.aeval (vectorTaylor v x P) (MvPolynomial.pderiv i F)) =
      constantCoeff 0 at hh
    rw [← (expand_polynomial _ v hp).2,taylorAt_center,map_zero] at hh
    exact hh

end Ivrii
