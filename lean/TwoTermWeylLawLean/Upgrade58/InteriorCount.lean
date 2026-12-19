module
public import TwoTermWeylLawLean.Upgrade58.ShellDensity
public import TwoTermWeylLawLean.Upgrade58.ShellCount
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet Real Asymptotics

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}


theorem tests_of_local (hΩ : Domain Ω) {σ : V d → ℝ} (hs : BasisFor Ω D σ S)
    (hc : mixedRemainder Ω D S .closed =o[atTop] (fun t : ℝ => t^(d-1)))
    (hl : ∀ᵐ x ∂dx Ω, LocalLaw S .closed x) : BandTests Ω S := by
  have := finite_dx hΩ.2.2.2.1
  intro w hw hb s hp
  let A := a d * (2*d*s)
  have mul {f : V d → ℝ} (hi : Integrable f (dx Ω)) :
      Integrable (fun x => w x * f x) (dx Ω) := by
    refine hi.mono (hw.continuous.aestronglyMeasurable.mul hi.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (hb x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb x).2
  have he := shell_l1 hΩ hs hc hl hp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun r => ?_) he
  have h₁ : (bulkTest Ω S w (r+s) - bulkTest Ω S w (r-s))/r^(d-1) =
      ∫ x, w x * density S s r x ∂dx Ω := by
    unfold bulkTest density
    rw [← integral_sub (mul (diag_integrable hs _)) (mul (diag_integrable hs _)),
      ← integral_div]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  have h₂ : a d * (∫ x, w x ∂dx Ω) * (2*d*s) = ∫ x, w x * A ∂dx Ω := by
    rw [integral_mul_const]; unfold A; ring
  rw [h₁,h₂,← integral_sub (mul (density_integrable hs _ _)) (mul (integrable_const A))]
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    ((mul (density_integrable hs _ _)).sub (mul (integrable_const A))).norm
    ((density_integrable hs _ _).sub (integrable_const A)).abs ?_)
  intro x
  change ‖w x * density S s r x - w x * A‖ ≤ |density S s r x - A|
  rw [← mul_sub,norm_mul,Real.norm_eq_abs,abs_of_nonneg (hb x).1,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (hb x).2

theorem count_of_local (hΩ : Domain Ω) (hD : MeasurableSet D)
    (hs : BasisFor Ω D 0 S)
    (hc : mixedRemainder Ω D S .closed =o[atTop] (fun t : ℝ => t^(d-1)))
    (hl : ∀ᵐ x ∂dx Ω, LocalLaw S .closed x)
    (ht : U.IsSymmetric) (hR : Realization Ω D U R) (c : Cut) :
    mixedRemainder Ω D R c =o[atTop] (fun t : ℝ => t^(d-1)) := by
  have hw := small_of_tests hΩ ((constantOp_iff hD 0).mpr hs) hc
    (tests_of_local hΩ hs hc hl)
  exact hw.count_law hΩ ht hc hR c

end Weyl.Upgrade58.NonlocalRobinTraceNorm

