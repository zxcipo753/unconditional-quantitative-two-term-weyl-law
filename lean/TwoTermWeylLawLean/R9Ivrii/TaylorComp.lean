module
public import TwoTermWeylLawLean.R9Ivrii.TaylorAlgebra
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! ## Centered substitution of the Taylor series of a smooth graph

The chain rule and induction on total degree identify the formal
substitution with the Taylor series of the actual composite. -/

@[expose] public section
noncomputable section
open Filter MvPowerSeries
open scoped Topology ContDiff
namespace Ivrii

variable {σ τ Z : Type} [Fintype τ] [DecidableEq τ]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x : Z} {F : (τ → ℝ) → ℝ} {G : Z → τ → ℝ}

def coordDir (i : τ) : τ → ℝ := Pi.single i 1

theorem sum_coordDir (u : τ → ℝ) : (∑ i, u i • coordDir i) = u := by
  ext j
  simp [Finset.sum_apply,coordDir,Pi.single_apply]

theorem dirDiff_comp (hF : ContDiffAt ℝ ∞ F (G x)) (hG : ContDiffAt ℝ ∞ G x) (a : Z) :
    dirDiff a (F ∘ G) =ᶠ[𝓝 x] fun y =>
      ∑ i, dirDiff (coordDir i) F (G y) * dirDiff a (fun z => G z i) y := by
  have hG' : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ G y :=
    ((hG.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono
      fun _ hy => hy.differentiableAt one_ne_zero
  filter_upwards [hG.continuousAt.eventually (eventually_diff_smooth hF),hG'] with y hf hg
  unfold dirDiff
  rw [fderiv_comp _ hf hg,ContinuousLinearMap.comp_apply]
  have he := congrArg (fderiv ℝ F (G y)) (sum_coordDir (fderiv ℝ G y a))
  rw [← he,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,mul_comm,fderiv_apply hg]
  rfl

omit [DecidableEq τ] in
theorem subst_center {a : τ → MvPowerSeries σ ℝ} (ha : ∀ i, constantCoeff (a i) = 0)
    (f : MvPowerSeries τ ℝ) : constantCoeff (subst a f) = constantCoeff f := by
  have hs := hasSubst_of_constantCoeff_zero ha
  have hz := constantCoeff_subst_eq_zero hs ha (f := f - C (constantCoeff f)) (by simp)
  rwa [subst_sub hs,subst_C,map_sub,constantCoeff_C,sub_eq_zero] at hz

variable [Fintype σ]

def taylorArgs (v : σ → Z) (x : Z) (G : Z → τ → ℝ) (i : τ) :=
  taylorAt v x (fun y => G y i) - C (G x i)

omit [DecidableEq τ] [Fintype τ] in
theorem taylorArgs_center (v : σ → Z) (x : Z) (G : Z → τ → ℝ) (i : τ) :
    constantCoeff (taylorArgs v x G i) = 0 := by
  rw [taylorArgs,map_sub,taylorAt_center,constantCoeff_C,sub_self]

theorem taylorAt_comp (v : σ → Z) (hF : ContDiffAt ℝ ∞ F (G x)) (hG : ContDiffAt ℝ ∞ G x) :
    taylorAt v x (F ∘ G) =
      subst (taylorArgs v x G) (taylorAt coordDir (G x) F) := by
  have h0 (f : (τ → ℝ) → ℝ) :
      constantCoeff (taylorAt v x (f ∘ G)) =
        constantCoeff (subst (taylorArgs v x G) (taylorAt coordDir (G x) f)) := by
    rw [subst_center (taylorArgs_center _ _ _),taylorAt_center,taylorAt_center]
    rfl
  have hs := hasSubst_of_constantCoeff_zero (taylorArgs_center v x G)
  have hg := contDiffAt_pi.mp hG
  apply eq_of_agreeThrough
  intro k
  induction k generalizing F with
  | zero => exact AgreeThrough.center (h0 _)
  | succ k ih =>
    apply AgreeThrough.succ (h0 _)
    intro j
    have h1 (i : τ) := (dirDiff_smooth hF (coordDir i)).comp x hG
    have h2 (i : τ) := dirDiff_smooth (hg i) (v j)
    rw [taylorAt_partial v (hF.comp _ hG),taylorAt_congr v (dirDiff_comp hF hG (v j)),
      Formal.subst_partial hs]
    have hsum := taylorAt_sum v Finset.univ (F := fun i y =>
      dirDiff (coordDir i) F (G y) * dirDiff (v j) (fun z => G z i) y)
      (fun i _ => (h1 i).mul (h2 i))
    rw [hsum]
    apply AgreeThrough.sum
    intro i _
    change AgreeThrough k (taylorAt v x (fun y =>
      (dirDiff (coordDir i) F ∘ G) y * dirDiff (v j) (fun z => G z i) y)) _
    rw [taylorAt_mul v (h1 i) (h2 i),taylorAt_partial _ hF,taylorArgs,map_sub,
      pderiv_C,sub_zero,taylorAt_partial _ (hg i)]
    exact (ih (dirDiff_smooth hF _)).mul (AgreeThrough.refl _ _)

end Ivrii
