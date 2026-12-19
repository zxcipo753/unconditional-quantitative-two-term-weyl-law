module
public import TwoTermWeylLawLean.R9Ivrii.TaylorAgree
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! ## Algebra of smooth Taylor expansions

The product rule is proved one total degree at a time. Thus there is no
analytic continuation or convergence assumption. -/

public section
noncomputable section
open Filter MvPowerSeries
open scoped Topology ContDiff
namespace Ivrii

variable {σ Z : Type} [Fintype σ] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x : Z} {f g : Z → ℝ}

theorem eventually_diff_smooth (hf : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  ((hf.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono
    fun _ hy => hy.differentiableAt one_ne_zero

theorem taylorAt_zero (v : σ → Z) (x : Z) : taylorAt v x (fun _ => 0) = 0 := by
  have he (l : List σ) : mixed v l (fun _ => 0) = (fun _ => 0) := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [mixed,show dirDiff (v i) (fun _ => 0) = (fun _ => 0) by ext; simp [dirDiff],ih]
  ext d
  rw [taylorAt_coeff,he,zero_div,coeff_zero]

theorem taylorAt_const (v : σ → Z) (x : Z) (r : ℝ) :
    taylorAt v x (fun _ => r) = C r := by
  apply pderiv.ext
  · intro i
    rw [taylorAt_partial v contDiffAt_const,pderiv_C,
      show dirDiff (v i) (fun _ => r) = (fun _ => 0) by ext; simp [dirDiff],taylorAt_zero]
  · rw [taylorAt_center,constantCoeff_C]

theorem taylorAt_add (v : σ → Z) (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    taylorAt v x (fun y => f y + g y) = taylorAt v x f + taylorAt v x g := by
  apply eq_of_agreeThrough
  intro k
  induction k generalizing f g with
  | zero => apply AgreeThrough.center; simp only [taylorAt_center,map_add]
  | succ k ih =>
    apply AgreeThrough.succ
    · simp only [taylorAt_center,map_add]
    intro i
    have he : dirDiff (v i) (fun y => f y + g y) =ᶠ[𝓝 x]
        (fun y => dirDiff (v i) f y + dirDiff (v i) g y) := by
      filter_upwards [eventually_diff_smooth hf,eventually_diff_smooth hg] with y hf' hg'
      unfold dirDiff
      rw [fderiv_fun_add hf' hg']
      rfl
    rw [taylorAt_partial v (hf.add hg),taylorAt_congr v he,map_add,
      taylorAt_partial v hf,taylorAt_partial v hg]
    exact ih (dirDiff_smooth hf _) (dirDiff_smooth hg _)

theorem taylorAt_mul (v : σ → Z) (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    taylorAt v x (fun y => f y * g y) = taylorAt v x f * taylorAt v x g := by
  apply eq_of_agreeThrough
  intro k
  induction k generalizing f g with
  | zero => apply AgreeThrough.center; simp only [taylorAt_center,map_mul]
  | succ k ih =>
    apply AgreeThrough.succ
    · simp only [taylorAt_center,map_mul]
    intro i
    have he : dirDiff (v i) (fun y => f y * g y) =ᶠ[𝓝 x]
        (fun y => f y * dirDiff (v i) g y + g y * dirDiff (v i) f y) := by
      filter_upwards [eventually_diff_smooth hf,eventually_diff_smooth hg] with y hf' hg'
      unfold dirDiff
      rw [fderiv_fun_mul hf' hg']
      rfl
    have hdf := dirDiff_smooth hf (v i)
    have hdg := dirDiff_smooth hg (v i)
    rw [taylorAt_partial v (hf.mul hg),taylorAt_congr v he,
      taylorAt_add v (hf.mul hdg) (hg.mul hdf),Derivation.leibniz,
      taylorAt_partial v hf,taylorAt_partial v hg]
    exact (ih hf hdg).add (ih hg hdf)

theorem taylorAt_neg (v : σ → Z) (hf : ContDiffAt ℝ ∞ f x) :
    taylorAt v x (fun y => - f y) = -taylorAt v x f := by
  have he := taylorAt_mul v (f := fun _ => (-1 : ℝ)) contDiffAt_const hf
  simpa only [neg_one_mul,taylorAt_const,map_neg,map_one] using he

theorem taylorAt_sub (v : σ → Z) (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    taylorAt v x (fun y => f y - g y) = taylorAt v x f - taylorAt v x g := by
  simp only [sub_eq_add_neg,taylorAt_add v hf hg.neg,taylorAt_neg v hg]

theorem taylorAt_sum (v : σ → Z) {ι : Type} (s : Finset ι) {F : ι → Z → ℝ}
    (hf : ∀ i ∈ s, ContDiffAt ℝ ∞ (F i) x) :
    taylorAt v x (fun y => ∑ i ∈ s, F i y) = ∑ i ∈ s, taylorAt v x (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [taylorAt_zero]
  | @insert a s ha ih =>
    have h := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hs : ContDiffAt ℝ ∞ (fun y => ∑ i ∈ s, F i y) x := by
      exact ContDiffAt.sum h
    simp only [Finset.sum_insert ha,taylorAt_add v (hf a (Finset.mem_insert_self _ _)) hs,ih h]

end Ivrii
