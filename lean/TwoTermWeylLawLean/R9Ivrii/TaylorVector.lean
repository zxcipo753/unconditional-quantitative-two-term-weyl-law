module
public import TwoTermWeylLawLean.R9Ivrii.TaylorFlat
public import TwoTermWeylLawLean.R9Ivrii.Frames
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! ## Euclidean vector Taylor series and the dot product -/

@[expose] public section
noncomputable section
open Filter MvPowerSeries
open scoped Topology ContDiff RealInnerProductSpace
namespace Ivrii

variable {d : ℕ} {σ Z : Type} [Fintype σ] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x : Z} {p u : Z → E d} {s : Z → ℝ}

def vectorTaylor (v : σ → Z) (x : Z) (p : Z → E d) : Fin d → MvPowerSeries σ ℝ :=
  fun j => taylorAt v x (fun y => p y j)

theorem coord_smooth (hp : ContDiffAt ℝ ∞ p x) (i : Fin d) :
    ContDiffAt ℝ ∞ (fun y => p y i) x :=
  (contDiffAt_piLp 2).mp hp i

def coordLinear (i : Fin d) : E d →L[ℝ] ℝ := PiLp.proj 2 (fun _ => ℝ) i

theorem coord_derivative (hp : DifferentiableAt ℝ p x) (i : Fin d) (a : Z) :
    fderiv ℝ (fun y => p y i) x a = fderiv ℝ p x a i := by
  change fderiv ℝ (coordLinear i ∘ p) x a = _
  rw [fderiv_comp _ (coordLinear i).differentiableAt hp,(coordLinear i).fderiv]
  rfl

theorem vectorTaylor_flat {f g : Z → State d} (v : σ → Z) (L : State d →L[ℝ] E d)
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (hn : ∀ k, iteratedFDeriv ℝ k (fun y => f y - g y) x = 0) :
    vectorTaylor v x (L ∘ f) = vectorTaylor v x (L ∘ g) := by
  funext i
  exact taylorAt_eq_of_flat v ((coordLinear i).comp L) hf hg hn

theorem vectorTaylor_congr (v : σ → Z) (he : p =ᶠ[𝓝 x] u) :
    vectorTaylor v x p = vectorTaylor v x u := by
  funext i
  exact taylorAt_congr v (he.fun_comp (fun a => a i))

theorem vectorTaylor_add (v : σ → Z) (hp : ContDiffAt ℝ ∞ p x) (hu : ContDiffAt ℝ ∞ u x) :
    vectorTaylor v x (fun y => p y + u y) = vectorTaylor v x p + vectorTaylor v x u := by
  funext i
  exact taylorAt_add v (coord_smooth hp i) (coord_smooth hu i)

theorem vectorTaylor_sub (v : σ → Z) (hp : ContDiffAt ℝ ∞ p x) (hu : ContDiffAt ℝ ∞ u x) :
    vectorTaylor v x (fun y => p y - u y) = vectorTaylor v x p - vectorTaylor v x u := by
  funext i
  exact taylorAt_sub v (coord_smooth hp i) (coord_smooth hu i)

theorem vectorTaylor_smul (v : σ → Z) (hs : ContDiffAt ℝ ∞ s x) (hp : ContDiffAt ℝ ∞ p x) :
    vectorTaylor v x (fun y => s y • p y) = taylorAt v x s • vectorTaylor v x p := by
  funext i
  exact taylorAt_mul v hs (coord_smooth hp i)

theorem inner_eq_sum_real (p u : E d) : ⟪p,u⟫ = ∑ i, p i * u i := by
  rw [real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct]

theorem taylorAt_inner (v : σ → Z) (hp : ContDiffAt ℝ ∞ p x) (hu : ContDiffAt ℝ ∞ u x) :
    taylorAt v x (fun y => ⟪p y,u y⟫) = vectorTaylor v x p ⬝ᵥ vectorTaylor v x u := by
  simp only [inner_eq_sum_real]
  rw [taylorAt_sum v Finset.univ (F := fun i y => p y i * u y i)
    (fun i _ => (coord_smooth hp i).mul (coord_smooth hu i))]
  exact Finset.sum_congr rfl fun i _ => taylorAt_mul v (coord_smooth hp i) (coord_smooth hu i)

theorem vectorTaylor_unit (v : σ → Z) (hu : ContDiffAt ℝ ∞ u x)
    (he : ∀ᶠ y in 𝓝 x, ‖u y‖ = 1) : vectorTaylor v x u ⬝ᵥ vectorTaylor v x u = 1 := by
  have hh : (fun y => ⟪u y,u y⟫) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [he] with y hy
    rw [real_inner_self_eq_norm_sq,hy,one_pow]
  rw [← taylorAt_inner v hu hu,taylorAt_congr v hh,taylorAt_const,map_one]

theorem vectorTaylor_reflection (v : σ → Z) {w N : Z → E d}
    (hu : ContDiffAt ℝ ∞ u x) (hw : ContDiffAt ℝ ∞ w x) (hN : ContDiffAt ℝ ∞ N x)
    (he : ∀ᶠ y in 𝓝 x, ⟪N y,N y⟫ • (u y - w y) = (2 * ⟪u y,N y⟫) • N y) :
    (vectorTaylor v x N ⬝ᵥ vectorTaylor v x N) • (vectorTaylor v x u - vectorTaylor v x w) =
      (2 * (vectorTaylor v x u ⬝ᵥ vectorTaylor v x N)) • vectorTaylor v x N := by
  have hh := vectorTaylor_congr v (show (fun y => ⟪N y,N y⟫ • (u y - w y)) =ᶠ[𝓝 x]
    (fun y => (2 * ⟪u y,N y⟫) • N y) from he)
  rw [vectorTaylor_smul v (hN.inner ℝ hN) (hu.sub hw),
    vectorTaylor_smul v (contDiffAt_const.mul (hu.inner ℝ hN)) hN,
    taylorAt_mul v contDiffAt_const (hu.inner ℝ hN),taylorAt_const,map_ofNat,
    taylorAt_inner v hu hN,taylorAt_inner v hN hN,vectorTaylor_sub v hu hw] at hh
  exact hh

end Ivrii
