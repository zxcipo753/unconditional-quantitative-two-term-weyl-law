module
public import TwoTermWeylLawLean.R9Ivrii.GraphFrames
public import TwoTermWeylLawLean.R9Ivrii.ChartTangent
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! ## Infinitesimal line coordinates at an outgoing state

If both the slope and the intercept are stationary then each variation
is along the ray. The unit constraint kills the direction variation,
and transversality kills the position variation. -/

@[expose] public section
noncomputable section
open Filter Set Ivrii.Formal
open scoped Topology ContDiff RealInnerProductSpace
namespace Ivrii

variable {n : ℕ} {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {P u : Z → E (n+1)} {e : Axes n} {x : Z}

def lineCoords (e : Axes n) (P u : Z → E (n+1)) (x : Z) : Vars n → ℝ
  | .inl i => u x (e (some i)) / u x (e none)
  | .inr i => P x (e (some i)) - u x (e (some i)) / u x (e none) * P x (e none)

theorem lineCoords_smooth (hp : ContDiffAt ℝ ∞ P x) (hu : ContDiffAt ℝ ∞ u x)
    (he : u x (e none) ≠ 0) : ContDiffAt ℝ ∞ (lineCoords e P u) x := by
  apply contDiffAt_pi.mpr
  have hc (i : Fin n) := (coord_smooth hu (e (some i))).div (coord_smooth hu (e none)) he
  rintro (i|i)
  · exact hc i
  · exact (coord_smooth hp _).sub ((hc i).mul (coord_smooth hp _))

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
theorem lineCoords_dir (P : Z → E (n+1)) (he : u x (e none) ≠ 0) (i : Fin n) :
    u x (e (some i)) = lineCoords e P u x (.inl i) * u x (e none) :=
  (div_mul_cancel₀ _ he).symm

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
theorem lineCoords_point (e : Axes n) (P u : Z → E (n+1)) (x : Z) (i : Fin n) :
    P x (e (some i)) = lineCoords e P u x (.inr i) +
      lineCoords e P u x (.inl i) * P x (e none) :=
  (sub_add_cancel _ _).symm

theorem line_parallel {w z : E (n+1)} {c : Fin n → ℝ} (he : z (e none) ≠ 0)
    (hz : ∀ i, z (e (some i)) = c i * z (e none))
    (hw : ∀ i, w (e (some i)) = c i * w (e none)) : ∃ r : ℝ, w = r • z := by
  refine ⟨w (e none) / z (e none),?_⟩
  ext j
  obtain ⟨i,rfl⟩ := e.surjective j
  rw [PiLp.smul_apply,smul_eq_mul]
  cases i with
  | none => exact (div_mul_cancel₀ _ he).symm
  | some i => rw [hw,hz,mul_left_comm,div_mul_cancel₀ _ he]

theorem lineCoords_kernel (hp : ContDiffAt ℝ ∞ P x) (hu : ContDiffAt ℝ ∞ u x)
    (he : u x (e none) ≠ 0) (a : Z) (ha : fderiv ℝ (lineCoords e P u) x a = 0) :
    (∃ r : ℝ, fderiv ℝ P x a = r • u x) ∧ (∃ s : ℝ, fderiv ℝ u x a = s • u x) := by
  let c := lineCoords e P u
  have hc : DifferentiableAt ℝ c x := (lineCoords_smooth hp hu he).differentiableAt (by simp)
  have hc' (i : Vars n) := differentiableAt_pi.mp hc i
  have hz (i : Vars n) : fderiv ℝ (fun y => c y i) x a = 0 := by
    rw [fderiv_apply hc,ContinuousLinearMap.comp_apply,show fderiv ℝ c x a = 0 from ha,map_zero]
  have dp := hp.differentiableAt (by simp)
  have du := hu.differentiableAt (by simp)
  have hP := (coord_smooth hp (e none)).differentiableAt (by simp)
  have hU := (coord_smooth hu (e none)).differentiableAt (by simp)
  constructor
  · apply line_parallel he (lineCoords_dir P he)
    intro i
    have hv : (fun y => P y (e (some i))) =ᶠ[𝓝 x]
        fun y => c y (.inr i) + c y (.inl i) * P y (e none) :=
      Eventually.of_forall fun y => lineCoords_point e P u y i
    have hmul : DifferentiableAt ℝ (fun y => c y (.inl i) * P y (e none)) x :=
      (hc' _).mul hP
    rw [← coord_derivative dp,hv.fderiv_eq,fderiv_fun_add (hc' _) hmul,
      fderiv_fun_mul (hc' _) hP,add_apply,add_apply,hz,
      smul_apply,smul_apply,hz,
      coord_derivative dp,smul_zero,add_zero,zero_add,smul_eq_mul]
  · apply line_parallel he (lineCoords_dir P he)
    intro i
    have hv : (fun y => u y (e (some i))) =ᶠ[𝓝 x]
        fun y => c y (.inl i) * u y (e none) := by
      filter_upwards [hU.continuousAt.eventually_ne he] with y hy
      exact lineCoords_dir P hy i
    rw [← coord_derivative du,hv.fderiv_eq,fderiv_fun_mul (hc' _) hU,add_apply,
      smul_apply,smul_apply,hz,
      coord_derivative du,smul_zero,add_zero,smul_eq_mul]

end Ivrii
