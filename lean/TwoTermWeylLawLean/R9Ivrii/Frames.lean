module
public import TwoTermWeylLawLean.R9Ivrii.Ball
public import TwoTermWeylLawLean.R9Ivrii.Submersion
import Mathlib.Tactic.Linarith

/-! ## Fixed incidence on the unit ball as a regular Gram level -/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped RealInnerProductSpace ENNReal
namespace Ivrii.Ball

variable {d : ℕ} {z : State d}

theorem state_rank (d : ℕ) : Module.finrank ℝ (State d) = 2*d := by
  rw [(WithLp.prodContinuousLinearEquiv 2 ℝ (E d) (E d)).toLinearEquiv.finrank_eq,
    Module.finrank_prod, finrank_euclideanSpace_fin, two_mul]

def location (d : ℕ) : State d →L[ℝ] E d :=
  (ContinuousLinearMap.fst ℝ (E d) (E d)).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (E d) (E d)).toContinuousLinearMap
def direction (d : ℕ) : State d →L[ℝ] E d :=
  (ContinuousLinearMap.snd ℝ (E d) (E d)).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (E d) (E d)).toContinuousLinearMap

def gram (z : State d) : ℝ × ℝ × ℝ := (‖pos z‖ ^ 2, ‖vel z‖ ^ 2, ⟪pos z, vel z⟫)

theorem gram_derivative (z : State d) :
    ∃ D : State d →L[ℝ] ℝ × ℝ × ℝ, HasStrictFDerivAt gram D z ∧
      ∀ a b, D (state a b) =
        (2 * ⟪pos z, a⟫, 2 * ⟪vel z, b⟫, ⟪pos z, b⟫ + ⟪a, vel z⟫) := by
  have hp := (location d).hasStrictFDerivAt (x := z)
  have hv := (direction d).hasStrictFDerivAt (x := z)
  have hx := (hasStrictFDerivAt_norm_sq (pos z)).comp z hp
  have hy := (hasStrictFDerivAt_norm_sq (vel z)).comp z hv
  refine ⟨_, hx.prodMk (hy.prodMk (hp.inner ℝ hv)), ?_⟩
  intro a b
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    two_smul, two_mul]
  rfl

theorem gram_rank (hp : ‖pos z‖ = 1) (hv : ‖vel z‖ = 1)
    (hc : incidence z ^ 2 ≠ 1) :
    ∃ D : State d →L[ℝ] ℝ × ℝ × ℝ, HasStrictFDerivAt gram D z ∧ Function.Surjective D := by
  obtain ⟨D, hd, he⟩ := gram_derivative z
  refine ⟨D, hd, ?_⟩
  rintro ⟨a, b, c⟩
  let r := (c + incidence z * (a/2 + b/2)) / (1 - incidence z ^ 2)
  have hr : r * (1 - incidence z ^ 2) = c + incidence z * (a/2 + b/2) :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr hc.symm)
  let v := vel z + incidence z • pos z
  have hxp : ⟪pos z, v⟫ = 0 := by
    dsimp [v, incidence]
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hp]
    ring
  have hxv : ⟪v, vel z⟫ = 1 - incidence z ^ 2 := by
    dsimp [v, incidence]
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv]
    ring
  refine ⟨state ((a/2) • pos z + r • v) ((b/2) • vel z), ?_⟩
  rw [he, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    hxp, real_inner_smul_right, real_inner_self_eq_norm_sq, hp,
    real_inner_self_eq_norm_sq, hv, real_inner_smul_right, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, hxv, hr]
  unfold incidence
  congr 1
  · ring
  · congr 1 <;> ring

def faces (d : ℕ) (c : ℝ) : Set (State d) :=
  {z | z ∈ sectionSpace (table d) ∧ incidence z = c}

theorem face_bounds (d : ℕ) {c : ℝ} (hc : c ^ 2 ≠ 1) :
    DimensionBounds (2*d-3) (faces d c) := by
  have he : ∀ z ∈ faces d c, gram z = (1,1,-c) := by
    rintro z ⟨hz, rfl⟩
    obtain ⟨hp, hv, _⟩ := section_iff.mp hz
    simp only [gram, hp, hv, incidence, neg_neg, one_pow]
  have h := regular_level_bounds he (by
    rintro z ⟨hz, rfl⟩
    exact gram_rank (section_iff.mp hz).1 hz.2.1 hc)
  simpa only [state_rank, Module.finrank_prod, Module.finrank_self] using h

end Ivrii.Ball
