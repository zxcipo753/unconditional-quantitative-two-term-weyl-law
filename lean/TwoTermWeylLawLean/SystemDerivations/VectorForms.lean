module
public import TwoTermWeylLawLean.SystemDerivations.VectorBands

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Classical Topology ComplexInnerProductSpace

namespace Weyl.VectorWall
open Boundary SystemDerivations Upgrade58.NonlocalRobinTraceNorm

variable {d rank : ℕ} {Ω : Set (V d)} {base changed : Frame Ω rank}
  {projection : FullSpec.MatrixProjection Ω rank} {radius freq width : ℝ}
  {natural : Realizes projection 0 base}

structure CommonForm (radius : ℝ) (natural : Realizes projection 0 base) where
  space : Type
  [group : NormedAddCommGroup space]
  [product : InnerProductSpace ℂ space]
  inclusion : space →L[ℂ] Bulk Ω rank
  trace : space →L[ℂ] Surface Ω rank
  modes : ℕ → space
  constant : ℝ
  positive : 0 ≤ constant
  vector : ∀ index, inclusion (modes index) = base.vector index
  wall : ∀ index, trace (modes index) = traceMode natural index
  reference : Decomposition inclusion (ContinuousLinearMap.id ℂ space)
    (fun index => base.μ index + 1) modes
  multiplicative : ∀ field, ‖trace field‖ ^ 2 ≤ constant * ‖field‖ * ‖inclusion field‖
  smoothed : SmoothedBoundaryTrace d base.μ trace modes
  shifted : ∀ operator : Term Ω rank, operator.IsSymmetric → ‖operator‖ ≤ radius →
    ∀ changed, ∀ realized : Realizes projection operator changed,
      ∃ (form : space →L[ℂ] space) (shift : ℝ) (fields : ℕ → space),
        Decomposition inclusion form (fun index => changed.μ index + shift) fields ∧
        (∀ index, inclusion (fields index) = changed.vector index ∧
          trace (fields index) = traceMode realized index) ∧
        (∀ field, 0 ≤ ⟪field, form field⟫.re) ∧ (∀ first second, ⟪form first, second⟫ = ⟪first, form second⟫) ∧
        ∀ field, ⟪field, form field⟫.re = ‖field‖ ^ 2 + (shift - 1) * ‖inclusion field‖ ^ 2 +
          ⟪trace field, operator (trace field)⟫.re

def BoundaryHeat (projection : FullSpec.MatrixProjection Ω rank) (radius : ℝ) : Prop :=
  ∃ bound : ℝ, 0 < bound ∧ ∀ᶠ freq : ℝ in atTop, ∀ operator : Term Ω rank,
    operator.IsSymmetric → ‖operator‖ ≤ radius → ∀ changed,
    ∀ realized : Realizes projection operator changed, ∀ indices : Finset ℕ,
    (∑ index ∈ indices, Real.exp (-(freq ^ 2)⁻¹ * changed.μ index) *
      (1 + ‖traceMode realized index‖ ^ 2)) ≤ bound * freq ^ d

theorem BoundaryHeat.rough (heat : BoundaryHeat projection radius) :
    ∃ bound : ℝ, 0 < bound ∧ ∀ᶠ freq : ℝ in atTop, ∀ operator : Term Ω rank,
      operator.IsSymmetric → ‖operator‖ ≤ radius → ∀ changed,
      ∀ realized : Realizes projection operator changed, ∀ cut,
        ((changed.low cut freq).card : ℝ) ≤ bound * freq ^ d ∧
        traceMass realized (changed.low cut freq) ≤ bound * freq ^ d := by
  obtain ⟨bound, positive, estimates⟩ := heat
  refine ⟨Real.exp 1 * bound, by positivity, ?_⟩
  filter_upwards [estimates, eventually_gt_atTop (0 : ℝ)] with freq estimate hf
    operator symmetric size changed realized cut
  let low := changed.low cut freq
  have total : (low.card : ℝ) + traceMass realized low ≤ Real.exp 1 * bound * freq ^ d := by
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (estimate operator symmetric size changed realized low)
      (Real.exp_pos _).le)
    rw [show (low.card : ℝ) = ∑ _index ∈ low, (1 : ℝ) by simp, traceMass,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun index member => ?_
    rw [← mul_assoc, ← Real.exp_add]
    apply le_mul_of_one_le_left (by positivity)
    apply Real.one_le_exp
    rw [neg_mul, ← sub_eq_add_neg, sub_nonneg, ← div_eq_inv_mul, div_le_iff₀ (by positivity), one_mul]
    exact (mem_low changed .closed freq index).mp (sub_low changed cut le_rfl member)
  have nn : 0 ≤ traceMass realized low := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact ⟨(le_add_of_nonneg_right nn).trans total,
    (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans total⟩

theorem CommonForm.bracket (model : CommonForm radius natural) (nonneg : 0 ≤ radius) :
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ᶠ freq : ℝ in atTop, ∀ operator : Term Ω rank,
      operator.IsSymmetric → ‖operator‖ ≤ radius → ∀ changed, Realizes projection operator changed →
      ∀ width : ℝ, 0 < width → width ≤ 1 → ∀ cut,
        freq * width * (count changed.μ cut 1 freq - count base.μ .closed 1 (freq + width)) ≤
          bound * freq ^ (d - 1) ∧
        freq * width * (count base.μ .closed 1 (freq - width) - count changed.μ cut 1 freq) ≤
          bound * freq ^ (d - 1) := by
  let _ := model.group
  let _ := model.product
  obtain ⟨bound, positive, estimates⟩ := uniform_boundary_bracket model.positive nonneg
    base.discrete model.reference model.multiplicative model.smoothed.unit
  refine ⟨bound, positive, ?_⟩
  filter_upwards [estimates] with freq estimate operator symmetric size changed realized
  obtain ⟨form, shift, fields, decomposition, _, pos, symm, energy⟩ :=
    model.shifted operator symmetric size changed realized
  refine estimate changed.discrete decomposition pos symm ?_
  intro field normalized
  rw [energy, normalized, one_pow, mul_one, add_sub_right_comm, add_sub_cancel_left,
    add_sub_cancel_left]
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [sq, mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((operator.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right size (norm_nonneg _))) (norm_nonneg _)

theorem CommonForm.mass (model : CommonForm radius natural) :
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ freq : ℝ, 1 ≤ freq → ∀ width : ℝ, 0 < width → width ≤ freq →
      ∀ indices : Finset ℕ, (∀ index ∈ indices, freq + width ≤ Real.sqrt (base.μ index) ∧
        Real.sqrt (base.μ index) ≤ freq + 2 * width) →
      traceMass natural indices ≤ bound * (1 + width) * freq ^ (d - 1) := by
  let _ := model.group
  let _ := model.product
  obtain ⟨bound, nonneg, estimates⟩ := model.smoothed.unit.band
  refine ⟨bound, nonneg, ?_⟩
  intro freq high width positive small indices inside
  have estimate := estimates freq high (freq + width) width (by linarith) positive.le
    (by linarith) indices (fun index member => ⟨(inside index member).1, by linarith [(inside index member).2]⟩)
  simpa only [traceMass, model.wall] using estimate

theorem CommonForm.far (model : CommonForm radius natural) (large : 1 ≤ freq) (gap : freq ≤ width)
    (indices : Finset ℕ) (upper : ∀ index ∈ indices, Real.sqrt (base.μ index) ≤ freq + 2 * width) :
    BandTrace natural indices width (Real.sqrt (4 * model.constant)) := by
  let _ := model.group
  let _ := model.product
  intro coeff
  let fields := fun slot => model.modes (bandIndex indices slot)
  let field := ∑ slot, coeff slot • fields slot
  let total := ∑ slot, ‖coeff slot‖ ^ 2
  have nonneg := model.positive
  have wide : 1 ≤ width := large.trans gap
  have pos : 0 < width := zero_lt_one.trans_le wide
  have orth : Orthonormal ℂ (fun slot => model.inclusion (fields slot)) := by
    simp only [fields, model.vector]; exact base.band_orth indices
  have bulk : ‖model.inclusion field‖ ^ 2 = total := by
    simp only [field, map_sum, map_smul]
    rw [diagonal_norm (w := fun _ => 1) (by simpa using orthonormal_iff_ite.mp orth)]
    simp [total]
  have energy : ‖field‖ ^ 2 ≤ (4 * width * ‖model.inclusion field‖) ^ 2 := by
    have diagonal (first second) : ⟪fields first, fields second⟫ =
        if first = second then ((base.μ (bandIndex indices second) + 1 : ℝ) : ℂ) else 0 := by
      have eq := model.reference.eigen (bandIndex indices second) (fields first)
      change ⟪fields first, fields second⟫ = ((base.μ (bandIndex indices second) + 1 : ℝ) : ℂ) *
        ⟪model.inclusion (fields first), model.inclusion (fields second)⟫ at eq
      rw [eq, orthonormal_iff_ite.mp orth first second]
      split <;> simp
    rw [mul_pow, bulk, show ‖field‖ ^ 2 = _ from diagonal_norm (x := fields)
      (w := fun slot => base.μ (bandIndex indices slot) + 1) diagonal coeff]
    unfold total
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro slot _
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have small := (Real.sqrt_le_iff.mp (upper _ (band_mem indices slot))).2
    nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ freq + 2 * width)
      (by linarith : freq + 2 * width ≤ 3 * width) 2]
  have control := (model.multiplicative field).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_of_sq_le_sq energy (by positivity)) nonneg) (norm_nonneg _))
  have wall : model.trace field = ∑ slot, coeff slot • traceMode natural (bandIndex indices slot) := by
    simp only [field, fields, map_sum, map_smul, model.wall]
  rw [← wall]
  apply le_of_sq_le_sq _ (by positivity)
  refine control.trans_eq ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt pos.le,
    Real.sq_sqrt (by positivity), ← show ‖model.inclusion field‖ ^ 2 = ∑ slot, ‖coeff slot‖ ^ 2 from bulk]
  ring

end Weyl.VectorWall
