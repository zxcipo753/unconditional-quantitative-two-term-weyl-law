module
public import TwoTermWeylLawLean.SystemDerivations.VectorTransfer
public import TwoTermWeylLawLean.DirichletBasis

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Classical Topology ContDiff ComplexInnerProductSpace

namespace Weyl.VectorWall
open Dirichlet

variable {d rank : ℕ} {Ω : Set (V d)} {projection : FullSpec.MatrixProjection Ω rank}
  {operator : Term Ω rank}

def WeakRepresentative (projection : FullSpec.MatrixProjection Ω rank) (operator : Term Ω rank)
    (energy : ℝ) (vector : Bulk Ω rank) (field : Section d rank) : Prop :=
  (∀ slot, ⇑(vector slot) =ᵐ[dx Ω] (field slot).f) ∧
  ∃ valid : Allowed projection field, (∀ slot, ContDiffOn ℝ ∞ (field slot).f Ω) ∧
    ∀ test, ∀ admissible : Allowed projection test,
      (∑ slot, ∑ coord, pair Ω ((field slot).g coord) ((test slot).g coord)) +
        ⟪boundary admissible, operator (boundary valid)⟫ =
      (energy : ℂ) * ∑ slot, pair Ω (field slot).f (test slot).f

theorem realization_of_modes (domain : Domain Ω) {vector : ℕ → Bulk Ω rank}
    (orth : Orthonormal ℂ vector) (total : ∀ other, (∀ index, ⟪vector index, other⟫ = 0) → other = 0)
    {energy : ℕ → ℝ} (escape : Tendsto energy atTop atTop)
    (modes : ∀ index, ∃ field, WeakRepresentative projection operator (energy index) (vector index) field) :
    ∃ frame, Realizes projection operator frame := by
  choose fields proof using modes
  have full : (Submodule.span ℂ (range vector))ᗮ = ⊥ := by
    refine bot_unique fun other member => (Submodule.mem_bot _).mpr (total other fun index => ?_)
    exact (Submodule.mem_orthogonal _ _).mp member _ (Submodule.subset_span (mem_range_self index))
  have dense : Dense (Submodule.span ℂ (range vector) : Set (Bulk Ω rank)) := by
    intro other
    have series : HasSum (fun index => ⟪vector index, other⟫ • vector index) other := by
      simpa only [HilbertBasis.repr_apply_apply, HilbertBasis.coe_mkOfOrthogonalEqBot] using
        (HilbertBasis.mkOfOrthogonalEqBot orth full).hasSum_repr other
    refine mem_closure_of_tendsto series (Eventually.of_forall fun indices => ?_)
    exact Submodule.sum_mem _ fun index _ => Submodule.smul_mem _ _
      (Submodule.subset_span (mem_range_self index))
  refine ⟨⟨energy, fields, vector, fun index => (proof index).1, orth, dense, escape, ?_⟩,
    fun index => (proof index).2⟩
  intro ψ continuous size nonneg bound index
  rw [← observation_eq domain continuous (proof index).1]
  refine (norm_inner_le_norm _ _).trans ?_
  have control := multiplication_bound domain continuous nonneg bound (vector index)
  simpa only [orth.norm_eq_one, one_mul, mul_one] using control

def EllipticResolvent (projection : FullSpec.MatrixProjection Ω rank) (operator : Term Ω rank) : Prop :=
  ∃ (resolvent : Bulk Ω rank →L[ℂ] Bulk Ω rank) (shift : ℝ),
    IsCompactOperator resolvent ∧ resolvent.IsSymmetric ∧ Function.Injective resolvent ∧
    ∀ vector, ‖vector‖ = 1 → ∀ value : ℂ, resolvent vector = value • vector →
      ∃ field, WeakRepresentative projection operator (‖resolvent vector‖⁻¹ - shift) vector field

theorem EllipticResolvent.realization (domain : Domain Ω) (positive : 0 < rank)
    (model : EllipticResolvent projection operator) : ∃ frame, Realizes projection operator frame := by
  obtain ⟨resolvent, shift, compact, symmetric, injective, regular⟩ := model
  let embed : Space Ω →ₗ[ℂ] Bulk Ω rank :=
    { toFun := fun vector => WithLp.toLp 2 fun _ => vector
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have infinite : ¬ FiniteDimensional ℂ (Bulk Ω rank) := by
    intro finite
    exact infinite_space domain (FiniteDimensional.of_injective embed fun _ _ equality =>
      congrArg (fun vector : Bulk Ω rank => vector ⟨0, positive⟩) equality)
  obtain ⟨vector, orth, total, eigen, vanish⟩ := compact_basis infinite compact symmetric injective
  let size := fun index => ‖resolvent (vector index)‖
  have pos (index) : 0 < size index := norm_pos_iff.mpr fun zero =>
    orth.ne_zero index (injective (zero.trans (map_zero _).symm))
  have limit : Tendsto size atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using vanish.norm, Eventually.of_forall pos⟩
  refine realization_of_modes domain orth total
    ((tendsto_inv_nhdsGT_zero.comp limit).atTop_add (tendsto_const_nhds (x := -shift))) ?_
  intro index
  obtain ⟨value, identity⟩ := eigen index
  exact regular _ (orth.norm_eq_one index) value identity

end Weyl.VectorWall
