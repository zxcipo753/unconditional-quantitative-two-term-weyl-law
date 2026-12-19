module

public import TwoTermWeylLawLean.Upgrade58.BandExpansion

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

section Operators
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {K V : Submodule ℂ Y} [FiniteDimensional ℂ K] [FiniteDimensional ℂ V]

def across (K V : Submodule ℂ Y) [FiniteDimensional ℂ V] : K →ₗ[ℂ] V :=
  V.orthogonalProjectionOnto.toLinearMap.comp K.subtype

theorem across_norm (K V : Submodule ℂ Y) [FiniteDimensional ℂ V] (x : K) :
    ‖across K V x‖ ≤ 1 * ‖x‖ := by
  rw [one_mul]
  exact V.norm_orthogonalProjectionOnto_apply_le x.val

theorem compress_le (A : V →ₗ[ℂ] V) :
    traceNorm (across V K ∘ₗ A ∘ₗ across K V) ≤ traceNorm A := by
  have h := traceNorm_comp_le_op_mul (across V K) (A ∘ₗ across K V)
    zero_le_one (across_norm V K)
  rw [one_mul] at h
  exact h.trans ((traceNorm_comp_le_mul_op A (across K V)
    zero_le_one (across_norm K V)).trans_eq (mul_one _))

omit [FiniteDimensional ℂ K] in
theorem proj_contract {P : K →ₗ[ℂ] K} (hp : IsOrthProj P) (x : K) :
    ‖P x‖ ≤ 1 * ‖x‖ := by
  rw [one_mul]
  rcases (norm_nonneg (P x)).eq_or_lt with h|h
  · rw [← h]; exact norm_nonneg _
  have h₁ : ⟪P x,P x⟫ = ⟪x,P x⟫ := (hp.1 x (P x)).trans
    (congrArg (fun y => ⟪x,y⟫) (LinearMap.congr_fun hp.2 x))
  have hh := norm_inner_le_norm (𝕜 := ℂ) x (P x)
  rw [← h₁,inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow] at hh
  change ‖((‖P x‖^2:ℝ):ℂ)‖ ≤ _ at hh
  rw [Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),sq] at hh
  exact le_of_mul_le_mul_right hh h

end Operators

variable {K : Submodule ℂ (Space Ω)} [FiniteDimensional ℂ K]

theorem band_rank_bound (hS : Realization Ω D T S) (I : Finset ℕ)
    {P : K →ₗ[ℂ] K} (hp : IsOrthProj P) :
    traceNorm (finiteBand K hS I ∘ₗ P) ≤ I.card := by
  let g : ↥I → Space Ω := fun i => modeVector hS i.val
  let V := Submodule.span ℂ (range g)
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite _ (finite_range g)
  let u := fun i : ↥I => (⟨g i,Submodule.subset_span (mem_range_self i)⟩ : V)
  have hg : Orthonormal ℂ g := (mode_orth hS).comp Subtype.val Subtype.val_injective
  have hu : Orthonormal ℂ u := ⟨hg.1,fun _ _ h => hg.2 h⟩
  have he : finiteBand K hS I = across V K ∘ₗ projector u ∘ₗ across K V := by
    apply LinearMap.ext
    intro x
    rw [finiteBand_apply,← Finset.sum_coe_sort,LinearMap.comp_apply,LinearMap.comp_apply,
      projector_apply,map_sum,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,map_smul]
    change _ = ⟪u i,V.orthogonalProjectionOnto x.val⟫ • _
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    rfl
  refine (traceNorm_comp_le_mul_op _ _ zero_le_one (proj_contract hp)).trans ?_
  rw [mul_one,he]
  refine (compress_le (projector u)).trans ?_
  rw [traceNorm_orthProj_eq_rank (projector_orth hu),projector_rank hu,Fintype.card_coe]

end Weyl.Upgrade58.NonlocalRobinTraceNorm
