module

public import TwoTermWeylLawLean.Upgrade58.RobinHeat

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

section Projections
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} [Fintype ι] {g : ι → H}

def projector (g : ι → H) : H →ₗ[ℂ] H :=
  ∑ i, (innerSL ℂ (g i)).toLinearMap.smulRight (g i)

theorem projector_apply (g : ι → H) (x : H) :
    projector g x = ∑ i, ⟪g i,x⟫ • g i := by
  rw [projector,LinearMap.sum_apply]
  rfl

theorem projector_fixes (hg : Orthonormal ℂ g) (i : ι) : projector g (g i) = g i := by
  classical
  rw [projector_apply]
  simp [orthonormal_iff_ite.mp hg,ite_smul]

theorem projector_orth (hg : Orthonormal ℂ g) : IsOrthProj (projector g) := by
  constructor
  · intro x y
    change ⟪projector g x,y⟫ = ⟪x,projector g y⟫
    rw [projector_apply,projector_apply,sum_inner,inner_sum]
    simp only [inner_smul_left,inner_smul_right,inner_conj_symm,mul_comm]
  · ext x
    rw [LinearMap.comp_apply,projector_apply g x,map_sum]
    simp only [map_smul,projector_fixes hg]

theorem projector_rank (hg : Orthonormal ℂ g) :
    Module.finrank ℂ (LinearMap.range (projector g)) = Fintype.card ι := by
  have he : LinearMap.range (projector g) = Submodule.span ℂ (range g) := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      rw [projector_apply]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨g i,projector_fixes hg i⟩
  rw [he,finrank_span_eq_card hg.linearIndependent]

theorem weighted_projection [FiniteDimensional ℂ H] (g : ι → H) (Ψ : H →ₗ[ℂ] H) :
    LinearMap.trace ℂ H (Ψ ∘ₗ projector g) = ∑ i, ⟪g i,Ψ (g i)⟫ := by
  have h : Ψ ∘ₗ projector g = ∑ i, Ψ ∘ₗ (innerSL ℂ (g i)).toLinearMap.smulRight (g i) := by
    ext x
    simp only [projector,LinearMap.comp_apply,LinearMap.sum_apply,map_sum]
  rw [h,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : Ψ ∘ₗ (innerSL ℂ (g i)).toLinearMap.smulRight (g i) =
      (innerSL ℂ (g i)).toLinearMap.smulRight (Ψ (g i)) := by
    ext x
    rw [LinearMap.comp_apply,LinearMap.smulRight_apply,LinearMap.smulRight_apply,map_smul]
  rw [he,LinearMap.trace_smulRight]
  rfl

end Projections

def modeVector (hS : Realization Ω D T S) (i : ℕ) : Space Ω :=
  fieldL2 (hS.1 i).1.choose.1

theorem mode_orth (hS : Realization Ω D T S) : Orthonormal ℂ (modeVector hS) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  rw [modeVector,modeVector,field_inner,hS.2.1]
  simp only [eq_comm]

def lowSet (hS : Realization Ω D T S) (c : Cut) (r : ℝ) :=
  (hS.finite c r).toFinset

def lowVectors (hS : Realization Ω D T S) (c : Cut) (r : ℝ) :
    ↥(lowSet hS c r) → Space Ω := fun i => modeVector hS i.val

theorem low_orth (hS : Realization Ω D T S) (c : Cut) (r : ℝ) :
    Orthonormal ℂ (lowVectors hS c r) :=
  (mode_orth hS).comp Subtype.val Subtype.val_injective

/-- Take the compression on the sum of the actual two spectral subspaces. -/
def joint (hS : Realization Ω D T S) (hR : Realization Ω D U R) (c : Cut) (r : ℝ) :=
  Submodule.span ℂ (range (lowVectors hS c r) ∪ range (lowVectors hR c r))

instance finite_joint (hS : Realization Ω D T S) (hR : Realization Ω D U R) (c : Cut) (r : ℝ) :
    FiniteDimensional ℂ (joint hS hR c r) :=
  FiniteDimensional.span_of_finite _ ((finite_range _).union (finite_range _))

variable {K : Submodule ℂ (Space Ω)} {c : Cut} {r : ℝ} {hS : Realization Ω D T S}

def inside (hk : range (lowVectors hS c r) ⊆ K) (i : ↥(lowSet hS c r)) : K :=
  ⟨lowVectors hS c r i,hk (mem_range_self i)⟩

theorem inside_orth (hk : range (lowVectors hS c r) ⊆ K) :
    Orthonormal ℂ (inside hk) :=
  ⟨(low_orth hS c r).1,fun _ _ h => (low_orth hS c r).2 h⟩

theorem inside_rank (hk : range (lowVectors hS c r) ⊆ K) :
    (Module.finrank ℂ (LinearMap.range (projector (inside hk))) : ℝ) =
      count S.μ c 1 r := by
  rw [projector_rank (inside_orth hk),Fintype.card_coe,lowSet]
  simp only [count,pow_one,mul_one]
  exact congrArg Nat.cast (Set.ncard_eq_toFinset_card _ (hS.finite c r)).symm

end Weyl.Upgrade58.NonlocalRobinTraceNorm
