module

public import TwoTermWeylLawLean.Upgrade58.WeightedProjection
public import TwoTermWeylLawLean.Upgrade58.InfiniteBands

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

theorem mode_expansion_L2 (hS : Realization Ω D T S) (x : Space Ω) :
    HasSum (fun i => ⟪modeVector hS i,x⟫ • modeVector hS i) x := by
  have ht : (Submodule.span ℂ (range (modeVector hS)))ᗮ = ⊥ := by
    refine bot_unique fun y hy => (Submodule.mem_bot _).mpr ?_
    apply Lp.ext
    refine EventuallyEq.trans (hS.2.2.1 y (Lp.memLp y) ?_) (Lp.coeFn_zero _ _ _).symm
    intro i
    have hh : ⟪modeVector hS i,y⟫ = 0 :=
      (Submodule.span ℂ (range (modeVector hS))).inner_right_of_mem_orthogonal
        (Submodule.subset_span (mem_range_self i)) hy
    rw [inner_pair] at hh
    exact (pair_congr EventuallyEq.rfl (hS.1 i).1.choose.1.1.coeFn_toLp.symm).trans hh
  simpa only [HilbertBasis.repr_apply_apply,HilbertBasis.coe_mkOfOrthogonalEqBot] using
    (HilbertBasis.mkOfOrthogonalEqBot (mode_orth hS) ht).hasSum_repr x

variable {K : Submodule ℂ (Space Ω)} [FiniteDimensional ℂ K]
  {c : Cut} {r : ℝ} {hS : Realization Ω D T S}

def finiteBand (K : Submodule ℂ (Space Ω)) [FiniteDimensional ℂ K]
    (hS : Realization Ω D T S) (I : Finset ℕ) : K →ₗ[ℂ] K :=
  ∑ i ∈ I, ((innerSL ℂ (modeVector hS i)).toLinearMap.comp K.subtype).smulRight
    (K.orthogonalProjectionOnto (modeVector hS i))

theorem finiteBand_apply (hS : Realization Ω D T S) (I : Finset ℕ) (x : K) :
    finiteBand K hS I x = K.orthogonalProjectionOnto
      (∑ i ∈ I, ⟪modeVector hS i,x.val⟫ • modeVector hS i) := by
  rw [finiteBand,LinearMap.sum_apply,map_sum]
  simp only [map_smul]
  rfl

theorem low_band (hk : range (lowVectors hS c r) ⊆ K) :
    finiteBand K hS (lowSet hS c r) = projector (inside hk) := by
  apply LinearMap.ext; intro x
  rw [finiteBand_apply,projector_apply,map_sum,← Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  have hh : K.orthogonalProjectionOnto (modeVector hS i.val) = inside hk i :=
    K.orthogonalProjectionOnto_mem_subspace_eq_self (inside hk i)
  rw [hh]
  rfl

/-- Group an arbitrary unsorted reference spectrum into finite bands.
Strong convergence is inherited, with no absolute summability assumption. -/
theorem band_expansion (hS : Realization Ω D T S) (f : ℕ → ℕ)
    (hf : ∀ j, (f ⁻¹' {j}).Finite) (x : K) :
    HasSum (fun j => finiteBand K hS (hf j).toFinset x) x := by
  have h := ((mode_expansion_L2 hS x.val).tsum_fiberwise f).mapL K.orthogonalProjectionOnto
  rw [K.orthogonalProjectionOnto_mem_subspace_eq_self x] at h
  refine h.congr_fun (fun j => ?_)
  rw [finiteBand_apply]
  congr 1
  let := (hf j).fintype
  rw [tsum_fintype]
  symm
  exact Finset.sum_bij (fun i _ => i.val) (fun i _ => (hf j).mem_toFinset.mpr i.property)
    (fun _ _ _ _ he => Subtype.ext he)
    (fun i hi => ⟨⟨i,(hf j).mem_toFinset.mp hi⟩,Finset.mem_univ _,rfl⟩) (fun _ _ => rfl)

theorem far_expansion (hk : range (lowVectors hS c r) ⊆ K) (f : ℕ → ℕ)
    (hf : ∀ j, (f ⁻¹' {j}).Finite) (hl : f ⁻¹' {0} = below S c r) (k : ℕ) (x : K) :
    let B := fun j => finiteBand K hS (hf j).toFinset
    HasSum (fun j : ℕ => B (j+k+2) x)
      (((LinearMap.id : K →ₗ[ℂ] K) - projector (inside hk) - B 1 -
        ∑ i : Fin k, B (i.val+2)) x) := by
  let B := fun j => finiteBand K hS (hf j).toFinset
  have h0 : B 0 = projector (inside hk) := by
    have he : (hf 0).toFinset = lowSet hS c r := by
      ext i
      simp only [Set.Finite.mem_toFinset,lowSet,hl]
    unfold B
    rw [he,low_band hk]
  have hh : HasSum (fun j => B j x) x := band_expansion hS f hf x
  have h := (hasSum_nat_add_iff' k).mpr ((hasSum_nat_add_iff' 2).mpr hh)
  dsimp only
  change HasSum (fun j : ℕ => B (j+k+2) x)
    (((LinearMap.id : K →ₗ[ℂ] K) - projector (inside hk) - B 1 - ∑ i : Fin k, B (i.val+2)) x)
  rw [LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.id_apply,
    LinearMap.sum_apply,← h0]
  rw [Finset.sum_range_succ,Finset.sum_range_one,← Fin.sum_univ_eq_sum_range
    (fun i => B (i+2) x),← sub_sub] at h
  exact h

end Weyl.Upgrade58.NonlocalRobinTraceNorm
