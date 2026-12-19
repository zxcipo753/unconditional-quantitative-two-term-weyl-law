module

public import TwoTermWeylLawLean.Upgrade58.BandCompression
public import TwoTermWeylLawLean.Upgrade58.RobinFar

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

variable {K : Submodule ℂ (Space Ω)} [FiniteDimensional ℂ K]
  {c : Cut} {r : ℝ} {hR : Realization Ω D U R}

def bandVectors (hS : Realization Ω D T S) (I : Finset ℕ) (i : Fin I.card) :=
  modeVector hS (I.equivFin.symm i).val

theorem band_eval (hS : Realization Ω D T S) (I : Finset ℕ) (x : K) :
    finiteBand K hS I x = ∑ i, ⟪bandVectors hS I i,x.val⟫ •
      K.orthogonalProjectionOnto (bandVectors hS I i) := by
  rw [finiteBand_apply,map_sum,← Finset.sum_coe_sort]
  simp only [map_smul]
  exact (I.equivFin.symm.sum_comp (fun i : ↥I => ⟪modeVector hS i.val,x.val⟫ •
    K.orthogonalProjectionOnto (modeVector hS i.val))).symm

theorem band_cross (hS : Realization Ω D T S) (I : Finset ℕ)
    (hk : range (lowVectors hR c r) ⊆ K) :
    traceNorm (finiteBand K hS I ∘ₗ projector (inside hk)) ≤
      traceNorm (Compression.block (bandVectors hS I) (bandVectors hR (lowSet hR c r))) := by
  let g := bandVectors hS I
  let f := bandVectors hR (lowSet hR c r)
  let V := Compression.active g f
  have hf (j) : f j ∈ K := hk (mem_range_self ((lowSet hR c r).equivFin.symm j))
  have hproj (x : K) :
      (projector (inside hk) x).val = ∑ j, ⟪f j,x.val⟫ • f j := by
    rw [← low_band hk,band_eval]
    change K.subtype (∑ j, ⟪f j,x.val⟫ • K.orthogonalProjectionOnto (f j)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    have hj := K.orthogonalProjectionOnto_mem_subspace_eq_self (⟨f j,hf j⟩ : K)
    exact congrArg (fun v : K => ⟪f j,x.val⟫ • v.val) hj
  have he : finiteBand K hS I ∘ₗ projector (inside hk) =
      across V K ∘ₗ Compression.block g f ∘ₗ across K V := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.comp_apply,band_eval,hproj]
    simp only [Compression.block,LinearMap.comp_apply,LinearMap.sum_apply,LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe,innerSL_apply_apply,LinearMap.toSpanSingleton_apply,
      map_sum,map_smul,inner_sum,inner_smul_right,Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hh : ⟪Compression.right g f j,across K V x⟫ = ⟪f j,x.val⟫ :=
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (Compression.right g f j) x.val
    rw [hh,smul_smul,mul_comm]
    rfl
  rw [he]
  exact compress_le _

end Weyl.Upgrade58.NonlocalRobinTraceNorm
