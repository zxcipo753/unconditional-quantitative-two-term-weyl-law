module
public import TwoTermWeylLawLean.R8ModeResidual

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Riesz
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

def cross (hS : Realization Ω D T S) (hR : Realization Ω D U R)
    (t : ℝ) (i j : ℕ) : ℂ :=
  ((min (t^2-R.μ j) (t^2-S.μ i):ℝ):ℂ) * ⟪modeVector hS i,modeVector hR j⟫

theorem cross_swap (hS : Realization Ω D T S) (hR : Realization Ω D U R)
    (t : ℝ) (i j : ℕ) :
    conj (cross hS hR t i j) = cross hR hS t j i := by
  rw [cross,cross,map_mul,Complex.conj_ofReal,inner_conj_symm,min_comm]

def gapFn (hS : Realization Ω D T S) (hR : Realization Ω D U R)
    (t : ℝ) (j : ℕ) (x : V d) : ℂ :=
  ((t^2-R.μ j:ℝ):ℂ) * (R.φ j).f x -
    ∑ i ∈ lowSet hS .strict t, cross hS hR t i j * (S.φ i).f x

theorem gap_ae (hS : Realization Ω D T S) (hR : Realization Ω D U R)
    (t : ℝ) (j : ℕ) : ⇑(gapVector hS hR t j) =ᵐ[dx Ω] gapFn hS hR t j := by
  let a := ((t^2-R.μ j:ℝ):ℂ)
  let v := fun i => cross hS hR t i j • modeVector hS i
  let I := lowSet hS .strict t
  have h : gapVector hS hR t j = a • modeVector hR j - ∑ i ∈ I, v i := by
    simp only [a,I,v,cross,gapVector,smul_smul]
  have hm (i) : ⇑(v i) =ᵐ[dx Ω] fun x => cross hS hR t i j * (S.φ i).f x := by
    refine (Lp.coeFn_smul _ _).trans ?_
    filter_upwards [(hS.1 i).1.choose.1.1.coeFn_toLp] with x hx
    exact congrArg (cross hS hR t i j * ·) hx
  rw [h]
  filter_upwards [Lp.coeFn_sub (a • modeVector hR j) (∑ i ∈ I, v i),Lp.coeFn_finsetSum I v,
    Lp.coeFn_smul a (modeVector hR j),ae_all_iff.mpr hm,
    (show ⇑(modeVector hR j) =ᵐ[dx Ω] (R.φ j).f from (hR.1 j).1.choose.1.1.coeFn_toLp)]
    with x h₁ h₂ h₃ h₄ h₅
  rw [h₁,Pi.sub_apply,h₂,h₃,Pi.smul_apply,smul_eq_mul,h₅,Finset.sum_apply]
  exact congrArg (a * (R.φ j).f x - ·) (Finset.sum_congr rfl fun i _ => h₄ i)

end Weyl.Riesz
