module
public import TwoTermWeylLawLean.R8GapFunction

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Riesz
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

def density (hS : Realization Ω D T S) (t : ℝ) (x : V d) :=
  ∑ i ∈ lowSet hS .strict t, (t^2-S.μ i)*‖(S.φ i).f x‖^2

def excess (hS : Realization Ω D T S) (hR : Realization Ω D U R)
    (t : ℝ) (x : V d) :=
  ∑ j ∈ lowSet hR .strict t, (conj ((R.φ j).f x) * gapFn hS hR t j x).re

theorem excess_eq (hS : Realization Ω D T S) (hR : Realization Ω D U R)
    (t : ℝ) (x : V d) :
    excess hS hR t x = density hR t x -
    ∑ j ∈ lowSet hR .strict t, ∑ i ∈ lowSet hS .strict t,
      (conj ((R.φ j).f x) * (cross hS hR t i j * (S.φ i).f x)).re := by
  rw [excess,density,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [gapFn,mul_sub,Complex.sub_re,Finset.mul_sum,Complex.re_sum]
  rw [mul_left_comm,Complex.conj_mul',← Complex.ofReal_pow,← Complex.ofReal_mul,
    Complex.ofReal_re]

/-- Both spectra are cut at exactly the same frequency. Every matched
term cancels before taking spatial absolute values. -/
theorem gap_balance (hS : Realization Ω D T S) (hR : Realization Ω D U R)
    (t : ℝ) (x : V d) :
    density hR t x - density hS t x = excess hS hR t x - excess hR hS t x := by
  rw [excess_eq,excess_eq,Finset.sum_comm (s:=lowSet hR .strict t)]
  have he (i j) :
      (conj ((R.φ j).f x) * (cross hS hR t i j * (S.φ i).f x)).re =
      (conj ((S.φ i).f x) * (cross hR hS t j i * (R.φ j).f x)).re := by
    rw [← Complex.conj_re (conj ((R.φ j).f x) * _),map_mul,map_mul,cross_swap,
      starRingEnd_self_apply]
    congr 1
    ring
  simp_rw [he]
  ring

end Weyl.Riesz
