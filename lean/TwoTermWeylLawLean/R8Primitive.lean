module
public import TwoTermWeylLawLean.R8Steps

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Riesz
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

theorem extended_total (hS : Realization Ω D T S) {s t : ℝ} (h : s^2 ≤ t^2) :
    total hS s = ∑ i ∈ lowSet hS .closed t, max (s^2 - S.μ i) 0 := by
  have hi (i u) : i ∈ lowSet hS .closed u ↔ S.μ i ≤ u^2 :=
    (hS.finite .closed u).mem_toFinset
  have hs : lowSet hS .closed s ⊆ lowSet hS .closed t :=
    fun i hh => (hi i t).mpr (((hi i s).mp hh).trans h)
  unfold total
  rw [← Finset.sum_subset hs (f:=fun i => max (s^2 - S.μ i) 0)
    (fun i _ hn => max_eq_right (sub_nonpos.mpr (le_of_not_ge (mt (hi i s).mpr hn))))]
  exact Finset.sum_congr rfl fun i hh => (max_eq_left
    (sub_nonneg.mpr ((hi i s).mp hh))).symm

def counting (S : Spectrum d) (c : Cut) (x : ℝ) := count S.μ c 1 (√x)

/-- The primitive on any energy interval, independent of both tie
conventions and without positivity of the low spectrum. -/
theorem primitive (hS : Realization Ω D T S) (c : Cut) {s t : ℝ} (h : s^2 ≤ t^2) :
    IntegrableOn (counting S c) (Ioc (s^2) (t^2)) ∧
    (∫ x in Ioc (s^2) (t^2), counting S c x) = total hS t - total hS s := by
  let g i := (ray c (S.μ i)).indicator (fun _ => (1:ℝ))
  let L := lowSet hS .closed t
  have hi (i) (_ : i ∈ L) : IntegrableOn (g i) (Ioc (s^2) (t^2)) := step_int _ _ _ _
  have he : counting S c =ᵐ[volume.restrict (Ioc (s^2) (t^2))]
      fun x => ∑ i ∈ L, g i x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact step_sum hS c t ((sq_nonneg s).trans hx.1.le) hx.2
  refine ⟨(integrable_finsetSum L hi).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_finsetSum L hi,extended_total hS h,
    total,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i hi' => step_area c h (in_low hS .closed t hi')

end Weyl.Riesz
