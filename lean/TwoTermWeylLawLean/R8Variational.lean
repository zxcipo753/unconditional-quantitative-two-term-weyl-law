module
public import TwoTermWeylLawLean.Upgrade58.HeatGrowth

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Riesz
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {H X : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {J : H →L[ℂ] X} {A : H →L[ℂ] H} {s : ℕ → ℝ} {u : ℕ → H}
    {a E b : ℝ} {I : Finset ℕ}

/-- The positive-part majorant on the whole form domain, for an
unsorted spectrum, with no positivity restriction on the cutoff. -/
theorem majorant (h : Decomposition J A (fun i => s i + a) u)
    (ha : ∀ x, 0 ≤ ⟪x,A x⟫.re) (hs : ∀ x y, ⟪A x,y⟫ = ⟪x,A y⟫)
    (hI : ∀ i, s i < E → i ∈ I) (x : H) :
    (E+a)*‖J x‖^2 - ⟪x,A x⟫.re ≤
      ∑ i ∈ I, (E-s i)*‖⟪J (u i),J x⟫‖^2 := by
  classical
  have hsp : (Submodule.span ℂ (range (fun i => J (u i))))ᗮ = ⊥ := by
    refine bot_unique fun y hy => (Submodule.mem_bot _).mpr (h.total y fun i => ?_)
    exact (Submodule.span ℂ (range (fun i => J (u i)))).inner_right_of_mem_orthogonal
      (Submodule.subset_span (mem_range_self i)) hy
  have hh := ((HilbertBasis.mkOfOrthogonalEqBot h.orth hsp).hasSum_norm_inner_sq
    (J x)).mul_left (E+a)
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot] at hh
  obtain ⟨hb,hl⟩ := h.bessel ha hs x
  let f := fun i => (E-s i)*‖⟪J (u i),J x⟫‖^2
  have hf : HasSum (fun i => if i ∈ I then f i else 0) (∑ i ∈ I, f i) := by
    simpa using hasSum_sum_of_ne_finset_zero
      (f:=fun i => if i ∈ I then f i else 0) (s:=I) (fun i hi => ite_eq_right hi)
  refine (sub_le_sub_left hl _).trans (hasSum_le ?_ (hh.sub hb.hasSum) hf)
  intro i
  simp only [f]
  split
  · exact le_of_eq (by ring)
  next hi =>
    have hle := le_of_not_gt (mt (hI i) hi)
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right (add_le_add_left hle _) (sq_nonneg _))

end Weyl.Riesz
