module

public import TwoTermWeylLawLean.TaylorTruncate

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Jet

open Variation

variable {d k j : ℕ}

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- Expand a multilinear diagonal in the Euclidean coordinate axes,
retaining the total-degree bound. -/
theorem diagonal_poly (L : F →L[ℝ] ℝ) (D : V k [×n]→L[ℝ] F) (hn : n ≤ j) :
    poly j (fun x => L (D fun _ => x)) := by
  let term := fun I : Fin n → Fin k =>
    (∏ i, MvPolynomial.X (R := ℝ) (I i)) *
      MvPolynomial.C (L (D (fun i => axis (I i))))
  refine ⟨∑ I, term I,?_,?_⟩
  · apply (MvPolynomial.totalDegree_finsetSum _ _).trans
    apply Finset.sup_le
    intro I _
    apply (MvPolynomial.totalDegree_mul _ _).trans
    rw [MvPolynomial.totalDegree_C,add_zero]
    apply (MvPolynomial.totalDegree_finsetProd _ _).trans
    simpa using hn
  · intro x
    have he (I : Fin n → Fin k) :
        L (D (fun i => x (I i) • axis (I i))) =
          MvPolynomial.eval (fun i => x i) (term I) := by
      rw [D.map_smul_univ (fun i => x (I i)) (fun i => axis (I i))]
      simp only [term,map_smul,smul_eq_mul,map_mul,map_prod,MvPolynomial.eval_X,
        MvPolynomial.eval_C]
    have ht : D (fun _ => x) =
        ∑ I : Fin n → Fin k, D (fun i => x (I i) • axis (I i)) := by
      simpa only [axis_expansion] using D.map_sum
        (α := fun _ => Fin k) (fun _ i => x i • axis i)
    change L (D (fun _ => x)) = _
    rw [ht,map_sum,map_sum]
    exact Finset.sum_congr rfl fun I _ => he I

theorem poly_sum {ι : Type} (s : Finset ι) (f : ι → V k → ℝ)
    (hf : ∀ i ∈ s, poly j (f i)) : poly j (fun x => ∑ i ∈ s, f i x) := by
  classical
  unfold poly at hf
  choose! P hdeg he using hf
  refine ⟨∑ i ∈ s, P i,(MvPolynomial.totalDegree_finsetSum _ _).trans
    (Finset.sup_le hdeg),?_⟩
  intro x
  rw [map_sum]
  exact Finset.sum_congr rfl fun i hi => he i hi x

theorem trunc_project (L : F →L[ℝ] ℝ) (f : V k → F) (j : ℕ) :
    poly j (fun x => L (truncate j f x)) := by
  simp only [truncate,map_sum]
  exact poly_sum _ (fun i x => L (coeffs j f i fun _ => x)) fun i hi =>
    diagonal_poly L _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

theorem trunc_poly (f : V k → ℝ) (j : ℕ) : poly j (truncate j f) :=
  trunc_project (ContinuousLinearMap.id ℝ ℝ) f j

theorem trunc_polyV (f : V k → V d) (j : ℕ) : polyV j (truncate j f) :=
  fun i => trunc_project (EuclideanSpace.proj i) f j

end Jet
end Weyl
