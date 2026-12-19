module

public import TwoTermWeylLawLean.JetCoordinates

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Jet

open Variation

variable {d k j : ℕ}

theorem poly_const (r : ℝ) : poly j (fun _ : V k => r) :=
  ⟨MvPolynomial.C r,by simp,by simp⟩

theorem polyV_affine (L : V k →L[ℝ] V d) (b : V d) :
    polyV 1 (fun x => L x + b) := by
  intro j
  let c (i : Fin k) := L (axis i) j
  let P : MvPolynomial (Fin k) ℝ :=
    (∑ i : Fin k, MvPolynomial.X i * MvPolynomial.C (c i)) + MvPolynomial.C (b j)
  refine ⟨P,?_,?_⟩
  · apply (MvPolynomial.totalDegree_add _ _).trans
    apply max_le _ (by simp)
    apply (MvPolynomial.totalDegree_finsetSum _ _).trans
    exact Finset.sup_le fun i _ => (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  · intro x
    simp only [P,map_add,map_sum,map_mul,MvPolynomial.eval_X,MvPolynomial.eval_C]
    change (EuclideanSpace.proj j) (L x + b) = _
    have he : L x = ∑ i, x i • L (axis i) := by
      conv => lhs; rw [← axis_expansion x]
      rw [map_sum]
      simp
    rw [he,map_add,map_sum]
    simp only [map_smul,smul_eq_mul]
    rfl

theorem polyV_linear (L : V k →L[ℝ] V d) : polyV 1 (fun x => L x) := by
  simpa only [add_zero] using polyV_affine L 0

def horizontal (d : ℕ) : V (d-1) →L[ℝ] V d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (fun i : Fin d => coord x i.val)
      map_add' := by
        intro x y
        ext i
        change coord (x+y) i.val = coord x i.val + coord y i.val
        rw [← coord_apply,← coord_apply,← coord_apply,map_add]
      map_smul' := by
        intro r x
        ext i
        change coord (r • x) i.val = r • coord x i.val
        rw [← coord_apply,← coord_apply,map_smul] }

theorem horizontal_apply (x : V (d-1)) (i : Fin d) : horizontal d x i = coord x i.val := rfl

theorem front_horizontal (x : V (d-1)) : front d (horizontal d x) = x := by
  ext i
  change coord (horizontal d x) i.val = _
  rw [coord,dite_eq_left (by omega),horizontal_apply]
  simp [coord]

theorem rear_horizontal (x : V (d-1)) : rear d (horizontal d x) = 0 := by
  rw [rear_apply,last,coord]
  split
  · rw [horizontal_apply]
    simp [coord]
  · rfl

def vertical (hd : 1 ≤ d) : V d := axis ⟨d-1,by omega⟩

theorem front_vertical (hd : 1 ≤ d) : front d (vertical hd) = 0 := by
  ext i
  change coord (vertical hd) i.val = 0
  rw [coord,dite_eq_left (by omega)]
  simp [vertical,axis,Fin.ext_iff,show i.val ≠ d-1 by omega]

theorem rear_vertical (hd : 1 ≤ d) : rear d (vertical hd) = 1 := by
  rw [rear_apply,last,coord,dite_eq_left (by omega)]
  simp [vertical,axis]

theorem vertical_dot (hd : 1 ≤ d) (x : V d) : ⟪vertical hd,x⟫ = rear d x := by
  rw [rear_apply,last,coord,dite_eq_left (by omega)]
  simp [vertical,axis,EuclideanSpace.inner_single_left]

theorem horizontal_rank {L : V k →L[ℝ] V (d-1)} (hl : Function.Surjective L) :
    Module.finrank ℝ (LinearMap.range ((horizontal d).comp L).toLinearMap) = d-1 := by
  have hi : Function.Injective (horizontal d).toLinearMap :=
    Function.LeftInverse.injective (g := front d) front_horizontal
  change Module.finrank ℝ (LinearMap.range ((horizontal d).toLinearMap.comp L.toLinearMap)) = _
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hl),
    LinearMap.finrank_range_of_inj hi,finrank_euclideanSpace_fin]

end Jet
end Weyl
