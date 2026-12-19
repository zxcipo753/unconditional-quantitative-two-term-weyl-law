module

public import TwoTermWeylLawLean.InputBlocks
public import TwoTermWeylLawLean.GridInterpolation

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Jet


variable {d n : ℕ}

/-- Insert a zero in the last position coordinate. The other entries
are in the order of the line variables (horizontal position, slope). -/
def planeRow (d i : ℕ) : Lines d →L[ℝ] ℝ :=
  if i < d-1 then coordMap _ i
  else if i = d-1 then 0 else coordMap _ (i-1)

def plane (d : ℕ) : Lines d →L[ℝ] Input d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (fun i => planeRow d i.val x)
      map_add' := by intro x y; ext i; exact map_add (planeRow d i.val) x y
      map_smul' := by intro a x; ext i; exact map_smul (planeRow d i.val) a x }

theorem plane_apply (x : Lines d) (i : Fin (d+(d-1))) :
    plane d x i = planeRow d i.val x := rfl

theorem plane_front (x : Lines d) :
    front d (posMap d (plane d x)) = interceptDir d x := by
  ext i
  change coord _ i.val = _
  rw [coord,dite_eq_left (by omega)]
  have h0 : posMap d (plane d x) ⟨i.val,by omega⟩ = planeRow d i.val x := by
    rw [posMap,block_eq _ _ _ (by omega),plane_apply]
    simp
  rw [h0,interceptDir,block_apply,zero_add,planeRow,ite_eq_left i.isLt,coord_apply]

theorem plane_rear (x : Lines d) : rear d (posMap d (plane d x)) = 0 := by
  rw [rear_apply,last,coord]
  split
  · rename_i h
    have h0 : posMap d (plane d x) ⟨d-1,h⟩ = planeRow d (d-1) x := by
      rw [posMap,block_eq _ _ _ (by omega),plane_apply]
      simp
    rw [h0,planeRow]
    simp
  · rfl

theorem plane_slope (x : Lines d) : slopeMap d (plane d x) = angleDir d x := by
  ext i
  rw [slopeMap,block_eq _ _ _ (by omega),plane_apply,planeRow]
  have h1 : ¬ d + i.val < d - 1 := by omega
  have h2 : d + i.val ≠ d - 1 := by omega
  simp only [h1,h2,ite_false,angleDir,block_apply,coord_apply,
    show d + i.val - 1 = d - 1 + i.val by omega]

theorem plane_injective (d : ℕ) : Function.Injective (plane d) := by
  intro x y he
  apply lines_inj
  · rw [← plane_slope,← plane_slope,he]
  · rw [← plane_front,← plane_front,he]

theorem plane_grid {x : Lines d} (hx : lattice n x) (hne : x ≠ 0) :
    grid d n (plane d x) := by
  refine ⟨fun h => hne (plane_injective d (h.trans (map_zero _).symm)),?_,?_⟩
  · rw [coord]
    split
    · rw [plane_apply,planeRow]
      simp
    · rfl
  · intro i
    have H (j : ℕ) : ∃ a : ℕ, a ≤ n ∧ coordMap _ j x = a := by
      rw [coord_apply,coord]
      split
      · exact hx _
      · exact ⟨0,Nat.zero_le _,Nat.cast_zero.symm⟩
    rw [plane_apply,planeRow]
    split
    · exact H _
    split
    · exact ⟨0,Nat.zero_le _,Nat.cast_zero.symm⟩
    · exact H _

theorem grid_nonempty (hd : 2 ≤ d) (hn : 1 ≤ n) : ∃ v, grid d n v := by
  let x : Lines d := WithLp.toLp 2 fun _ => (1 : ℝ)
  have hx : lattice n x := fun _ => ⟨1,hn,Nat.cast_one.symm⟩
  refine ⟨_,plane_grid hx ?_⟩
  intro he
  have ht := congrArg (fun v : Lines d => v ⟨0,by omega⟩) he
  exact one_ne_zero ht

end Jet
end Weyl
