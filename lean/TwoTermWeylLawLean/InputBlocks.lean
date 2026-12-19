module

public import TwoTermWeylLawLean.JetLinearModel

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Jet


variable {d k m : ℕ}

/-- A coordinate block, extended by zeros when a coordinate lies past the end. -/
def block (k m r : ℕ) : V k →L[ℝ] V m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (fun i : Fin m => coordMap k (r+i.val) x)
      map_add' := by intro x y; ext i; exact map_add (coordMap k (r+i.val)) x y
      map_smul' := by
        intro a x
        ext i
        exact map_smul (coordMap k (r+i.val)) a x }

theorem block_apply (x : V k) (i : Fin m) (r : ℕ) :
    block k m r x i = coord x (r+i.val) := coord_apply _ _

theorem block_eq (x : V k) (i : Fin m) (r : ℕ) (h : r+i.val < k) :
    block k m r x i = x ⟨r+i.val,h⟩ := by
  rw [block_apply,coord,dite_eq_left h]

def posMap (d : ℕ) : Input d →L[ℝ] V d := block _ _ 0
def slopeMap (d : ℕ) : Input d →L[ℝ] V (d-1) := block _ _ d
def interceptDir (d : ℕ) : Lines d →L[ℝ] V (d-1) := block _ _ 0
def angleDir (d : ℕ) : Lines d →L[ℝ] V (d-1) := block _ _ (d-1)

theorem position_eq (x : Input d) : position d x = posMap d x := by
  ext i
  rw [posMap,block_apply,zero_add]
  rfl

theorem slope_eq (x : Input d) : slope d x = slopeMap d x := by
  ext i
  rw [slopeMap,block_apply]
  rfl

theorem block_inj {r : ℕ} (h : k = r + m) {x y : V k}
    (ha : block k r 0 x = block k r 0 y) (hb : block k m r x = block k m r y) : x = y := by
  ext i
  by_cases hi : i.val < r
  · have he := congrArg (fun w : V r => w ⟨i.val,hi⟩) ha
    rw [block_eq _ _ _ (by omega),block_eq _ _ _ (by omega)] at he
    simpa only [zero_add,Fin.eta] using he
  · let a : Fin m := ⟨i.val-r,by omega⟩
    have hn : r+a.val = i.val := Nat.add_sub_of_le (le_of_not_gt hi)
    have he := congrArg (fun w : V m => w a) hb
    rw [block_eq _ _ _ (by omega),block_eq _ _ _ (by omega)] at he
    simpa only [hn,Fin.eta] using he

theorem lines_inj {x y : Lines d} (ha : angleDir d x = angleDir d y)
    (hb : interceptDir d x = interceptDir d y) : x = y :=
  block_inj (two_mul _) hb ha

end Jet
end Weyl
