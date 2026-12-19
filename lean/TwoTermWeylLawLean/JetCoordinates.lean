module

public import TwoTermWeylLawLean.JetCalculus

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Jet

open Variation

variable {d k j : ℕ}

def coordMap (d i : ℕ) : V d →L[ℝ] ℝ :=
  if h : i < d then EuclideanSpace.proj ⟨i,h⟩ else 0

theorem coord_apply (i : ℕ) (x : V d) : coordMap d i x = coord x i := by
  unfold coordMap coord
  split <;> rfl

def front (d : ℕ) : V d →L[ℝ] V (d-1) :=
  LinearMap.toContinuousLinearMap
    { toFun := dropLast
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

def rear (d : ℕ) : V d →L[ℝ] ℝ := coordMap d (d-1)

theorem front_apply (x : V d) : front d x = dropLast x := rfl
theorem rear_apply (x : V d) : rear d x = last x := coord_apply _ x

theorem coord_ext {v w : V d} (hf : front d v = front d w) (hr : rear d v = rear d w) :
    v = w := by
  ext i
  by_cases hi : i.val < d-1
  · have he := congrArg (fun x : V (d-1) => x ⟨i.val,hi⟩) hf
    simpa [front_apply,dropLast,coord,i.isLt] using he
  · have he : d-1 = i.val := by omega
    simpa [rear_apply,last,he,coord,i.isLt] using hr

def offset (a : V (d-1)) : V d →ₗ[ℝ] V (d-1) :=
  (front d).toLinearMap - (rear d).toLinearMap.smulRight a

theorem offset_apply (a : V (d-1)) (v : V d) :
    offset (d := d) a v = front d v - rear d v • a := rfl

/-- The coordinate projection along u has kernel precisely its line. -/
theorem along_line {a : V (d-1)} {u v : V d} (hu : front d u = rear d u • a)
    (hne : rear d u ≠ 0) (hv : offset a v = 0) : v = (rear d v / rear d u) • u := by
  have he : front d v = rear d v • a := sub_eq_zero.mp hv
  apply coord_ext
  · rw [map_smul,hu,smul_smul,div_mul_cancel₀ _ hne,he]
  · rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hne]

theorem along_zero {a : V (d-1)} {u v : V d} (hu : front d u = rear d u • a)
    (hne : rear d u ≠ 0) (hv : offset a v = 0) (ho : ⟪v,u⟫ = 0) : v = 0 := by
  have hn : u ≠ 0 := fun he => hne (by rw [he,map_zero])
  have ht := along_line hu hne hv
  rw [ht,real_inner_smul_left] at ho
  have hz := (mul_eq_zero.mp ho).resolve_right (real_inner_self_pos.mpr hn).ne'
  rw [ht,hz,zero_smul]

theorem drop_test {U : V k → V d} {x : V k} {v : V d} (ht : TestD U 0 x v) :
    TestD (fun s => dropLast (U s)) 0 x (front d v) := by
  obtain ⟨D,hd,rfl⟩ := ht
  exact ⟨_,(front d).hasFDerivAt.comp 0 hd,rfl⟩

theorem last_test {U : V k → V d} {x : V k} {v : V d} (ht : TestD U 0 x v) :
    TestD (fun s => last (U s)) 0 x (rear d v) := by
  obtain ⟨D,hd,rfl⟩ := ht
  have he : last (d := d) = rear d := funext fun w => (rear_apply w).symm
  rw [he]
  exact ⟨_,(rear d).hasFDerivAt.comp 0 hd,rfl⟩

end Jet
end Weyl
