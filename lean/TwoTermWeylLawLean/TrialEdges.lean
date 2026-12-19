module

public import TwoTermWeylLawLean.TrialMap

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Jet

open Variation

variable {d k j : ℕ}

variable {Ω : Set (V d)} {x : Logbook d} {q : ℕ} {C : Slice d}

theorem SliceAt.rear (hc : SliceAt x.1 C) (Ω : Set (V d)) :
    last ((realization Ω x C).u 0 0) ≠ 0 := by
  change last (‖(C.z 0).2‖⁻¹ • C.O (C.z 0).2) ≠ 0
  rw [← rear_apply,map_smul,smul_eq_mul]
  exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (hc.nonzero 0))) (hc.scale 0)

theorem SliceAt.slope_eq (hc : SliceAt x.1 C) (Ω : Set (V d)) :
    let T := realization Ω x C
    same j (fun s => dropLast (T.u 0 s)) (fun s => last (T.u 0 s) • T.a s) := by
  apply same_of_eq
  intro s
  let r := ‖(C.z s).2‖⁻¹
  change dropLast (r • C.O (C.z s).2) = last (r • C.O (C.z s).2) • C.a s
  rw [← front_apply,← rear_apply,map_smul,map_smul,hc.slope,smul_smul,smul_eq_mul]

theorem SliceAt.line_eq (hc : SliceAt x.1 C) (Ω : Set (V d)) :
    let T := realization Ω x C
    same j (fun s => dropLast (T.P 1 s)) (fun s => T.b s + last (T.P 1 s) • T.a s) := by
  apply same_of_eq
  intro s
  let m := Triangle.branchTime Ω x 0 (C.z s)
  let y := C.O ((C.z s).1 + m • (C.z s).2)
  change dropLast y = C.b s + last y • C.a s
  rw [← front_apply,← rear_apply]
  unfold y
  rw [map_add,map_smul,map_add,map_smul,map_add,map_smul,hc.line,hc.slope,add_smul,
    smul_eq_mul,smul_smul,add_assoc]

theorem SliceAt.edge_eq (hc : SliceAt x.1 C) (Ω : Set (V d)) (i : ℕ) (s : Lines d) :
    let T := realization Ω x C
    T.P (i+1) s - T.P i s = T.l i s • T.u i s := by
  let m := Triangle.branchTime Ω x i (C.z s)
  let z := trail Ω x C i s
  let r := ‖(C.z s).2‖
  have hr : r ≠ 0 := norm_ne_zero_iff.mpr (hc.nonzero s)
  change C.O (z.1 + m • z.2) - C.O z.1 = (r*m) • (r⁻¹ • C.O z.2)
  rw [map_add,map_smul,add_sub_cancel_left,smul_smul,mul_comm r,
    mul_assoc,mul_inv_cancel₀ hr,mul_one]

theorem Cycle.edges (h : Cycle Ω q x) (hΩ : Domain Ω) (hc : SliceAt x.1 C)
    (hf : Flat Ω q j x) (i : ℕ) (hi : i ∈ Icc 1 q) :
    let T := realization Ω x C
    same j (fun s => T.P (if i = q then 1 else i+1) s - T.P i s)
      (fun s => T.l i s • T.u i s) := by
  let T := realization Ω x C
  have hm : Match j (T.P (if i = q then 1 else i+1)) (T.P (i+1)) := by
    split
    · subst i
      exact (h.contact_match hΩ hc hf).symm
    · exact Match.refl (h.at_pos hΩ hc _ (Nat.succ_le_succ hi.2))
  exact (hm.sub (Match.refl (h.at_pos hΩ hc i (hi.2.trans (Nat.le_succ q))))).eqs.trans
    (same_of_eq (hc.edge_eq Ω i))

end Jet
end Weyl
