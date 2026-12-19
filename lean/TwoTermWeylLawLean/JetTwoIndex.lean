module

public import TwoTermWeylLawLean.JetDouble

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Jet

open Variation

variable {d k j : ℕ}

/-- The first-order model solves all equations, including the rank
conditions and the full incoming-line chart condition. -/
theorem two_feasible (hd : 1 ≤ d) : feasible d 2 1 := by
  obtain ⟨a,b,hi,hb,hc⟩ := split_lines d
  let T := doubleTrial a b hd
  have hU : T.u 0 = lifted a hd := rfl
  have hl (s : Lines d) : last (T.u 0 s) = 1 := by
    rw [hU,lifted,← rear_apply,map_add,rear_horizontal,rear_vertical,zero_add]
  refine ⟨T,polyV_linear a,polyV_linear b,fun i _ => double_velocity a b hd i,
    same_of_eq (fun _ => rfl),same_of_eq ?_,same_of_eq ?_,by rw [hl]; exact one_ne_zero,
    hi,?_⟩
  · intro s
    rw [hl,one_smul,hU,lifted,← front_apply,map_add,front_horizontal,front_vertical,add_zero]
    rfl
  · intro s
    change dropLast (horizontal d (b s)) = b s + last (horizontal d (b s)) • a s
    rw [← front_apply,← rear_apply,front_horizontal,rear_horizontal,zero_smul,add_zero]
  · intro i h
    obtain ⟨hn,hp⟩ := double_normal a b hd i h
    refine ⟨double_position a b hd i,poly_const 1,same_of_eq ?_,hn,one_pos,hp,
      double_rank a b hd hb hc i⟩
    intro s
    have hh : i = 1 ∨ i = 2 := by rw [mem_Icc] at h; omega
    rcases hh with rfl|rfl
    · change T.P 2 s - T.P 1 s = (1 : ℝ) • (-lifted a hd s)
      rw [one_smul]
      exact double_side a b hd s
    · change T.P 1 s - T.P 2 s = (1 : ℝ) • lifted a hd s
      rw [one_smul,← neg_sub]
      exact (congrArg Neg.neg (double_side a b hd s)).trans (neg_neg _)

theorem two_index (hd : 2 ≤ d) : index d 2 = 2 := by
  have h := two_failure hd
  have hl : 1 ≤ index d 2 ∧ ¬ feasible d 2 (index d 2) := Nat.sInf_mem ⟨2,h⟩
  have hu : index d 2 ≤ 2 := Nat.sInf_le h
  by_contra hn
  have he : index d 2 = 1 := by omega
  exact hl.2 (he.symm ▸ two_feasible (d := d) (by omega))

end Jet
end Weyl
