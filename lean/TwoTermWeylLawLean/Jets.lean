module

public import TwoTermWeylLawLean.SpecGate

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics Metric
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl

namespace Jet

variable {d q j : ℕ}

/-- A cyclic list with one strictly positive edge cannot close, even at
order zero. This uses the unit equation rather than any rank condition. -/
theorem one_infeasible (d j : ℕ) : ¬ feasible d 1 j := by
  rintro ⟨T,_,_,hu,_,_,_,_,_,h⟩
  obtain ⟨_,_,hstep,_,hl,_,_⟩ := h 1 ⟨le_rfl,le_rfl⟩
  have h0 : T.l 1 0 • T.u 1 0 = 0 := by
    simpa only [ite_eq_left, sub_self, eq_comm] using hstep.1
  have hz := (smul_eq_zero.mp h0).resolve_left hl.ne'
  have hnorm : ⟪T.u 1 0, T.u 1 0⟫ = 1 := (hu 1 le_rfl).2.1
  simp [hz] at hnorm

theorem one_index (d : ℕ) : index d 1 = 1 := by
  have h : 1 ∈ failures d 1 := ⟨le_rfl, one_infeasible d 1⟩
  exact le_antisymm (Nat.sInf_le h) (Nat.sInf_mem ⟨1,h⟩).1

end Jet

end Weyl
