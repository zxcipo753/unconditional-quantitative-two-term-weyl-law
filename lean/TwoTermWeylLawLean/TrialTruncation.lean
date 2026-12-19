module

public import TwoTermWeylLawLean.SmoothTrial

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Jet

open Variation

variable {d k j : ℕ}

variable {q n : ℕ} {T : Trial d}

/-- Truncation loses exactly one degree on the differentiated normal
equations. The open conditions and the ranks depend only on the first jet. -/
theorem Valid.feasible (h : Valid q j T) (hq : 1 ≤ q) (hj : 1 ≤ j) : feasible d q j := by
  let R := truncateTrial j T
  have ha : Match j R.a T.a := trunc_matchV _ h.a j
  have hb : Match j R.b T.b := trunc_matchV _ h.b j
  have hu (i : ℕ) (hi : i ≤ q) : Match j (R.u i) (T.u i) := trunc_matchV _ (h.u i hi) j
  have hp (i : ℕ) (hi : i ∈ Icc 1 q) : Match j (R.P i) (T.P i) := trunc_matchV _ (h.P i hi) j
  have hl (i : ℕ) (hi : i ∈ Icc 1 q) : Match j (R.l i) (T.l i) := trunc_match _ (h.l i hi) j
  have hu₀ := hu 0 (Nat.zero_le q)
  have hp₁ := hp 1 ⟨le_rfl,hq⟩
  refine ⟨R,trunc_polyV T.a j,trunc_polyV T.b j,fun i hi =>
    ⟨trunc_polyV _ j,((hu i hi).dot (hu i hi)).eqs.trans (h.unit i hi)⟩,
    h.close.replace (hu q le_rfl) hu₀,
    h.angle.replace hu₀.drop (hu₀.final_coord.smul ha),
    h.base.replace hp₁.drop (hb.add (hp₁.final_coord.smul ha)),?_,?_,?_⟩
  · rw [hu₀.eqs.1]
    exact h.nz
  · rw [(ha.pair hb).eqs.fst hj]
    exact h.invertible
  intro i hi
  have hJ : Match j (R.jump i) (T.jump i) :=
    (hu (i-1) ((Nat.sub_le _ _).trans hi.2)).sub (hu i hi.2)
  refine ⟨trunc_polyV _ j,trunc_poly _ j,
    (h.edge i hi).replace ((hp _ (cyclic_mem hi)).sub (hp i hi)) ((hl i hi).smul (hu i hi.2)),
    fun k => ((hJ.lower (Nat.sub_le j 1)).dot
      ((hp i hi).axis_deriv hj k)).eqs.trans (h.normal i hi k),?_,?_,?_⟩
  · rw [(hl i hi).eqs.1]
    exact h.pos i hi
  · rw [hJ.eqs.1]
    exact h.jump i hi
  · rw [(hp i hi).eqs.fst hj]
    exact h.rank i hi

theorem feasible_iff_smooth (hq : 1 ≤ q) (hj : 1 ≤ j) :
    feasible d q j ↔ ∃ T : Trial d, Valid q j T :=
  ⟨feasible.smooth,fun ⟨_,h⟩ => h.feasible hq hj⟩

theorem feasible.lower (h : feasible d q j) (hq : 1 ≤ q) (hn : 1 ≤ n) (hle : n ≤ j) :
    feasible d q n := by
  obtain ⟨_,hT⟩ := h.smooth
  exact (hT.lower hle).feasible hq hn

theorem fails_above (hq : 1 ≤ q) (hf : (failures d q).Nonempty) :
    j ∈ failures d q ↔ index d q ≤ j := by
  refine ⟨fun h => Nat.sInf_le h,fun h => ?_⟩
  have hi : index d q ∈ failures d q := Nat.sInf_mem hf
  exact ⟨hi.1.trans h,fun ht => hi.2 (ht.lower hq hi.1 h)⟩

end Jet
end Weyl
