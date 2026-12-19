module

public import TwoTermWeylLawLean.SpecGate

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics Metric
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl

variable {d L K : ℕ} {Ω : Set (V d)} {z : State d} {ε δ : ℝ}

theorem near_mono (hL : L ≤ K) (he : ε ≤ δ) {s : ℝ} (h : Near Ω L ε z s) :
    Near Ω K δ z s := by
  obtain ⟨hs,hsL,o,ho,j,hj,hjL,ha,hb,hc⟩ := h
  exact ⟨hs,hsL.trans (by exact_mod_cast hL),o,ho,j,hj,hjL.trans hL,ha,hb,hc.trans he⟩

theorem weight_bdd (Ω : Set (V d)) (L : ℕ) (ε : ℝ) (z : State d) :
    1 ∈ upperBounds (insert 0 ((fun s : ℝ => 1 / (1+s)) '' {s | Near Ω L ε z s})) := by
  rintro r (rfl | ⟨s,hs,rfl⟩)
  · exact zero_le_one
  · have hs' : 0 < s := hs.1
    exact div_le_self zero_le_one (by linarith)

theorem W_nonneg : 0 ≤ W Ω L ε z :=
  le_csSup ⟨1,weight_bdd Ω L ε z⟩ (Or.inl rfl)

theorem W_le_one : W Ω L ε z ≤ 1 :=
  csSup_le ⟨0,Or.inl rfl⟩ (weight_bdd Ω L ε z)

theorem W_mono (hL : L ≤ K) (hε : ε ≤ δ) : W Ω L ε z ≤ W Ω K δ z := by
  apply csSup_le ⟨0,Or.inl rfl⟩
  rintro _ (rfl | ⟨s,hs,rfl⟩)
  · exact W_nonneg
  · exact le_csSup ⟨1,weight_bdd Ω K δ z⟩
      (Or.inr (mem_image_of_mem _ (show Near Ω K δ z s from near_mono hL hε hs)))

theorem W_eq_zero_iff : W Ω L ε z = 0 ↔ ¬ ∃ s, Near Ω L ε z s := by
  constructor
  · rintro hz ⟨s,hs⟩
    have hw : 1 / (1+s) ≤ W Ω L ε z :=
      le_csSup ⟨1,weight_bdd Ω L ε z⟩ (Or.inr (mem_image_of_mem _ hs))
    have ht : 0 < s := hs.1
    exact (show 0 < 1 / (1+s) by positivity).not_ge (hw.trans_eq hz)
  · intro h
    refine le_antisymm (csSup_le ⟨0,Or.inl rfl⟩ ?_) W_nonneg
    rintro _ (rfl | ⟨s,hs,rfl⟩)
    · exact le_rfl
    · exact (h ⟨s,hs⟩).elim

theorem exceptional_weight (h : ¬ ∃ o, Regular Ω z o) : W Ω L ε z = 0 := by
  apply W_eq_zero_iff.mpr
  rintro ⟨s,_,_,o,ho,_⟩
  exact h ⟨o,ho⟩

theorem periodic_is_loop (h : Returns Ω z true) : Returns Ω z false := by
  obtain ⟨I,γ,hγ,s,hI,hs,hx,_⟩ := h
  exact ⟨I,γ,hγ,s,hI,hs,hx,by simp⟩

/-- A null hull suffices. The set of singular continuations need not be
measurable for the slicing implication. -/
theorem loops_of_outer_null (h : liouville Ω {z | Returns Ω z false} = 0) :
    Loops Ω := by
  let : IsFiniteMeasure (directions d) := by unfold directions; infer_instance
  exact ⟨h, Measure.measure_ae_null_of_prod_null (μ := dx Ω) (ν := directions d)
    (s := {z | Returns Ω z false}) h⟩

theorem periodic_null_of_loops (h : Loops Ω) : liouville Ω {z | Returns Ω z true} = 0 :=
  measure_mono_null (fun _ hz => periodic_is_loop hz) h.1

end Weyl
