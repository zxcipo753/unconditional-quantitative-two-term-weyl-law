module

public import TwoTermWeylLawLean.Reflection

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics Metric
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl

variable {d : ℕ} {Ω : Set (V d)} {z : State d} {o p : Orbit d}

theorem reflect_involutive {N : V d} (hn : ⟪N,N⟫ = 1) (u : V d) :
    reflect N (reflect N u) = u := by
  simp only [reflect, inner_sub_left, real_inner_smul_left, hn, mul_one]
  module

theorem Regular.inverse_turn (h : Regular Ω z o) (i : ℤ) :
    o.u (i-1) = reflect (normal Ω (o.y i)) (o.u i) := by
  rw [h.turn i,reflect_involutive (h.unitNormal i)]

theorem Regular.prevLine (h : Regular Ω z o) (i : ℤ) (s : ℝ) :
    o.atFlight (i-1) s = o.y i + (s - o.t i) • o.u (i-1) := by
  have he : o.atFlight (i-1) (o.t i) = o.y i := by simpa using h.endpt (i-1)
  rw [← he]
  unfold Orbit.atFlight
  module

theorem Regular.prevHitLe (h : Regular Ω z o) (g : Regular Ω z p) (hΩ : IsOpen Ω)
    (i : ℤ) (hstop : o.t i < p.t (i+1))
    (same : o.atFlight i = p.atFlight i) : o.t i ≤ p.t i := by
  by_contra! hlt
  have hi := g.openFlight i _ ⟨hlt,hstop⟩
  rw [← same, Orbit.atFlight,sub_self,zero_smul,add_zero] at hi
  exact h.outside hΩ _ hi

theorem Regular.backward (h : Regular Ω z o) (g : Regular Ω z p) (hΩ : IsOpen Ω)
    (j : ℕ) : o.t (-j) = p.t (-j) ∧ o.y (-j) = p.y (-j) ∧ o.u (-j) = p.u (-j) := by
  induction j with
  | zero =>
    simp only [Nat.cast_zero,neg_zero]
    have hf := (h.forward g hΩ 0).1
    simp only [Nat.cast_zero] at hf
    have ht : o.t 0 = p.t 0 := by
      apply le_antisymm
      · exact h.prevHitLe g hΩ 0 (by simpa using h.2.1.trans g.2.2.1) hf
      · exact g.prevHitLe h hΩ 0 (by simpa using g.2.1.trans h.2.2.1) hf.symm
    refine ⟨ht,?_,h.2.2.2.2.1.trans g.2.2.2.2.1.symm⟩
    have hh := congrFun hf (o.t 0)
    simpa only [Orbit.atFlight,ht,sub_self,zero_smul,add_zero] using hh
  | succ j ih =>
    let i : ℤ := -((j+1 : ℕ) : ℤ)
    have hij : -(j : ℤ) = i + 1 := by unfold i; omega
    rw [hij] at ih
    change o.t i = p.t i ∧ o.y i = p.y i ∧ o.u i = p.u i
    obtain ⟨ht,hy,hu⟩ := ih
    have he : o.u i = p.u i := by
      have ho := h.inverse_turn (i+1)
      have hp := g.inverse_turn (i+1)
      rw [add_sub_cancel_right,hy,hu] at ho
      rw [add_sub_cancel_right] at hp
      exact ho.trans hp.symm
    have hf : o.atFlight i = p.atFlight i := by
      funext s
      have ho := h.prevLine (i+1) s
      have hp := g.prevLine (i+1) s
      rw [add_sub_cancel_right,ht,hy,he] at ho
      rw [add_sub_cancel_right] at hp
      exact ho.trans hp.symm
    have hh : o.t i = p.t i := le_antisymm
      (h.prevHitLe g hΩ i ((h.mono (by omega : i < i+1)).trans_eq ht) hf)
      (g.prevHitLe h hΩ i ((g.mono (by omega : i < i+1)).trans_eq ht.symm) hf.symm)
    refine ⟨hh,?_,he⟩
    have heq := congrFun hf (o.t i)
    simpa only [Orbit.atFlight,hh,sub_self,zero_smul,add_zero] using heq

theorem Regular.unique (h : Regular Ω z o) (g : Regular Ω z p) (hΩ : IsOpen Ω) : o = p := by
  have hall : ∀ i, o.t i = p.t i ∧ o.y i = p.y i ∧ o.u i = p.u i := by
    intro i
    by_cases hi : i ≤ 0
    · simpa only [Int.toNat_of_nonneg (show 0 ≤ -i by omega),neg_neg] using
        h.backward g hΩ (-i).toNat
    · have hh := h.forward g hΩ (i-1).toNat
      have hu := (h.forward g hΩ i.toNat).2.1
      rw [Int.toNat_of_nonneg (by omega),sub_add_cancel] at hh
      rw [Int.toNat_of_nonneg (by omega)] at hu
      exact ⟨hh.2.2.1,hh.2.2.2,hu⟩
  have ht := funext fun i => (hall i).1
  have hy := funext fun i => (hall i).2.1
  have hu := funext fun i => (hall i).2.2
  cases o
  cases p
  congr

end Weyl

