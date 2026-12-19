module

public import TwoTermWeylLawLean.SpecGate

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics Metric
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl

variable {d : ℕ} {Ω : Set (V d)} {z : State d} {o p : Orbit d}

theorem Regular.hit (h : Regular Ω z o) (i : ℤ) : o.y i ∈ frontier Ω :=
  (h.2.2.2.2.2.2.2.2 i).1

theorem Regular.speed (h : Regular Ω z o) (i : ℤ) : ‖o.u i‖ = 1 :=
  (h.2.2.2.2.2.2.2.2 i).2.1

theorem Regular.step (h : Regular Ω z o) (i : ℤ) :
    o.u (i+1) = reflect (normal Ω (o.y (i+1))) (o.u i) := by
  simpa only [add_sub_cancel_right] using (h.2.2.2.2.2.2.2.2 (i+1)).2.2.2.1

theorem Regular.endpt (h : Regular Ω z o) (i : ℤ) :
    o.atFlight i (o.t (i+1)) = o.y (i+1) :=
  (h.2.2.2.2.2.2.2.2 i).2.2.2.2.1

theorem Regular.openFlight (h : Regular Ω z o) (i : ℤ) :
    ∀ s ∈ Ioo (o.t i) (o.t (i+1)), o.atFlight i s ∈ Ω :=
  (h.2.2.2.2.2.2.2.2 i).2.2.2.2.2

theorem Regular.mono (h : Regular Ω z o) : StrictMono o.t := h.2.2.2.2.2.1

theorem Regular.outside (h : Regular Ω z o) (hΩ : IsOpen Ω) (i : ℤ) : o.y i ∉ Ω := by
  simpa only [frontier, hΩ.interior_eq] using (show o.y i ∉ interior Ω from (h.hit i).2)

theorem Regular.initialLine (h : Regular Ω z o) (s : ℝ) :
    o.atFlight 0 s = z.1 + s • z.2.val := by
  rw [← h.2.2.2.1, ← h.2.2.2.2.1]
  unfold Orbit.atFlight
  rw [sub_smul, zero_sub, neg_smul]
  abel

theorem Regular.firstHitLe (h : Regular Ω z o) (g : Regular Ω z p) (hΩ : IsOpen Ω)
    (i : ℤ) (hstart : o.t i < p.t (i+1))
    (same : o.atFlight i = p.atFlight i) : o.t (i+1) ≤ p.t (i+1) := by
  by_contra! hlt
  have hi := h.openFlight i _ ⟨hstart,hlt⟩
  rw [same, g.endpt] at hi
  exact g.outside hΩ _ hi

/-- The first-contact requirement is essential here. Transversality at
the listed endpoints by itself would allow skipping a collision. -/
theorem Regular.forward (h : Regular Ω z o) (g : Regular Ω z p) (hΩ : IsOpen Ω)
    (j : ℕ) :
    o.atFlight j = p.atFlight j ∧ o.u j = p.u j ∧
    o.t (j+1) = p.t (j+1) ∧ o.y (j+1) = p.y (j+1) := by
  induction j with
  | zero =>
    simp only [Nat.cast_zero]
    have hf : o.atFlight 0 = p.atFlight 0 :=
      funext fun s => (h.initialLine s).trans (g.initialLine s).symm
    have ht : o.t (0+1) = p.t (0+1) := by
      apply le_antisymm
      · exact h.firstHitLe g hΩ 0 (by simpa using h.2.1.trans g.2.2.1) hf
      · exact g.firstHitLe h hΩ 0 (by simpa using g.2.1.trans h.2.2.1) hf.symm
    refine ⟨hf, h.2.2.2.2.1.trans g.2.2.2.2.1.symm, ht, ?_⟩
    rw [← h.endpt, ← g.endpt, hf, ht]
  | succ j ih =>
    obtain ⟨_,hu,ht,hy⟩ := ih
    simp only [Nat.cast_succ]
    have hv : o.u (j+1) = p.u (j+1) := by rw [h.step,g.step,hu,hy]
    have hf : o.atFlight (j+1) = p.atFlight (j+1) := by
      funext s
      simp only [Orbit.atFlight, hv, ht, hy]
    have he : o.t (j+1+1) = p.t (j+1+1) := by
      apply le_antisymm
      · exact h.firstHitLe g hΩ _ (ht.trans_lt (g.mono (by omega))) hf
      · exact g.firstHitLe h hΩ _ (ht.symm.trans_lt (h.mono (by omega))) hf.symm
    refine ⟨hf,hv,he,?_⟩
    rw [← h.endpt, ← g.endpt, hf, he]

end Weyl
