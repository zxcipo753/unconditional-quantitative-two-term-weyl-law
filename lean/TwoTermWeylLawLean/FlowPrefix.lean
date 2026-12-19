module

public import TwoTermWeylLawLean.TransitVolume
public import TwoTermWeylLawLean.FlowGraph

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Impact

variable {d : ℕ} {Ω : Set (V d)} {z w : State d} {T : ℝ} {o : Orbit d}

theorem orbit_prefix (h : Regular Ω z o) (n : ℕ) :
    ∃ a, Prefix Ω z n a ∧ a.2 = max 0 (o.t n) ∧ a.1.2.val = o.u n ∧
      ∀ s, line a s = o.atFlight n s := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,max_eq_left h.2.1.le]
    exact ⟨(z,0),⟨h.1,rfl⟩,rfl,h.2.2.2.2.1.symm,
      fun s => by rw [h.initialLine]; simp [line]⟩
  | succ n ih =>
    obtain ⟨a,ha,ht,hv,hl⟩ := ih
    have ht₁ : 0 < o.t (n+1) := h.2.2.1.trans_le (h.mono.monotone (by omega))
    have ht₂ : a.2 < o.t (n+1) := by rw [ht]; exact max_lt ht₁ (h.mono (by omega))
    have hi := h.incidence (n+1)
    rw [add_sub_cancel_right] at hi
    let b : Stamp d :=
      ((o.y (n+1),⟨o.u (n+1),mem_sphere_zero_iff_norm.mpr (h.speed _)⟩),o.t (n+1))
    rw [Nat.cast_succ,max_eq_right ht₁.le]
    refine ⟨b,⟨a,ha,ht₂,h.hit _,(hl _).trans (h.endpt _),?_,?_,?_⟩,rfl,rfl,fun _ => rfl⟩
    · rw [hv]; exact hi
    · rw [hv]; exact h.step _
    · intro s hs
      rw [hl]
      exact h.openFlight _ s ⟨lt_of_le_of_lt ((le_max_right _ _).trans_eq ht.symm) hs.1,hs.2⟩

theorem Reach.transit (h : Reach Ω T z w) (ht : 0 ≤ T) :
    w.1 ∈ closure Ω ∧ ∃ n a, Prefix Ω z n a ∧ lasts Ω T a ∧ coast T (baseLine a) = w := by
  obtain ⟨o,h,i,hi,he⟩ := h
  have hn : 0 ≤ i := by
    have hp := h.mono.lt_iff_lt.mp ((h.2.1.trans_le ht).trans hi.2)
    omega
  lift i to ℕ using hn
  have hy : o.atFlight i T = w.1 := (Prod.mk.inj he).1
  have hu : o.u i = w.2.val := (Prod.mk.inj he).2
  constructor
  · rw [← hy]
    rcases hi.1.eq_or_lt with rfl|hl
    · simpa [Orbit.atFlight] using (show o.y i ∈ closure Ω from (h.hit _).1)
    exact subset_closure (h.openFlight _ T ⟨hl,hi.2⟩)
  · obtain ⟨a,ha,ht',hv,hl⟩ := orbit_prefix h i
    refine ⟨i,a,ha,⟨ht'.trans_le (max_le ht hi.1),?_⟩,Prod.ext ?_ (Subtype.ext (hv.trans hu))⟩
    · intro s hs
      rw [hl]
      exact h.openFlight _ s ⟨lt_of_le_of_lt ((le_max_right _ _).trans_eq ht'.symm) hs.1,
        hs.2.trans_lt hi.2⟩
    · exact (baseLine_at a T).trans ((hl T).trans hy)

end Impact
end Weyl
