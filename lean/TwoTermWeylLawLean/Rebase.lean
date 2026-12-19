module

public import TwoTermWeylLawLean.FlowGraph

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Impact

variable {d : ℕ} {Ω : Set (V d)} {z : State d} {T : ℝ} {o : Orbit d} {i : ℤ}

theorem flow_at (ho : IsOpen Ω) (h : Regular Ω z o)
    (hi : T ∈ Ico (o.t i) (o.t (i+1))) :
    embedState (flow Ω T z) = (o.atFlight i T,o.u i) := by
  let w : State d := (o.atFlight i T,⟨o.u i,mem_sphere_zero_iff_norm.mpr (h.speed i)⟩)
  have he : Reach Ω T z w := ⟨o,h,i,hi,rfl⟩
  rw [he.eval ho]
  rfl

def rebase (o : Orbit d) (i : ℤ) (T : ℝ) : Orbit d :=
  ⟨fun k => o.t (i+k) - T,fun k => o.y (i+k),fun k => o.u (i+k)⟩

theorem rebase_line (o : Orbit d) (i k : ℤ) (T s : ℝ) :
    (rebase o i T).atFlight k s = o.atFlight (i+k) (T+s) := by
  simp only [Orbit.atFlight,rebase]
  rw [show s - (o.t (i+k) - T) = T+s-o.t (i+k) by ring]

theorem rebase_regular (ho : IsOpen Ω) (h : Regular Ω z o)
    (hi : T ∈ Ico (o.t i) (o.t (i+1))) (hx : (flow Ω T z).1 ∈ Ω) :
    Regular Ω (flow Ω T z) (rebase o i T) := by
  have he := Prod.mk.inj (flow_at ho h hi).symm
  have ht : StrictMono (rebase o i T).t := fun _ _ hk =>
    sub_lt_sub_right (h.mono (by omega)) _
  refine ⟨hx,?_,?_,?_,?_,ht,?_,?_,?_⟩
  · simp only [rebase,add_zero,sub_neg]
    refine hi.1.lt_of_ne fun heq => ?_
    subst T
    have hy := he.1
    rw [Orbit.atFlight,sub_self,zero_smul,add_zero] at hy
    exact h.outside ho i (hy.symm ▸ hx)
  · exact sub_pos.mpr hi.2
  · rw [rebase_line,add_zero,add_zero]
    exact he.1
  · simpa only [rebase,add_zero] using he.2
  · apply ht.monotone.tendsto_atTop_atTop
    intro s
    obtain ⟨j,hj⟩ := (h.2.2.2.2.2.2.1.eventually (eventually_ge_atTop (s+T))).exists
    exact ⟨j-i,by simpa [rebase,le_sub_iff_add_le] using hj⟩
  · apply ht.monotone.tendsto_atBot_atBot
    intro s
    obtain ⟨j,hj⟩ := (h.2.2.2.2.2.2.2.1.eventually (eventually_le_atBot (s+T))).exists
    exact ⟨j-i,by simpa [rebase,sub_le_iff_le_add] using hj⟩
  · intro k
    refine ⟨h.hit _,h.speed _,?_,?_,?_,?_⟩
    · simpa only [rebase,← add_sub_assoc] using h.incidence (i+k)
    · simpa only [rebase,← add_sub_assoc] using h.turn (i+k)
    · rw [rebase_line]
      simp only [rebase,← add_assoc,add_sub_cancel]
      exact h.endpt _
    · intro s hs
      rw [rebase_line]
      simp only [mem_Ioo,rebase,← add_assoc] at hs
      exact h.openFlight (i+k) _ ⟨by linarith [hs.1],by linarith [hs.2]⟩

theorem flow_add (ho : IsOpen Ω) (h : Regular Ω z o)
    (hx : (flow Ω T z).1 ∈ Ω) (s : ℝ) : flow Ω s (flow Ω T z) = flow Ω (T+s) z := by
  obtain ⟨i,hi⟩ := h.cover T
  have g := rebase_regular ho h hi hx
  obtain ⟨j,hj⟩ := g.cover s
  have h' : T+s ∈ Ico (o.t (i+j)) (o.t (i+j+1)) := by
    simp only [mem_Ico,rebase,← add_assoc] at hj
    exact ⟨by linarith [hj.1],by linarith [hj.2]⟩
  apply embedState_inj d
  rw [flow_at ho g hj,flow_at ho h h',rebase_line]
  rfl

theorem flow_zero (ho : IsOpen Ω) (h : Regular Ω z o) : flow Ω 0 z = z := by
  apply embedState_inj d
  rw [flow_at ho h (i := 0) ⟨h.2.1.le,h.2.2.1⟩,h.2.2.2.1,h.2.2.2.2.1]
  rfl

end Impact
end Weyl
