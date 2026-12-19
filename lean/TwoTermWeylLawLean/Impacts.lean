module

public import TwoTermWeylLawLean.BorelGraph
public import TwoTermWeylLawLean.Robust

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics Metric
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Impact

variable {d : ℕ} {Ω : Set (V d)} {z w : State d} {m n : ℕ}

abbrev Stamp (d : ℕ) := State d × ℝ

variable {a b c : Stamp d}

def line (a : Stamp d) (s : ℝ) := a.1.1 + (s - a.2) • a.1.2.val

/-- Both the first contact and its reflected direction are recorded.
No requirement about future collisions is made. -/
def Leg (Ω : Set (V d)) (a b : Stamp d) : Prop :=
  a.2 < b.2 ∧ b.1.1 ∈ frontier Ω ∧ line a b.2 = b.1.1 ∧
  0 < ⟪a.1.2.val,normal Ω b.1.1⟫ ∧ b.1.2.val = reflect (normal Ω b.1.1) a.1.2.val ∧
  ∀ s ∈ Ioo a.2 b.2, line a s ∈ Ω

def Prefix (Ω : Set (V d)) (z : State d) : ℕ → Stamp d → Prop
  | 0, a => z.1 ∈ Ω ∧ a = (z,0)
  | n+1, b => ∃ a, Prefix Ω z n a ∧ Leg Ω a b

theorem Leg.outside (h : Leg Ω a b) (ho : IsOpen Ω) : b.1.1 ∉ Ω := by
  simpa only [ho.interior_eq] using (show b.1.1 ∉ interior Ω from h.2.1.2)

theorem Leg.time_le (h : Leg Ω a b) (g : Leg Ω a c) (ho : IsOpen Ω) :
    b.2 ≤ c.2 := by
  by_contra! he
  have hm := h.2.2.2.2.2 c.2 ⟨g.1,he⟩
  rw [g.2.2.1] at hm
  exact g.outside ho hm

theorem Leg.unique (h : Leg Ω a b) (g : Leg Ω a c) (ho : IsOpen Ω) : b = c := by
  have ht := le_antisymm (h.time_le g ho) (g.time_le h ho)
  have he : b.1.1 = c.1.1 := by rw [← h.2.2.1, ht, g.2.2.1]
  refine Prod.ext (Prod.ext he (Subtype.ext ?_)) ht
  rw [h.2.2.2.2.1,g.2.2.2.2.1,he]

theorem Leg.reverse (h : Leg Ω a b) : a.1.2.val = reflect (normal Ω b.1.1) b.1.2.val := by
  have hv : ‖a.1.2.val‖ = 1 := by simp
  have hu : ‖b.1.2.val‖ = 1 := by simp
  rw [h.2.2.2.2.1] at hu ⊢
  rw [reflect_involutive (normal_unit_of_reflection hv hu h.2.2.2.1)]

theorem Leg.same_line (h : Leg Ω a b) (g : Leg Ω c b) : line a = line c := by
  have he := h.reverse.trans g.reverse.symm
  have hy := h.2.2.1.trans g.2.2.1.symm
  unfold line at hy
  rw [he] at hy
  have hh := eq_sub_of_add_eq hy
  funext s
  unfold line
  rw [hh,he]
  module

theorem Prefix.nonneg (h : Prefix Ω z n a) : 0 ≤ a.2 := by
  induction n generalizing a with
  | zero => rw [Prefix] at h; rw [h.2]
  | succ n ih =>
    obtain ⟨b,hb,hl⟩ := h
    exact (ih hb).trans hl.1.le

theorem Prefix.positive (h : Prefix Ω z (n+1) a) : 0 < a.2 := by
  obtain ⟨b,hb,hl⟩ := h
  exact hb.nonneg.trans_lt hl.1

theorem Prefix.boundary (h : Prefix Ω z n a) (ho : IsOpen Ω) (hp : 0 < a.2) :
    a.1.1 ∉ Ω := by
  cases n
  · rw [Prefix] at h
    rw [h.2] at hp
    exact (lt_irrefl _ hp).elim
  · obtain ⟨_,_,hl⟩ := h
    exact hl.outside ho

theorem Prefix.deterministic (h : Prefix Ω z n a) (g : Prefix Ω z n b)
    (ho : IsOpen Ω) : a = b := by
  induction n generalizing a b with
  | zero =>
    rw [Prefix] at h g
    exact h.2.trans g.2.symm
  | succ n ih =>
    obtain ⟨p,hp,hl⟩ := h
    obtain ⟨q,hq,gl⟩ := g
    obtain rfl := ih hp hq
    exact hl.unique gl ho

theorem Prefix.prior_le (h : Prefix Ω z n a) (g : Prefix Ω w m c)
    (hl : Leg Ω a b) (gl : Leg Ω c b) (ho : IsOpen Ω) : c.2 ≤ a.2 := by
  by_contra! ht
  have hm := hl.2.2.2.2.2 c.2 ⟨ht,gl.1⟩
  rw [hl.same_line gl,line,sub_self,zero_smul,add_zero] at hm
  exact g.boundary ho (h.nonneg.trans_lt ht) hm

theorem Prefix.prior (h : Prefix Ω z n a) (g : Prefix Ω w m c)
    (hl : Leg Ω a b) (gl : Leg Ω c b) (ho : IsOpen Ω) : a = c := by
  have ht := le_antisymm (g.prior_le h gl hl ho) (h.prior_le g hl gl ho)
  refine Prod.ext (Prod.ext ?_ (Subtype.ext (hl.reverse.trans gl.reverse.symm))) ht
  have he := congrFun (hl.same_line gl) a.2
  simpa only [line,ht,sub_self,zero_smul,add_zero] using he

/-- Recover the number of hits and the initial state from just the
terminal outgoing state and the elapsed time, including on a prefix that
will later meet a tangency or accumulate in finite time. -/
theorem Prefix.recover (h : Prefix Ω z n a) (g : Prefix Ω w m a)
    (ho : IsOpen Ω) : n = m ∧ z = w := by
  induction n generalizing m a with
  | zero =>
    rw [Prefix] at h
    cases m
    · rw [Prefix] at g
      exact ⟨rfl,congrArg Prod.fst (h.2.symm.trans g.2)⟩
    · have hp := g.positive
      rw [h.2] at hp
      exact (lt_irrefl _ hp).elim
  | succ n ih =>
    cases m
    · rw [Prefix] at g
      have hp := h.positive
      rw [g.2] at hp
      exact (lt_irrefl _ hp).elim
    · obtain ⟨p,hp,hl⟩ := h
      obtain ⟨q,hq,gl⟩ := g
      obtain rfl := hp.prior hq hl gl ho
      obtain ⟨hn,he⟩ := ih hp hq
      exact ⟨congrArg Nat.succ hn,he⟩

end Impact

end Weyl

