module

public import TwoTermWeylLawLean.Reversal

@[expose] public section
noncomputable section

open Function Set Filter MeasureTheory Asymptotics Metric
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Impact

variable {d : ℕ} {Ω : Set (V d)} {z : State d} {p q : ℕ → Stamp d}

def splice {α : Type} (f g : ℕ → α) (i : ℤ) : α :=
  if 0 < i then f (i-1).toNat else g (-i).toNat

theorem splice_pos {α : Type} (f g : ℕ → α) (n : ℕ) :
    splice f g (n+1) = f n := by simp [splice]

theorem splice_neg {α : Type} (f g : ℕ → α) (n : ℕ) :
    splice f g (-n) = g n := by simp [splice]

/-- Index zero is the first backward contact, index one the first
forward contact. On the backward half one reverses the incoming velocity. -/
def join (z : State d) (p q : ℕ → Stamp d) : Orbit d where
  t := splice (fun n => (p n).2) (fun n => -(q n).2)
  y := splice (fun n => (p n).1.1) (fun n => (q n).1.1)
  u := splice (fun n => (p n).1.2.val) (fun n => -incoming (reverse z) q n)

theorem splice_zero {α : Type} (f g : ℕ → α) : splice f g 0 = g 0 := by simp [splice]

theorem splice_one {α : Type} (f g : ℕ → α) : splice f g 1 = f 0 := by simp [splice]

theorem prev_velocity (z : State d) (p q : ℕ → Stamp d) (n : ℕ) :
    (join z p q).u n = incoming z p n := by
  cases n with
  | zero => simp [join,splice_zero,incoming,reverse,flipDir]
  | succ n => simp only [Nat.cast_succ,join,splice_pos,incoming]

def Hit (Ω : Set (V d)) (o : Orbit d) (i : ℤ) : Prop :=
  o.y i ∈ frontier Ω ∧ ‖o.u i‖ = 1 ∧ ⟪o.u (i-1),normal Ω (o.y i)⟫ > 0 ∧
    o.u i = reflect (normal Ω (o.y i)) (o.u (i-1))

theorem hits (hp : Ray Ω z p) (hq : Ray Ω (reverse z) q) (i : ℤ) : Hit Ω (join z p q) i := by
  by_cases hi : 0 < i
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n+1 := ⟨(i-1).toNat,by omega⟩
    unfold Hit
    rw [add_sub_cancel_right,prev_velocity]
    simp only [join,splice_pos]
    exact ⟨hp.wall n,by simp,hp.law n⟩
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = -n := ⟨(-i).toNat,by omega⟩
    unfold Hit
    rw [show -(n : ℤ) - 1 = -((n+1 : ℕ) : ℤ) by omega]
    simp only [join,splice_neg]
    exact ⟨hq.wall n,by rw [norm_neg,incoming_unit],hq.reverse_law n⟩

def Segment (Ω : Set (V d)) (o : Orbit d) (i : ℤ) : Prop :=
  o.t i < o.t (i+1) ∧ o.atFlight i (o.t (i+1)) = o.y (i+1) ∧
    ∀ s ∈ Ioo (o.t i) (o.t (i+1)), o.atFlight i s ∈ Ω

theorem central_line (p : ℕ → Stamp d) (hq : Ray Ω (reverse z) q) (s : ℝ) :
    (join z p q).atFlight 0 s = z.1 + s • z.2.val := by
  have he := hq.first.2.2.1
  simp only [line,reverse,flipDir,sub_zero,smul_neg] at he
  simp only [join,Orbit.atFlight,splice_zero,incoming,reverse,flipDir,neg_neg,← he]
  module

theorem central_segment (hz : z.1 ∈ Ω) (hp : Ray Ω z p) (hq : Ray Ω (reverse z) q) :
    Segment Ω (join z p q) 0 := by
  have h₁ : 0 < (p 0).2 := hp.first.1
  have h₂ : 0 < (q 0).2 := hq.first.1
  unfold Segment
  simp_rw [central_line p hq]
  simp only [zero_add,join,splice_zero,splice_one]
  refine ⟨by linarith, ?_, ?_⟩
  · simpa only [line,sub_zero] using hp.first.2.2.1
  · intro s hs
    rcases lt_trichotomy s 0 with h|h|h
    · have he := hq.first.2.2.2.2.2 (-s) ⟨neg_pos.mpr h,neg_lt.mp hs.1⟩
      simpa only [line,reverse,flipDir,sub_zero,neg_smul,smul_neg,neg_neg] using he
    · simpa [h] using hz
    · simpa only [line,sub_zero] using hp.first.2.2.2.2.2 s ⟨h,hs.2⟩

theorem pos_segment (hp : Ray Ω z p) (q : ℕ → Stamp d) (n : ℕ) :
    Segment Ω (join z p q) (n+1) := by
  have hl := hp.next n
  unfold Segment
  rw [show (n : ℤ)+1+1 = ((n+1 : ℕ) : ℤ)+1 by omega]
  simp only [Orbit.atFlight,join,splice_pos]
  exact ⟨hl.1,hl.2.2.1,hl.2.2.2.2.2⟩

theorem neg_segment (p : ℕ → Stamp d) (hq : Ray Ω (reverse z) q) (n : ℕ) :
    Segment Ω (join z p q) (-((n+1 : ℕ) : ℤ)) := by
  have hl := hq.next n
  have he := hl.2.2.1
  unfold line at he
  have hline : ∀ s : ℝ, (q (n+1)).1.1 + (s - -(q (n+1)).2) • -(q n).1.2.val =
      line (q n) (-s) := by
    intro s
    rw [← he,line]
    module
  unfold Segment
  rw [show -((n+1 : ℕ) : ℤ)+1 = -(n : ℤ) by omega]
  simp only [Orbit.atFlight,join,splice_neg,incoming,hline]
  refine ⟨neg_lt_neg hl.1,?_,?_⟩
  · simp only [line,neg_neg,sub_self,zero_smul,add_zero]
  · intro s hs
    exact hl.2.2.2.2.2 (-s) ⟨by linarith [hs.2],by linarith [hs.1]⟩

theorem segments (hz : z.1 ∈ Ω) (hp : Ray Ω z p) (hq : Ray Ω (reverse z) q) (i : ℤ) :
    Segment Ω (join z p q) i := by
  induction i using Int.induction_on with
  | zero => exact central_segment hz hp hq
  | succ n _ => exact pos_segment hp q n
  | pred n _ =>
    rw [show -(n : ℤ) - 1 = -((n+1 : ℕ) : ℤ) by omega]
    exact neg_segment p hq n

theorem complete (hz : z.1 ∈ Ω) (hp : Ray Ω z p) (hq : Ray Ω (reverse z) q) :
    Regular Ω z (join z p q) := by
  have ht : StrictMono (join z p q).t := strictMono_int_of_lt_succ fun i =>
    (segments hz hp hq i).1
  refine ⟨hz, ?_, ?_, ?_, ?_, ht, ?_, ?_, ?_⟩
  · simp only [join,splice_zero,neg_lt_zero]
    exact hq.first.1
  · simp only [join,splice_one]
    exact hp.first.1
  · rw [central_line p hq,zero_smul,add_zero]
  · simpa only [Nat.cast_zero,incoming] using prev_velocity z p q 0
  · apply ht.monotone.tendsto_atTop_atTop
    intro t
    obtain ⟨n,hn⟩ := (hp.limit.eventually (eventually_ge_atTop t)).exists
    exact ⟨n+1,by simpa only [join,splice_pos] using hn⟩
  · apply ht.monotone.tendsto_atBot_atBot
    intro t
    obtain ⟨n,hn⟩ := (hq.limit.eventually (eventually_ge_atTop (-t))).exists
    exact ⟨-n,by simpa only [join,splice_neg] using neg_le.mp hn⟩
  · intro i
    obtain ⟨hy,hu,ha,he⟩ := hits hp hq i
    exact ⟨hy,hu,ha,he,(segments hz hp hq i).2⟩

end Impact

end Weyl

