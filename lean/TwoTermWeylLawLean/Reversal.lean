module

public import TwoTermWeylLawLean.Count

@[expose] public section
noncomputable section

open Function Set Filter MeasureTheory Asymptotics Metric
open scoped RealInnerProductSpace ContDiff Topology ENNReal Pointwise

namespace Weyl
namespace Impact

variable {d : ℕ} {Ω : Set (V d)} {z : State d} {p : ℕ → Stamp d}

def flipDir (v : Dir d) : Dir d := ⟨-v.val, by simp⟩
def reverse (z : State d) : State d := (z.1,flipDir z.2)

theorem flip_preserving (d : ℕ) :
    MeasurePreserving (flipDir (d := d)) (directions d) (directions d) := by
  have hm : Measurable (flipDir (d := d)) := by
    unfold flipDir
    fun_prop
  refine ⟨hm,?_⟩
  ext S hS
  rw [Measure.map_apply hm hS,directions,Measure.toSphere_apply' _ (hm hS),
    Measure.toSphere_apply' _ hS]
  have he : Ioo (0 : ℝ) 1 • Subtype.val '' (flipDir ⁻¹' S) =
      -(Ioo (0 : ℝ) 1 • Subtype.val '' S : Set (V d)) := by
    ext x
    rw [Set.mem_neg,Set.mem_smul,Set.mem_smul]
    constructor
    · rintro ⟨r,hr,_,⟨v,hv,rfl⟩,rfl⟩
      exact ⟨r,hr,_,⟨flipDir v,hv,rfl⟩,by simp [flipDir]⟩
    · rintro ⟨r,hr,_,⟨v,hv,rfl⟩,hx⟩
      refine ⟨r,hr,_,⟨flipDir v,?_,rfl⟩,?_⟩
      · change flipDir (flipDir v) ∈ S
        simpa [flipDir] using hv
      · change r • -v.val = x
        rw [smul_neg,hx,neg_neg]
  rw [he,← Measure.neg_apply,Measure.neg_eq_self]

theorem reverse_preserving (Ω : Set (V d)) :
    MeasurePreserving reverse (liouville Ω) (liouville Ω) := by
  have : IsFiniteMeasure (directions d) := by unfold directions; infer_instance
  unfold liouville dx
  exact (MeasurePreserving.id _).prod (flip_preserving d)

/-- Both parts of this condition concern finite prefixes only. -/
def AllStages (Ω : Set (V d)) (z : State d) := ∀ n : ℕ, ∃ b, Prefix Ω z (n+1) b

structure Ray (Ω : Set (V d)) (z : State d) (p : ℕ → Stamp d) : Prop where
  first : Leg Ω (z,0) (p 0)
  next : ∀ n : ℕ, Leg Ω (p n) (p (n+1))
  limit : Tendsto (fun n => (p n).2) atTop atTop

theorem ray_of_stages (ho : IsOpen Ω) (hs : AllStages Ω z)
    (he : ∀ b : ℕ → Stamp d, (∀ n, Prefix Ω z (n+1) (b n)) →
      Tendsto (fun n => (b n).2) atTop atTop) :
    ∃ p, Ray Ω z p := by
  choose b hb using hs
  refine ⟨b,?_,?_,he b hb⟩
  · obtain ⟨a,ha,hl⟩ := hb 0
    rw [Prefix] at ha
    exact ha.2 ▸ hl
  · intro n
    obtain ⟨a,ha,hl⟩ := hb (n+1)
    exact (ha.deterministic (hb n) ho) ▸ hl

/-- The index starts at the first hit. Incoming uses the preceding
outgoing velocity, with the prescribed interior velocity at index zero. -/
def incoming (z : State d) (p : ℕ → Stamp d) : ℕ → V d
  | 0 => z.2.val
  | n+1 => (p n).1.2.val

theorem Ray.wall (h : Ray Ω z p) (n : ℕ) : (p n).1.1 ∈ frontier Ω := by
  cases n
  · exact h.first.2.1
  · exact (h.next _).2.1

theorem Ray.law (h : Ray Ω z p) (n : ℕ) :
    0 < ⟪incoming z p n,normal Ω (p n).1.1⟫ ∧
      (p n).1.2.val = reflect (normal Ω (p n).1.1) (incoming z p n) := by
  cases n
  · exact ⟨h.first.2.2.2.1,h.first.2.2.2.2.1⟩
  · exact ⟨(h.next _).2.2.2.1,(h.next _).2.2.2.2.1⟩

theorem incoming_unit (z : State d) (p : ℕ → Stamp d) (n : ℕ) :
    ‖incoming z p n‖ = 1 := by cases n <;> simp [incoming]

theorem Ray.reverse_law (h : Ray Ω z p) (n : ℕ) :
    0 < ⟪-(p n).1.2.val,normal Ω (p n).1.1⟫ ∧
      -incoming z p n = reflect (normal Ω (p n).1.1) (-(p n).1.2.val) := by
  obtain ⟨ha,he⟩ := h.law n
  have hu := normal_unit_of_reflection (incoming_unit z p n)
    (by rw [← he]; simp) ha
  rw [he]
  constructor
  · simp only [inner_neg_left,reflect,inner_sub_left,real_inner_smul_left,hu,mul_one]
    linarith
  · have hneg : ∀ N v : V d, reflect N (-v) = -reflect N v := by
      intro N v
      rw [reflect,inner_neg_left,mul_neg,neg_smul,reflect]
      abel
    rw [hneg,reflect_involutive hu]

end Impact

end Weyl

