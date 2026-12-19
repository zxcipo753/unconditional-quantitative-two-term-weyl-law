module
public import TwoTermWeylLawLean.R9Ivrii.FromJets
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! ## First collisions and two-bounce geometry for general tables -/

public section
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace
namespace Ivrii

variable {d : ℕ} {Ω : Set (E d)} {z : State d} {x : E d}

@[simp] theorem pos_state (p v : E d) : pos (state p v) = p := rfl
@[simp] theorem vel_state (p v : E d) : vel (state p v) = v := rfl
@[simp] theorem eta_state (z : State d) : state (pos z) (vel z) = z := rfl
@[simp] theorem pos_B (Ω : Set (E d)) (z : State d) :
    pos (B Ω z) = pos z + flight Ω z • vel z := rfl
@[simp] theorem vel_B (Ω : Set (E d)) (z : State d) :
    vel (B Ω z) = reflect (normal Ω (pos (B Ω z))) (vel z) := rfl

theorem Domain.definer (h : Domain ∞ Ω) (hx : x ∈ frontier Ω) :
    ∃ f, Defines Ω x f ∧ ContDiffAt ℝ 1 f x ∧ normal Ω x = gradient f x := by
  obtain ⟨f, hf, U, hu, hd⟩ := h.2.2.2 x hx
  have he : ∃ f, Defines Ω x f ∧ ContDiffAt ℝ 1 f x :=
    ⟨f, hf, (hd.contDiffAt hu).of_le (by simp)⟩
  exact ⟨he.choose, he.choose_spec.1, he.choose_spec.2, by rw [normal, dite_eq_left he]⟩

theorem Domain.normal_unit (h : Domain ∞ Ω) (hx : x ∈ frontier Ω) :
    ‖normal Ω x‖ = 1 := by
  obtain ⟨_, hf, _, he⟩ := h.definer hx
  rw [he, hf.2.1]

theorem First.positive (h : First Ω z) : 0 < flight Ω z := h.1.1

theorem no_earlier {t : ℝ} (ht : 0 < t) (hlt : t < flight Ω z) :
    ray z t ∉ frontier Ω := by
  intro hm
  exact not_lt_of_ge (csInf_le (show BddBelow (hitTimes Ω z) from
    ⟨0, fun _ hi => hi.1.le⟩) (show t ∈ hitTimes Ω z from ⟨ht, hm⟩)) hlt

theorem norm_reflect {n v : E d} (hn : ‖n‖ = 1) : ‖reflect n v‖ = ‖v‖ := by
  have he : ‖reflect n v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [reflect, inner_sub_left, inner_sub_right, real_inner_smul_right,
      real_inner_smul_left, real_inner_comm v n]
    rw [real_inner_self_eq_norm_sq n, hn]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

theorem Transverse.next (h : Transverse Ω z) (hd : Domain ∞ Ω) (hv : ‖vel z‖ = 1) :
    B Ω z ∈ sectionSpace Ω := by
  have hn : ‖normal Ω (impact Ω z)‖ = 1 := hd.normal_unit h.1.1.2
  refine ⟨h.1.1.2, (norm_reflect hn).trans hv, ?_⟩
  change 0 < ⟪normal Ω (impact Ω z), reflect (normal Ω (impact Ω z)) (vel z)⟫
  rw [reflect, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn]
  linarith [h.2]

theorem fixed_one_empty (Ω : Set (E d)) : fixed Ω 1 = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro z ⟨⟨hz, h⟩, he⟩
  have ht : Transverse Ω z := h 0 (by decide)
  have hpos := congrArg pos (show B Ω z = z from he)
  rw [pos_B, add_eq_left] at hpos
  have hv := (smul_eq_zero.mp hpos).resolve_left ht.1.positive.ne'
  have hu := hz.2.1
  rw [hv, norm_zero] at hu
  exact zero_ne_one hu

theorem optimal_one (d : ℕ) : Optimal d 1 1 := by
  refine ⟨⟨Nat.one_pos, ?_⟩, fun _ hj => hj.1⟩
  intro Ω _ z hz
  rw [fixed_one_empty] at hz
  exact hz.elim

theorem two_reverses (hd : Domain ∞ Ω) (h : z ∈ fixed Ω 2) :
    vel (B Ω z) = -vel z ∧ flight Ω (B Ω z) = flight Ω z := by
  obtain ⟨⟨hz, hr⟩, he⟩ := h
  have ht : Transverse Ω z := hr 0 (by decide)
  have ht' : Transverse Ω (B Ω z) := hr 1 (by decide)
  have hp := congrArg pos (show B Ω (B Ω z) = z from he)
  rw [pos_B, pos_B, add_assoc, add_eq_left] at hp
  have hv : flight Ω (B Ω z) • vel (B Ω z) = -(flight Ω z • vel z) :=
    eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hp)
  have hl := congrArg norm hv
  rw [norm_smul, norm_neg, norm_smul, (ht.next hd hz.2.1).2.1, hz.2.1, mul_one,
    mul_one, Real.norm_of_nonneg ht.1.positive.le, Real.norm_of_nonneg ht'.1.positive.le] at hl
  rw [hl, ← smul_neg] at hv
  exact ⟨smul_right_injective (E d) ht.1.positive.ne' hv, hl⟩

/-- After the second reflection the velocity is exactly the inward unit normal. -/
theorem two_normal (hd : Domain ∞ Ω) (h : z ∈ fixed Ω 2) :
    vel z = normal Ω (pos z) := by
  have hrev := (two_reverses hd h).1
  have he : B Ω (B Ω z) = z := h.2
  have hv := vel_B Ω (B Ω z)
  rw [he, hrev, reflect, inner_neg_right] at hv
  let c := ⟪normal Ω (pos z), vel z⟫
  have hh : vel z = c • normal Ω (pos z) := by
    apply smul_right_injective (E d) (show (2 : ℝ) ≠ 0 from two_ne_zero)
    calc
      _ = vel z + vel z := two_smul _ _
      _ = _ := by
        conv_lhs => lhs; rw [hv]
        dsimp [c]
        module
  have hn := hd.normal_unit h.1.1.1
  have hc := congrArg norm hh
  rw [norm_smul, hn, mul_one, h.1.1.2.1, Real.norm_of_nonneg (show 0 ≤ c from h.1.1.2.2.le)]
    at hc
  rw [hh, ← hc, one_smul]

end Ivrii
