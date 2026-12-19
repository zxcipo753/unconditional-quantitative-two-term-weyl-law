module
public import TwoTermWeylLawLean.R9Ivrii.Early
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! ## First flight, reflection and the recurrence for the unit ball (§18.4) -/

@[expose] public section
noncomputable section
open Filter Set MeasureTheory InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace
namespace Ivrii.Ball

variable {d : ℕ} {z : State d} {x : E d}

def table (d : ℕ) : Set (E d) := Metric.ball 0 1

def height (x : E d) : ℝ := (2 : ℝ)⁻¹ • (1 - ‖x‖ ^ 2)

theorem height_gradient (x : E d) : gradient height x = -x := by
  apply (toDual ℝ (E d)).injective
  rw [toDual_gradient]
  unfold height
  rw [fderiv_fun_const_smul, fderiv_const_sub, fderiv_norm_sq_apply]
  · ext y
    simp [toDual_apply_apply, innerSL_apply_apply, two_smul]
    ring
  · exact (hasStrictFDerivAt_norm_sq x).hasFDerivAt.differentiableAt.const_sub _

theorem sphere_iff : x ∈ frontier (table d) ↔ ‖x‖ = 1 := by
  rw [table, frontier_ball 0 one_ne_zero, Metric.mem_sphere, dist_zero_right]

theorem height_defines (hx : x ∈ frontier (table d)) : Defines (table d) x height := by
  have hn := sphere_iff.mp hx
  refine ⟨by simp [height, hn], by rw [height_gradient, norm_neg, hn], ?_⟩
  apply Eventually.of_forall
  intro y
  rw [table, Metric.mem_ball, dist_zero_right, height, smul_eq_mul]
  constructor
  · intro hy
    nlinarith [norm_nonneg y]
  · intro hy
    nlinarith [sq_nonneg (‖y‖ - 1)]

theorem height_smooth : ContDiff ℝ ∞ (height (d := d)) :=
  by
    have hs : ContDiff ℝ ∞ (fun y : E d => (1 : ℝ) - ‖y‖^2) :=
      contDiff_const.sub (contDiff_norm_sq ℝ (E := E d))
    have hc : ContDiff ℝ ∞ (fun _ : E d => (2 : ℝ)⁻¹) := contDiff_const
    exact hc.smul hs

theorem smooth (d : ℕ) : Domain ∞ (table d) := by
  refine ⟨Metric.isOpen_ball, Metric.isBounded_ball, ?_, ?_⟩
  · exact (convex_ball (0 : E d) 1).isConnected ⟨0, Metric.mem_ball_self one_pos⟩
  · intro x hx
    exact ⟨height, height_defines hx, univ, univ_mem, height_smooth.contDiffOn⟩

theorem inward (hx : x ∈ frontier (table d)) : normal (table d) x = -x := by
  have hd := height_defines hx
  have hn : gradient height x ≠ 0 := norm_ne_zero_iff.mp (by rw [hd.2.1]; exact one_ne_zero)
  rw [(smooth d).normal_formula hx (height_smooth.differentiable (by simp) x) hd.2.2 hn,
    hd.2.1, inv_one, one_smul, height_gradient]

def incidence (z : State d) : ℝ := -⟪pos z, vel z⟫

theorem section_iff : z ∈ sectionSpace (table d) ↔
    ‖pos z‖ = 1 ∧ ‖vel z‖ = 1 ∧ 0 < incidence z := by
  constructor
  · rintro ⟨hx, hv, h⟩
    rw [inward hx, inner_neg_left] at h
    exact ⟨sphere_iff.mp hx, hv, h⟩
  · rintro ⟨hx, hv, h⟩
    refine ⟨sphere_iff.mpr hx, hv, ?_⟩
    rw [inward (sphere_iff.mpr hx), inner_neg_left]
    exact h

theorem ray_sq (h : z ∈ sectionSpace (table d)) (t : ℝ) :
    ‖ray z t‖ ^ 2 = 1 + t * (t - 2 * incidence z) := by
  obtain ⟨hp, hv, _⟩ := section_iff.mp h
  rw [← real_inner_self_eq_norm_sq]
  simp only [ray, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm (pos z) (vel z)]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hp, hv, incidence]
  ring

theorem hit_iff (h : z ∈ sectionSpace (table d)) {t : ℝ} :
    t ∈ hitTimes (table d) z ↔ t = 2 * incidence z := by
  change 0 < t ∧ ray z t ∈ frontier (table d) ↔ _
  rw [sphere_iff]
  constructor
  · rintro ⟨ht, hn⟩
    have e := ray_sq h t
    rw [hn] at e
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show t * (t - 2 * incidence z) = 0 by
      linarith)).resolve_left ht.ne')
  · rintro rfl
    refine ⟨mul_pos two_pos (section_iff.mp h).2.2, ?_⟩
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [ray_sq h, sub_self, mul_zero, add_zero, one_pow]

theorem flight_eq (h : z ∈ sectionSpace (table d)) : flight (table d) z = 2 * incidence z := by
  have he : hitTimes (table d) z = {2 * incidence z} := Set.ext fun _ => hit_iff h
  rw [flight, he, csInf_singleton]

theorem chord (h : z ∈ sectionSpace (table d)) :
    pos (B (table d) z) = pos z + (2 * incidence z) • vel z := by
  rw [pos_B, flight_eq h]

theorem incoming (h : z ∈ sectionSpace (table d)) :
    ⟪pos (B (table d) z), vel z⟫ = incidence z := by
  rw [chord h, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, h.2.1]
  unfold incidence
  ring

theorem regular (h : z ∈ sectionSpace (table d)) : Transverse (table d) z := by
  have hm := (hit_iff h).mpr (flight_eq h)
  refine ⟨⟨hm, ?_⟩, ?_⟩
  · rintro t ⟨ht, ht'⟩
    rw [table, Metric.mem_ball, dist_zero_right]
    rw [flight_eq h] at ht'
    nlinarith [ray_sq h t, mul_neg_of_pos_of_neg ht (sub_neg.mpr ht'),
      sq_nonneg (‖ray z t‖ - 1)]
  · change ⟪normal (table d) (pos (B (table d) z)), vel z⟫ < 0
    rw [inward (x := pos (B (table d) z)) hm.2, inner_neg_left, incoming h]
    exact neg_neg_of_pos (section_iff.mp h).2.2

theorem next_mem (h : z ∈ sectionSpace (table d)) : B (table d) z ∈ sectionSpace (table d) :=
  (regular h).next (smooth d) h.2.1

theorem outgoing (h : z ∈ sectionSpace (table d)) :
    vel (B (table d) z) = vel z - (2 * incidence z) • pos (B (table d) z) := by
  rw [vel_B, inward (next_mem h).1, reflect, inner_neg_left, incoming h, mul_neg, neg_smul_neg]

theorem invariant (h : z ∈ sectionSpace (table d)) :
    incidence (B (table d) z) = incidence z := by
  change -⟪pos (B (table d) z), vel (B (table d) z)⟫ = _
  rw [outgoing h, inner_sub_right, real_inner_smul_right, incoming h,
    real_inner_self_eq_norm_sq, (section_iff.mp (next_mem h)).1]
  ring

theorem all_hits (h : z ∈ sectionSpace (table d)) (q : ℕ) :
    (B (table d))^[q] z ∈ sectionSpace (table d) ∧
    incidence ((B (table d))^[q] z) = incidence z := by
  induction q with
  | zero => exact ⟨h, rfl⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨next_mem ih.1, (invariant ih.1).trans ih.2⟩

def cosine (z : State d) : ℝ := 1 - 2 * incidence z ^ 2

theorem recurrence (h : z ∈ sectionSpace (table d)) :
    pos (B (table d) (B (table d) z)) = (2 * cosine z) • pos (B (table d) z) - pos z := by
  rw [chord (next_mem h), invariant h, outgoing h, chord h, cosine]
  module

end Ivrii.Ball
