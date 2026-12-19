module
public import TwoTermWeylLawLean.R9Ivrii.TwoChords
public import TwoTermWeylLawLean.R9Ivrii.Sharp

/-! ## The optimal order for two collisions, Appendix A

The argument works for nonconvex tables. It uses no constraint on
the curvatures at the endpoints of a normal chord. -/

public section
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace
namespace Ivrii

variable {d : ℕ} {Ω : Set (E d)} {z : State d}

theorem detected_two (hd : 2 ≤ d) (h : Domain ∞ Ω) (hz : z ∈ fixed Ω 2) :
    Detected Ω 2 z 1 := by
  by_contra hn
  obtain ⟨w,hw,hwv,c,hcz,hc,hp,hs,hv⟩ := vary_direction hd hz.1.1
  have hD := undetected_variation h hz hn hcz hc hs
  have ht : Transverse Ω (c 0) := by rw [hcz]; exact hz.1.2 0 (by decide)
  have ht' : Transverse Ω (B Ω (c 0)) := by rw [hcz]; exact hz.1.2 1 (by decide)
  obtain ⟨ha,hb,hs'⟩ := curve_bounce h hc hs ht
  obtain ⟨hb',_,hs''⟩ := curve_bounce h hb hs' ht'
  have hm := zero_normal_variation h hs'' (zero_position_variation hD hp)
  have hk : DifferentiableAt ℝ (impulse Ω ∘ c) 0 :=
    (differentiableAt_const (2 : ℝ)).mul (hm.differentiableAt.inner ℝ
      ((vel_smooth.differentiable (by simp)).differentiableAt.comp 0 hb))
  have hx := inner_zero_variation w
    (show HasDerivAt (fun t => pos (displacement Ω 2 (c t))) 0 0 from
      (Ball.location d).hasFDerivAt.comp_hasDerivAt 0 hD)
  have hu := inner_zero_variation w
    (show HasDerivAt (fun t => vel (displacement Ω 2 (c t))) 0 0 from
      (Ball.direction d).hasFDerivAt.comp_hasDerivAt 0 hD)
  refine projected_contradiction hx hv hu (inner_zero_variation w hm) ha hb' hk ?_ ?_ ?_
    (sq_pos_of_pos (norm_pos_iff.mpr hw)) ht.1.positive ht'.1.positive
    (fun t => projected_chords Ω (c t) w)
  · rw [hcz,hwv]
  · have he : displacement Ω 2 z = 0 := sub_eq_zero.mpr hz.2
    rw [hcz,he,show vel (0 : State d) = 0 from rfl,inner_zero_right]
  · rw [Function.comp_apply,hcz,lastNormal,show B Ω (B Ω z) = z from hz.2,
      ← two_normal h hz,hwv]

theorem exact_two (hd : 2 ≤ d) (h : Domain ∞ Ω) (hz : z ∈ fixed Ω 2) :
    ExactOrder Ω 2 z 1 :=
  ⟨detected_two hd h hz,fun _ h' => h'.1⟩

theorem optimal_two (hd : 2 ≤ d) : Optimal d 2 1 :=
  ⟨⟨Nat.one_pos,fun _ h _ hz => ⟨1,le_rfl,detected_two hd h hz⟩⟩,fun _ h' => h'.1⟩

theorem finite_order_from_three (hd : 2 ≤ d) (h : Domain ∞ Ω)
    (hj : ∀ q : ℕ, 3 ≤ q → ∀ z ∈ fixed Ω q, ∃ k, Detected Ω q z k) :
    FiniteOrder Ω := by
  intro q hq z hz
  rcases (show q = 1 ∨ q = 2 ∨ 3 ≤ q by omega) with rfl | rfl | hq'
  · rw [fixed_one_empty] at hz
    exact hz.elim
  · exact ⟨1,detected_two hd h hz⟩
  · exact hj q hq' z hz

/-- Exact remaining obligations for Theorem A after the geometric and
measure reductions. This equivalence does not discharge either obligation. -/
theorem theoremA_iff :
    TheoremA ↔ ∀ d : ℕ, 2 ≤ d → ∀ Ω : Set (E d), Domain ∞ Ω →
      (∀ q : ℕ, 3 ≤ q → ∀ z ∈ fixed Ω q, ∃ k, Detected Ω q z k) ∧
      flowMeasure Ω (exceptional Ω) = 0 := by
  constructor
  · intro h d hd Ω hΩ
    obtain ⟨hf,_,he,_⟩ := (h d hd).2 Ω hΩ
    exact ⟨fun q hq => hf q (by omega),he⟩
  · intro h d hd
    refine ⟨Ball.sharp hd,fun Ω hΩ => ?_⟩
    obtain ⟨hj,he⟩ := h d hd Ω hΩ
    have hf := finite_order_from_three hd hΩ hj
    exact ⟨hf,hf.nullity hd,he,hf.section_cover hΩ,hf.flow_cover hd hΩ,hf.dimensions hd⟩

end Ivrii
