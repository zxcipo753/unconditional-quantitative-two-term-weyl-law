module
public import TwoTermWeylLawLean.R9Ivrii.SectionVariation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! ## The two-chord variation

Project the sum of two successive chords onto a vector tangent to the
initial impact. At the second collision express the previous velocity
by the new one plus a normal impulse. This avoids differentiating the
curvature at the other end of the chord. -/

@[expose] public section
noncomputable section
open Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace Ivrii

variable {d : ℕ} {Ω : Set (E d)} {z : State d} {c : ℝ → State d}

theorem curve_bounce (h : Domain ∞ Ω) (hc : DifferentiableAt ℝ c 0)
    (hs : ∀ᶠ t in 𝓝 0, c t ∈ sectionSpace Ω) (ht : Transverse Ω (c 0)) :
    DifferentiableAt ℝ (flight Ω ∘ c) 0 ∧ DifferentiableAt ℝ (B Ω ∘ c) 0 ∧
      ∀ᶠ t in 𝓝 0, B Ω (c t) ∈ sectionSpace Ω := by
  obtain ⟨b,hb,hb'⟩ := ht.extension h hs.self_of_nhds
  obtain ⟨τ,hτ,_,hτ'⟩ := ht.roof h hs.self_of_nhds
  refine ⟨((hτ.differentiableAt (by simp)).comp 0 hc).congr_of_eventuallyEq ?_,
    ((hb.differentiableAt (by simp)).comp 0 hc).congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [hc.continuousAt.eventually hτ',hs] with t ht' hs'
    exact (ht' hs').1.symm
  · filter_upwards [hc.continuousAt.eventually hb',hs] with t ht' hs'
    exact (ht' hs').2.symm
  · filter_upwards [hc.continuousAt.eventually hb',hs] with t ht' hs'
    exact (ht' hs').1.next h hs'.2.1

def lastNormal (Ω : Set (E d)) (z : State d) := normal Ω (pos (B Ω (B Ω z)))
def impulse (Ω : Set (E d)) (z : State d) := 2 * ⟪lastNormal Ω z,vel (B Ω z)⟫

theorem projected_chords (Ω : Set (E d)) (z : State d) (w : E d) :
    ⟪w, pos (displacement Ω 2 z)⟫ =
    flight Ω z * ⟪w,vel z⟫ + flight Ω (B Ω z) *
      (⟪w, vel z⟫ + ⟪w,vel (displacement Ω 2 z)⟫ + impulse Ω z * ⟪w,lastNormal Ω z⟫) := by
  have hp : pos (displacement Ω 2 z) = pos (B Ω (B Ω z)) - pos z := rfl
  have hv : vel (displacement Ω 2 z) = vel (B Ω (B Ω z)) - vel z := rfl
  have he : vel (B Ω (B Ω z)) = vel (B Ω z) - impulse Ω z • lastNormal Ω z := rfl
  rw [hp,hv,he,pos_B,pos_B]
  simp only [inner_add_right,inner_sub_right,real_inner_smul_right]
  ring

theorem projected_contradiction {x v u m a b k : ℝ → ℝ} {r : ℝ}
    (hx : HasDerivAt x 0 0) (hv : HasDerivAt v r 0) (hu : HasDerivAt u 0 0)
    (hm : HasDerivAt m 0 0) (ha : DifferentiableAt ℝ a 0) (hb : DifferentiableAt ℝ b 0)
    (hk : DifferentiableAt ℝ k 0) (h0 : v 0 = 0) (h1 : u 0 = 0) (h2 : m 0 = 0)
    (h3 : 0 < r) (h4 : 0 < a 0) (h5 : 0 < b 0)
    (he : ∀ t, x t = a t * v t + b t * (v t + u t + k t * m t)) : False := by
  have hd := (ha.hasDerivAt.mul hv).add (hb.hasDerivAt.mul
    ((hv.add hu).add (hk.hasDerivAt.mul hm)))
  have hh := hx.unique (hd.congr_of_eventuallyEq (Eventually.of_forall he))
  simp only [Pi.add_apply,Pi.mul_apply,h0,h1,h2,mul_zero,zero_add,add_zero] at hh
  exact (add_pos (mul_pos h4 h3) (mul_pos h5 h3)).ne hh

theorem zero_position_variation (h : HasDerivAt (fun t => displacement Ω 2 (c t)) 0 0)
    (hp : ∀ t, pos (c t) = pos z) :
    HasDerivAt (fun t => pos (B Ω (B Ω (c t)))) 0 0 := by
  have hd : HasDerivAt (fun t => pos (displacement Ω 2 (c t))) 0 0 :=
    (Ball.location d).hasFDerivAt.comp_hasDerivAt 0 h
  apply (hd.add_const (pos z)).congr_of_eventuallyEq
  filter_upwards with t
  change pos (B Ω (B Ω (c t))) = pos (B Ω (B Ω (c t))) - pos (c t) + pos z
  rw [hp,sub_add_cancel]

theorem zero_normal_variation (h : Domain ∞ Ω)
    (hs : ∀ᶠ t in 𝓝 0, B Ω (B Ω (c t)) ∈ sectionSpace Ω)
    (hp : HasDerivAt (fun t => pos (B Ω (B Ω (c t)))) 0 0) :
    HasDerivAt (lastNormal Ω ∘ c) 0 0 := by
  obtain ⟨N,hN,he⟩ := h.normal_extension hs.self_of_nhds.1
  have hn := (hN.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hp
  rw [map_zero] at hn
  apply hn.congr_of_eventuallyEq
  filter_upwards [hp.continuousAt.eventually he,hs] with t ht ht'
  exact (ht ht'.1).symm

theorem inner_zero_variation {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (w : X) {u : ℝ → X} (hu : HasDerivAt u 0 0) :
    HasDerivAt (fun t => ⟪w,u t⟫) 0 0 := by
  simpa only [inner_zero_right,inner_zero_left,zero_add] using!
    (hasDerivAt_const (0 : ℝ) w).inner ℝ hu

end Ivrii
