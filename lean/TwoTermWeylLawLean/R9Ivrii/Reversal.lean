module
public import TwoTermWeylLawLean.R9Ivrii.Exceptional
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-! ## Reversibility on regular flights

The return time on the reversed chord is proved to be the first one.
Thus injectivity on the regular section does not depend on convexity. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff RealInnerProductSpace
namespace Ivrii

variable {d : ℕ} {Ω : Set (E d)} {z : State d}

def turn (Ω : Set (E d)) (z : State d) := reverseVel (incoming Ω z)

theorem turn_inward (h : Domain ∞ Ω) (hz : z ∈ sectionSpace Ω) :
    turn Ω z ∈ sectionSpace Ω := by
  have hn := h.normal_unit hz.1
  refine ⟨hz.1,(norm_neg _).trans ((norm_reflect hn).trans hz.2.1),?_⟩
  change 0 < ⟪normal Ω (pos z),-reflect (normal Ω (pos z)) (vel z)⟫
  rw [inner_neg_right,reflect,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn]
  linarith [hz.2.2]

theorem reflect_neg (n v : E d) : reflect n (-v) = -reflect n v := by
  rw [reflect,reflect,inner_neg_right,mul_neg,neg_smul,neg_sub,sub_neg_eq_add,neg_add_eq_sub]

theorem turn_twice (h : Domain ∞ Ω) (hz : z ∈ sectionSpace Ω) : turn Ω (turn Ω z) = z := by
  simp only [turn,reverseVel,incoming,pos_state,vel_state,reflect_neg,neg_neg,
    reflect_twice (h.normal_unit hz.1),eta_state]

theorem reversed_ray (h : Domain ∞ Ω) (ht : Transverse Ω z) (s : ℝ) :
    ray (turn Ω (B Ω z)) s = ray z (flight Ω z - s) := by
  rw [turn,incoming_bounce h ht]
  simp only [reverseVel,along,ray,pos_state,vel_state,sub_smul,smul_neg]
  module

theorem reversed_first (h : Domain ∞ Ω) (hz : z ∈ sectionSpace Ω) (ht : Transverse Ω z) :
    flight Ω (turn Ω (B Ω z)) = flight Ω z ∧ First Ω (turn Ω (B Ω z)) := by
  have hr := turn_inward h (ht.next h hz.2.1)
  apply first_of_no_hit h hr ht.1.positive
  · rw [reversed_ray h ht,sub_self]
    simpa [ray] using hz.1
  · intro s hs
    rw [reversed_ray h ht]
    exact no_earlier (sub_pos.mpr hs.2) (sub_lt_self _ hs.1)

theorem reversed_step (h : Domain ∞ Ω) (hz : z ∈ sectionSpace Ω) (ht : Transverse Ω z) :
    Transverse Ω (turn Ω (B Ω z)) ∧ B Ω (turn Ω (B Ω z)) = turn Ω z := by
  obtain ⟨he,hf⟩ := reversed_first h hz ht
  have hp : impact Ω (turn Ω (B Ω z)) = pos z := by
    rw [impact,he,reversed_ray h ht,sub_self]
    simp [ray]
  have hv : vel (turn Ω (B Ω z)) = -vel z := by rw [turn,incoming_bounce h ht]; rfl
  refine ⟨⟨hf,?_⟩,?_⟩
  · rw [hp,hv,inner_neg_right]
    exact neg_neg_of_pos hz.2.2
  · rw [B,hp,hv,reflect_neg]
    rfl

def backwardStep (Ω : Set (E d)) := turn Ω ∘ B Ω ∘ turn Ω

theorem backward_left (h : Domain ∞ Ω) :
    LeftInvOn (backwardStep Ω) (B Ω) (regularStep Ω) := by
  rintro y ⟨hy,ht⟩
  rw [backwardStep,Function.comp_apply,Function.comp_apply,(reversed_step h hy ht).2,
    turn_twice h hy]

theorem Domain.step_injective (h : Domain ∞ Ω) : InjOn (B Ω) (regularStep Ω) :=
  (backward_left h).injOn

theorem turn_extension (h : Domain ∞ Ω) (hz : z ∈ sectionSpace Ω) :
    ∃ R : State d → State d, ContDiffAt ℝ ∞ R z ∧
      ∀ᶠ y in 𝓝 z, y ∈ sectionSpace Ω → R y = turn Ω y := by
  obtain ⟨N,hN,he⟩ := h.normal_extension hz.1
  have hp := pos_smooth.contDiffAt (x := z)
  have hv := vel_smooth.contDiffAt (x := z)
  have hn := hN.comp z hp
  refine ⟨fun y => state (pos y) (-reflect (N (pos y)) (vel y)),
    WithLp.contDiff_toLp.contDiffAt.comp z (hp.prodMk
      (hv.sub ((contDiffAt_const.mul (hn.inner ℝ hv)).smul hn)).neg),?_⟩
  filter_upwards [hp.continuousAt.eventually he] with y hy
  intro hs
  rw [hy hs.1]
  rfl

theorem backward_extension (h : Domain ∞ Ω) (hz : z ∈ regularStep Ω) :
    ∃ R : State d → State d, ContDiffAt ℝ ∞ R (B Ω z) ∧
      ∀ᶠ y in 𝓝 (B Ω z), y ∈ sectionSpace Ω → R y = backwardStep Ω y := by
  have ht := hz.2.next h hz.1.2.1
  obtain ⟨a,ha,hea⟩ := turn_extension h ht
  have ha' : a (B Ω z) ∈ regularStep Ω := by
    rw [hea.self_of_nhds ht]
    exact ⟨turn_inward h ht,(reversed_step h hz.1 hz.2).1⟩
  obtain ⟨b,hb,heb⟩ := ha'.2.extension h ha'.1
  have hb' : b (a (B Ω z)) ∈ sectionSpace Ω := by
    rw [(heb.self_of_nhds ha'.1).2]
    exact ha'.2.next h ha'.1.2.1
  obtain ⟨c,hc,hec⟩ := turn_extension h hb'
  refine ⟨c ∘ b ∘ a,(hc.comp _ hb).comp _ ha,?_⟩
  filter_upwards [hea,ha.continuousAt.eventually heb,
    (hb.comp _ ha).continuousAt.eventually hec] with y h1 h2 h3
  intro hy
  have hya : a y ∈ sectionSpace Ω := by rw [h1 hy];exact turn_inward h hy
  obtain ⟨hty,hey⟩ := h2 hya
  have hyb : b (a y) ∈ sectionSpace Ω := by rw [hey];exact hty.next h hya.2.1
  change c (b (a y)) = turn Ω (B Ω (turn Ω y))
  have hz' : c (b (a y)) = turn Ω (b (a y)) := h3 hyb
  rw [hz',hey,h1 hy]

end Ivrii
