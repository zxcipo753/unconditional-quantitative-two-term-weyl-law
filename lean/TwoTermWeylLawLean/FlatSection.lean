module

public import TwoTermWeylLawLean.ContactGerm
public import TwoTermWeylLawLean.IncomingChart

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Jet

open Variation

variable {d k j : ℕ}

variable {Ω : Set (V d)} {x : Logbook d} {q : ℕ} {C : Slice d}

def Flat (Ω : Set (V d)) (q j : ℕ) (x : Logbook d) : Prop :=
  ∀ n ∈ Icc 1 j, iteratedFDeriv ℝ n (sectionDefect Ω q x) x.1 = 0

def trail (Ω : Set (V d)) (x : Logbook d) (C : Slice d) (i : ℕ) :=
  itineraryMap Ω x i ∘ C.z

theorem SliceAt.tend (hc : SliceAt x.1 C) : Tendsto C.z (𝓝 0) (𝓝 x.1) := by
  rw [← hc.zero]
  exact hc.smooth.continuous.continuousAt

theorem Cycle.trail_diff (h : Cycle Ω q x) (hΩ : Domain Ω) (hc : SliceAt x.1 C)
    (i : ℕ) (hi : i ≤ q+1) : ContDiffAt ℝ ∞ (trail Ω x C i) 0 := by
  exact ((show ContDiffAt ℝ ∞ (itineraryMap Ω x i) (C.z 0) by
    rw [hc.zero]; exact (h.smooth hΩ i hi).1).comp 0 hc.smooth.contDiffAt)

theorem Cycle.trail_zero (h : Cycle Ω q x) (hΩ : Domain Ω) (hc : SliceAt x.1 C)
    (i : ℕ) (hi : i ≤ q+1) : trail Ω x C i 0 = x.2.1 i := by
  rw [trail,Function.comp_apply,hc.zero,(h.smooth hΩ i hi).2]

theorem Cycle.on_wall (h : Cycle Ω q x) (hΩ : Domain Ω) (hc : SliceAt x.1 C)
    (i : ℕ) (hi : i ≤ q) :
    ∀ᶠ s in 𝓝 0, (trail Ω x C (i+1) s).1 ∈ frontier Ω :=
  hc.tend.eventually (h.wall hΩ i hi)

/-- Restrict Taylor agreement of the two outgoing states to the affine
incoming slice. Order zero follows from the actual return. -/
theorem Cycle.match_trail (h : Cycle Ω q x) (hΩ : Domain Ω) (hc : SliceAt x.1 C)
    (hf : Flat Ω q j x) :
    Match j (trail Ω x C (q+1)) (trail Ω x C 1) := by
  have h₁ := h.smooth hΩ 1 (by omega)
  have h₂ := h.smooth hΩ (q+1) le_rfl
  have he : itineraryMap Ω x (q+1) x.1 = itineraryMap Ω x 1 x.1 :=
    h₂.2.trans (h.endpt.trans h₁.2.symm)
  have ht (n : ℕ) (hn : n ≤ j) :
      iteratedFDeriv ℝ n (itineraryMap Ω x (q+1)) x.1 =
      iteratedFDeriv ℝ n (itineraryMap Ω x 1) x.1 := by
    by_cases hn' : n = 0
    · subst n
      rw [iteratedFDeriv_zero_eq_comp,iteratedFDeriv_zero_eq_comp,
        Function.comp_apply,Function.comp_apply,he]
    have hz := hf n ⟨by omega,hn⟩
    rw [sectionDefect,iteratedFDeriv_sub_apply (h₂.1.of_le (by simp)) (h₁.1.of_le (by simp)),
      sub_eq_zero] at hz
    exact hz
  refine ⟨h.trail_diff hΩ hc _ le_rfl,h.trail_diff hΩ hc 1 (by omega),?_,?_⟩
  · rw [trail,trail,Function.comp_apply,Function.comp_apply,hc.zero,he]
  intro n hn
  have h₁' : ContDiffAt ℝ ∞ (itineraryMap Ω x 1) (C.z 0) := by rw [hc.zero]; exact h₁.1
  have h₂' : ContDiffAt ℝ ∞ (itineraryMap Ω x (q+1)) (C.z 0) := by rw [hc.zero]; exact h₂.1
  rw [trail,trail,iteratedFDeriv_comp h₂' hc.smooth.contDiffAt (by simp),
    iteratedFDeriv_comp h₁' hc.smooth.contDiffAt (by simp),hc.zero]
  exact compose_terms (fun _ _ => rfl) (fun i hi => ht i (hi.trans hn))

def incoming (Ω : Set (V d)) (z : Phase d) := reflect (normal Ω z.1) z.2

theorem incoming_diff (hΩ : Domain Ω) {z : Phase d} (hz : z.1 ∈ frontier Ω) :
    ContDiffAt ℝ ∞ (incoming Ω) z := by
  have hN := (smooth_normal hΩ hz).comp z (contDiffAt_fst (F := V d))
  exact contDiffAt_snd.sub ((contDiffAt_const.mul (contDiffAt_snd.inner ℝ hN)).smul hN)

theorem Cycle.unturn (h : Cycle Ω q x) (hΩ : Domain Ω) (hc : SliceAt x.1 C)
    (i : ℕ) (hi : i ≤ q) :
    (fun s => incoming Ω (trail Ω x C (i+1) s)) =ᶠ[𝓝 0] (fun s => (trail Ω x C i s).2) := by
  filter_upwards [h.on_wall hΩ hc i hi] with s hs
  exact reflect_involutive (normal_self hΩ hs) _

theorem Cycle.match_incoming (h : Cycle Ω q x) (hΩ : Domain Ω) (hc : SliceAt x.1 C)
    (hf : Flat Ω q j x) :
    Match j (fun s => (trail Ω x C q s).2) (fun s => (C.z s).2) := by
  have ht := h.match_trail hΩ hc hf
  have hw := (h.on_wall hΩ hc q le_rfl).self_of_nhds
  have hi := ht.map (incoming_diff hΩ hw)
  exact ((Match.germ hi.left (h.unturn hΩ hc q le_rfl)).symm.trans hi).trans
    (Match.germ hi.right (h.unturn hΩ hc 0 (Nat.zero_le _)))

end Jet
end Weyl
