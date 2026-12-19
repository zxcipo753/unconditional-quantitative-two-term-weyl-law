module

public import TwoTermWeylLawLean.Reflection
public import TwoTermWeylLawLean.Qualitative

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics Metric
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl

variable {d : ℕ} {Ω : Set (V d)} {z : State d} {o : Orbit d}
  {γ : ℝ → Phase d} {I : Set ℝ} {s : ℝ} {x v : V d}

def obs (Ω : Set (V d)) (u : Phase d) : V d × V d × ℝ :=
  (u.1, tang (normal Ω u.1) u.2, sd Ω u.1 * ⟪u.2,normal Ω u.1⟫)

theorem obs_continuous_boundary (hΩ : Domain Ω) (hx : x ∈ frontier Ω) (v : V d) :
    ContinuousAt (obs Ω) (x,v) := by
  have hX : ContinuousAt (fun u : Phase d => u.1) (x,v) := continuousAt_fst
  have hV : ContinuousAt (fun u : Phase d => u.2) (x,v) := continuousAt_snd
  have hN := (normal_continuous hΩ hx).comp hX
  have hD := (hΩ.2.2.2.2 x hx).continuousAt.comp hX
  exact hX.prodMk ((hV.sub ((hV.inner (𝕜 := ℝ) hN).smul hN)).prodMk
    (hD.mul (hV.inner (𝕜 := ℝ) hN)))

theorem obs_tang (hx : x ∈ frontier Ω) (hn : ⟪normal Ω x,normal Ω x⟫ = 1) (v : V d) :
    obs Ω (x,tang (normal Ω x) v) = obs Ω (x,v) := by
  have he : tang (normal Ω x) (tang (normal Ω x) v) = tang (normal Ω x) v := by
    rw [tang, tang_orthogonal hn, zero_smul, sub_zero]
  simp only [obs,he,sd_boundary hx,zero_mul]

theorem Straight.limit (h : Straight I γ s x v) :
    Tendsto γ (𝓝[I \ {s}] s) (𝓝 (x,v)) := by
  have hc : Continuous (fun t : ℝ => (x + (t-s) • v,v)) := by fun_prop
  have ht := hc.continuousAt (x := s) |>.continuousWithinAt (s := I \ {s})
  have ht' : Tendsto (fun t : ℝ => (x + (t-s) • v,v)) (𝓝[I \ {s}] s) (𝓝 (x,v)) := by
    simpa only [ContinuousWithinAt,sub_self,zero_smul,add_zero] using ht
  exact ht'.congr' (EventuallyEq.symm h)

theorem Regular.straight_interior (h : Regular Ω z o) {i : ℤ}
    (hs : s ∈ Ioo (o.t i) (o.t (i+1))) :
    Straight univ (o.curve Ω) s (o.atFlight i s) (o.u i) := by
  have hh : Ioo (o.t i) (o.t (i+1)) ∈ 𝓝 s := isOpen_Ioo.mem_nhds hs
  filter_upwards [mem_nhdsWithin_of_mem_nhds hh] with t ht
  rw [h.curve_open ht]
  congr 1
  unfold Orbit.atFlight
  module

theorem Regular.straight_left (h : Regular Ω z o) (i : ℤ) :
    Straight (univ ∩ Iic (o.t i)) (o.curve Ω) (o.t i) (o.y i) (o.u (i-1)) := by
  have hp : o.t (i-1) < o.t i := h.mono (by omega)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hp)] with t ht ht'
  have hr : t < o.t i := lt_of_le_of_ne ht.1.2 ht.2
  have ho : t ∈ Ioo (o.t (i-1)) (o.t (i-1+1)) :=
    ⟨ht',by simpa using hr⟩
  rw [h.curve_open ho]
  have he : o.atFlight (i-1) (o.t i) = o.y i := by simpa using h.endpt (i-1)
  rw [← he]
  congr 1
  unfold Orbit.atFlight
  module

theorem Regular.straight_right (h : Regular Ω z o) (i : ℤ) :
    Straight (univ ∩ Ici (o.t i)) (o.curve Ω) (o.t i) (o.y i) (o.u i) := by
  have hp : o.t i < o.t (i+1) := h.mono (by omega)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp)] with t ht ht'
  have hl : o.t i < t := lt_of_le_of_ne ht.1.2 (Ne.symm ht.2)
  exact h.curve_open (i := i) ⟨hl,ht'⟩

theorem Regular.obs_hit (h : Regular Ω z o) (hΩ : Domain Ω) (i : ℤ) :
    ContinuousWithinAt (obs Ω ∘ o.curve Ω) univ (o.t i) := by
  have hx := h.hit i
  have hn := h.unitNormal i
  have hl := (obs_continuous_boundary hΩ hx _).tendsto.comp (h.straight_left i).limit
  have hr := (obs_continuous_boundary hΩ hx _).tendsto.comp (h.straight_right i).limit
  have he : obs Ω (o.y i,o.u i) = obs Ω (o.y i,o.u (i-1)) := by
    simp only [obs, h.turn i, tang_reflect hn, sd_boundary hx, zero_mul]
  rw [he] at hr
  apply continuousWithinAt_iff_continuous_left'_right'.mpr
  unfold ContinuousWithinAt
  rw [Function.comp_apply,h.curve_hit hΩ.2.2.1,obs_tang hx hn]
  constructor
  · exact hl.mono_left (nhdsWithin_mono _ fun t ht =>
      ⟨⟨ht.1,le_of_lt ht.2⟩,ne_of_lt ht.2⟩)
  · exact hr.mono_left (nhdsWithin_mono _ fun t ht =>
      ⟨⟨ht.1,le_of_lt ht.2⟩,ne_of_gt ht.2⟩)

theorem Regular.generalized (h : Regular Ω z o) (hΩ : Domain Ω) :
    Generalized Ω z univ (o.curve Ω) := by
  refine ⟨ordConnected_univ,mem_univ _,h.1,?_,?_⟩
  · have hs : (0 : ℝ) ∈ Ioo (o.t 0) (o.t (0+1)) := ⟨h.2.1,by simpa using h.2.2.1⟩
    rw [h.curve_open hs,h.2.2.2.1,h.2.2.2.2.1]
  · intro t _
    obtain ⟨i,hi⟩ := h.cover t
    rcases hi.1.eq_or_lt with he | hl
    · subst t
      have hn := h.unitNormal i
      have hobs := h.obs_hit hΩ i
      have hs := hyperbolic_split (h.speed (i-1)) hn (h.incidence i)
      dsimp only
      rw [h.curve_hit hΩ.2.2.1 i]
      refine Or.inr ⟨h.hit i, tang_orthogonal hn _, hobs.fst, hobs.snd.fst, hobs.snd.snd,
        Or.inl ⟨hs.1,?_⟩⟩
      dsimp only
      rw [hs.2.1,hs.2.2,← h.turn i]
      exact ⟨h.straight_left i,h.straight_right i⟩
    · have ht : t ∈ Ioo (o.t i) (o.t (i+1)) := ⟨hl,hi.2⟩
      dsimp only
      rw [h.curve_open ht]
      exact Or.inl ⟨h.openFlight i t ht,h.speed i,h.straight_interior ht⟩

theorem regular_return_generalized (hΩ : Domain Ω) (hr : RegularReturn Ω z) :
    Returns Ω z true := by
  obtain ⟨o,ho,j,hj,s,hs,hx,hu⟩ := hr
  have ht : 0 < s := ho.2.2.1.trans_le
    ((ho.mono.monotone (by exact_mod_cast hj : (1 : ℤ) ≤ j)).trans hs.1)
  have he : o.curve Ω s = (z.1,z.2.val) := by
    rw [Orbit.curve,ho.idx_eq hs,hx,hu,compress]
    simp only [ho.1,ite_true]
  exact ⟨univ,o.curve Ω,ho.generalized hΩ,s,mem_univ _,ht,
    congrArg Prod.fst he,fun _ => congrArg Prod.snd he⟩

end Weyl

