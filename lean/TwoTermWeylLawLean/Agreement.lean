module

public import TwoTermWeylLawLean.Lift

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics Metric
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl

variable {d : ℕ} {Ω : Set (V d)} {z : State d} {o : Orbit d}
  {γ δ : ℝ → Phase d} {I J : Set ℝ} {s : ℝ} {x v : V d}

theorem Straight.local_eq (h : Straight I γ s x v) (g : Straight J δ s x v)
    (hsub : I ⊆ J) (he : γ s = δ s) : γ =ᶠ[𝓝[I] s] δ := by
  have hs : I ⊆ insert s (I \ {s}) := by
    intro t ht
    by_cases ht' : t = s
    · exact Or.inl ht'
    · exact Or.inr ⟨ht,ht'⟩
  apply Eventually.filter_mono (nhdsWithin_mono s hs)
  rw [nhdsWithin_insert, eventually_sup]
  refine ⟨he,?_⟩
  exact EventuallyEq.trans h (EventuallyEq.symm (Eventually.filter_mono
    (nhdsWithin_mono s (sdiff_subset_sdiff_left hsub)) g))

theorem Generalized.inside (h : Generalized Ω z I γ) (hs : s ∈ I)
    (hΩ : IsOpen Ω) (hx : (γ s).1 ∈ Ω) : Straight I γ s (γ s).1 (γ s).2 := by
  rcases h.2.2.2.2 s hs with hi | hb
  · exact hi.2.2
  · exact (hb.1.2 (hΩ.interior_eq.symm ▸ hx)).elim

theorem Generalized.at_wall (h : Generalized Ω z I γ) (hs : s ∈ I)
    (hx : (γ s).1 ∉ Ω) (hv : ‖(γ s).2‖ < 1) :
    let N := normal Ω (γ s).1
    let c := Real.sqrt (1 - ‖(γ s).2‖ ^ 2)
    Straight (I ∩ Iic s) γ s (γ s).1 ((γ s).2 + c • N) ∧
    Straight (I ∩ Ici s) γ s (γ s).1 ((γ s).2 - c • N) := by
  rcases h.2.2.2.2 s hs with hi | hb
  · exact (hx hi.1).elim
  rcases hb.2.2.2.2.2 with hh | hg
  · exact hh.2
  · exact (hv.ne hg.1).elim

theorem Generalized.pos_continuous (h : Generalized Ω z I γ) (hs : s ∈ I) :
    ContinuousWithinAt (fun t => (γ t).1) I s := by
  rcases h.2.2.2.2 s hs with hi | hb
  · have hc : ContinuousWithinAt γ (I \ {s}) s := hi.2.2.limit
    exact (continuousWithinAt_sdiff_self.mp hc).fst
  · exact hb.2.2.1

theorem Generalized.projection (h : Generalized Ω z I γ) (hs : s ∈ I)
    (hx : (γ s).1 ∉ Ω) :
    Tendsto (fun t => tang (normal Ω (γ t).1) (γ t).2) (𝓝[I] s) (𝓝 (γ s).2) := by
  rcases h.2.2.2.2 s hs with hi | hb
  · exact (hx hi.1).elim
  have ht := hb.2.2.2.1
  unfold ContinuousWithinAt at ht
  have he : tang (normal Ω (γ s).1) (γ s).2 = (γ s).2 := by
    rw [tang,hb.2.1,zero_smul,sub_zero]
  dsimp only at ht
  rw [he] at ht
  exact ht

theorem separate_limits {F : Type} [MetricSpace F] {f g : ℝ → F} {a b : F}
    (hf : Tendsto f (𝓝[I] s) (𝓝 a)) (hg : Tendsto g (𝓝[I] s) (𝓝 b))
    (hne : a ≠ b) : ∀ᶠ t in 𝓝[I] s, f t ≠ g t := by
  filter_upwards [(hf.dist hg).eventually_ne (dist_ne_zero.mpr hne)] with t ht
  exact dist_ne_zero.mp ht

/-- Only the two local propagation rules and the relevant components of
compressed continuity. No restriction on how to continue at a glancing
point is needed. The allowed class is intentionally larger here than in
the definition of Generalized. -/
structure Propagation (Ω : Set (V d)) (z : State d) (I : Set ℝ) (γ : ℝ → Phase d) : Prop where
  interval : I.OrdConnected
  start : 0 ∈ I
  initial : z.1 ∈ Ω
  value : γ 0 = (z.1, z.2.val)
  pos_continuous : ∀ {s}, s ∈ I → ContinuousWithinAt (fun t => (γ t).1) I s
  projection : ∀ {s}, s ∈ I → (γ s).1 ∉ Ω →
    Tendsto (fun t => tang (normal Ω (γ t).1) (γ t).2) (𝓝[I] s) (𝓝 (γ s).2)
  inside : ∀ {s}, s ∈ I → (γ s).1 ∈ Ω → Straight I γ s (γ s).1 (γ s).2
  at_wall : ∀ {s}, s ∈ I → (γ s).1 ∉ Ω → ‖(γ s).2‖ < 1 →
    let N := normal Ω (γ s).1
    let c := Real.sqrt (1 - ‖(γ s).2‖ ^ 2)
    Straight (I ∩ Iic s) γ s (γ s).1 ((γ s).2 + c • N) ∧
    Straight (I ∩ Ici s) γ s (γ s).1 ((γ s).2 - c • N)

theorem Generalized.propagation (h : Generalized Ω z I γ) (hΩ : IsOpen Ω) :
    Propagation Ω z I γ :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,fun hs => h.pos_continuous hs,
    fun hs => h.projection hs,fun hs => h.inside hs hΩ,fun hs => h.at_wall hs⟩

/-- Inequality of two compressed curves is relatively open, even at
a singular hit. Only continuity is used at glancing. -/
theorem Propagation.separated (h : Propagation Ω z I γ) (g : Generalized Ω z J δ)
    (hΩ : IsOpen Ω) (hs : s ∈ I) (hsub : I ⊆ J) (hne : γ s ≠ δ s) :
    ∀ᶠ t in 𝓝[I] s, γ t ≠ δ t := by
  have hs' := hsub hs
  have hh := nhdsWithin_mono s hsub
  by_cases he : (γ s).1 = (δ s).1
  · have hv : (γ s).2 ≠ (δ s).2 := fun h' => hne (Prod.ext he h')
    by_cases hx : (γ s).1 ∈ Ω
    · have h₁ : ContinuousWithinAt γ (I \ {s}) s := (h.inside hs hx).limit
      have h₂ : ContinuousWithinAt δ (J \ {s}) s := (g.inside hs' hΩ (he ▸ hx)).limit
      exact separate_limits (continuousWithinAt_sdiff_self.mp h₁)
        ((continuousWithinAt_sdiff_self.mp h₂).mono hsub) hne
    · filter_upwards [separate_limits (h.projection hs hx)
        ((g.projection hs' (he ▸ hx)).mono_left hh) hv] with t ht
      exact fun eq => ht (by rw [eq])
  · filter_upwards [separate_limits (h.pos_continuous hs)
      ((g.pos_continuous hs').mono hsub) he] with t ht
    exact fun eq => ht (congrArg Prod.fst eq)

theorem Regular.nonglancing (h : Regular Ω z o) (hΩ : IsOpen Ω)
    (hx : (o.curve Ω s).1 ∉ Ω) : ‖(o.curve Ω s).2‖ < 1 := by
  obtain ⟨i,hi⟩ := h.cover s
  rcases hi.1.eq_or_lt with he | hl
  · subst s
    rw [h.curve_hit hΩ]
    exact (hyperbolic_split (h.speed (i-1)) (h.unitNormal i) (h.incidence i)).1
  · have hs : s ∈ Ioo (o.t i) (o.t (i+1)) := ⟨hl,hi.2⟩
    rw [h.curve_open hs] at hx
    exact (hx (h.openFlight i s hs)).elim

theorem Regular.local_agreement (ho : Regular Ω z o) (hΩ : Domain Ω)
    (h : Propagation Ω z I γ) (hs : s ∈ I) (he : γ s = o.curve Ω s) :
    γ =ᶠ[𝓝[I] s] o.curve Ω := by
  have g := ho.generalized hΩ
  have hs' : s ∈ (univ : Set ℝ) := mem_univ _
  by_cases hx : (o.curve Ω s).1 ∈ Ω
  · have h₁ := h.inside hs (he.symm ▸ hx)
    rw [he] at h₁
    exact h₁.local_eq (g.inside hs' hΩ.2.2.1 hx) (subset_univ _) he
  · have hv := ho.nonglancing hΩ.2.2.1 hx
    have h₁ := h.at_wall hs (he.symm ▸ hx) (he.symm ▸ hv)
    have h₂ := g.at_wall hs' hx hv
    dsimp only at h₁ h₂
    rw [he] at h₁
    rw [← nhdsWithinLE_sup_nhdsWithinGE s, EventuallyEq, eventually_sup]
    exact ⟨h₁.1.local_eq h₂.1 (inter_subset_inter (subset_univ _) Subset.rfl) he,
      h₁.2.local_eq h₂.2 (inter_subset_inter (subset_univ _) Subset.rfl) he⟩

/-- Relative openness at agreement and disagreement propagates equality
from the initial point across any connected time domain. -/
theorem Regular.propagation_eq (ho : Regular Ω z o) (hΩ : Domain Ω)
    (h : Propagation Ω z I γ) : EqOn γ (o.curve Ω) I := by
  intro s hs
  let P := fun x y => γ x = o.curve Ω x ↔ γ y = o.curve Ω y
  have hstep : ∀ x ∈ I, ∀ᶠ y in 𝓝[I] x, P x y := by
    intro x hx
    by_cases he : γ x = o.curve Ω x
    · filter_upwards [ho.local_agreement hΩ h hx he] with y hy
      exact iff_of_true he hy
    · filter_upwards [h.separated (ho.generalized hΩ) hΩ.2.2.1 hx
        (subset_univ _) he] with y hy
      exact iff_of_false he hy
  have hiff := h.interval.isPreconnected.induction₂ P hstep
    (fun _ _ _ _ _ _ h₁ h₂ => Iff.trans h₁ h₂)
    (fun _ _ _ _ h₁ => Iff.symm h₁) h.start hs
  have h0 := h.value.trans (ho.generalized hΩ).2.2.2.1.symm
  exact hiff.mp h0

theorem Regular.agrees (ho : Regular Ω z o) (hΩ : Domain Ω) : Agrees Ω z o := by
  intro I γ h s hs i hi hj
  rw [ho.propagation_eq hΩ (h.propagation hΩ.2.2.1) hs,
    Orbit.curve,ho.idx_eq (i := i) ⟨hi,hj⟩]

end Weyl
