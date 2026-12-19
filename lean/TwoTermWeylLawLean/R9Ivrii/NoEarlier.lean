module
public import TwoTermWeylLawLean.R9Ivrii.ImplicitHit

/-! ## Stability of the first-hit property on arbitrary smooth domains

The tube argument is on the normalized closed flight interval. It uses
an implicit time at each endpoint and compactness in the interior. In
particular, a different component of the boundary cannot move into the
open segment. No convexity is used. -/

public section
noncomputable section
open Set Filter
open scoped ContDiff Topology RealInnerProductSpace
namespace Ivrii

theorem compact_tube {X : Type} [TopologicalSpace X] {x : X} {P : X × ℝ → Prop}
    (h : ∀ a ∈ Icc (0 : ℝ) 1, ∀ᶠ w in 𝓝 (x,a), P w) :
    ∀ᶠ y in 𝓝 x, ∀ a ∈ Icc (0 : ℝ) 1, P (y,a) := by
  have hs : ({x} : Set X) ×ˢ Icc (0 : ℝ) 1 ⊆ interior {w | P w} := by
    rintro ⟨y,a⟩ ⟨hy,ha⟩
    obtain rfl := mem_singleton_iff.mp hy
    exact mem_interior_iff_mem_nhds.mpr (h a ha)
  obtain ⟨U,V,hu,_,hx,hv,he⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_Icc isOpen_interior hs
  filter_upwards [hu.mem_nhds (hx (mem_singleton _))] with y hy
  exact fun _ ha => interior_subset (he ⟨hy,hv ha⟩)

variable {d : ℕ} {Ω : Set (E d)} {z : State d} {τ : State d → ℝ}

theorem no_hit_start (h : Domain ∞ Ω) (hz : z ∈ sectionSpace Ω) :
    ∀ᶠ w in 𝓝 (z,(0 : ℝ)), w.1 ∈ sectionSpace Ω → ray w.1 w.2 ∈ frontier Ω → w.2 = 0 := by
  obtain ⟨σ,_,_,hσ⟩ := implicit_hit (t := 0) h
    (by simpa [ray] using hz.1) (by simpa [ray] using hz.2.2.ne')
  have hc : ContinuousAt (fun w : State d × ℝ => (w.1,(0 : ℝ))) (z,0) :=
    (continuous_fst.prodMk continuous_const).continuousAt
  filter_upwards [hσ, hc.eventually hσ] with w hw hw'
  intro hsec hr
  have he : σ w.1 = 0 := hw'.mp (by simpa [ray] using hsec.1)
  exact (hw.mp hr).symm.trans he

theorem no_hit_interval (h : Domain ∞ Ω) (hz : z ∈ sectionSpace Ω)
    (ht : First Ω z) (he : τ z = flight Ω z) (hc : ContinuousAt τ z)
    (hu : ∀ᶠ w in 𝓝 (z,flight Ω z), ray w.1 w.2 ∈ frontier Ω ↔ τ w.1 = w.2) :
    ∀ᶠ y in 𝓝 z, y ∈ sectionSpace Ω → ∀ s ∈ Ioo 0 (τ y), ray y s ∉ frontier Ω := by
  let g (w : State d × ℝ) := (w.1,w.2 * τ w.1)
  have hg (a : ℝ) : ContinuousAt g (z,a) :=
    continuousAt_fst.prodMk (continuousAt_snd.mul (hc.comp continuousAt_fst))
  have hb : ∀ᶠ y in 𝓝 z, ∀ a ∈ Icc (0 : ℝ) 1, y ∈ sectionSpace Ω →
      a ∈ Ioo (0 : ℝ) 1 → ray y (a * τ y) ∉ frontier Ω := by
    refine compact_tube (P := fun w => w.1 ∈ sectionSpace Ω →
      w.2 ∈ Ioo (0 : ℝ) 1 → ray w.1 (w.2 * τ w.1) ∉ frontier Ω) ?_
    intro a ha
    have hp : 0 < τ z := he.symm ▸ ht.positive
    have hpos : ∀ᶠ w in 𝓝 (z,a), 0 < τ w.1 :=
      (hc.comp (continuousAt_fst (p := (z,a)))).eventually (lt_mem_nhds hp)
    rcases ha.1.eq_or_lt with rfl | h0
    · have hst := no_hit_start h hz
      rw [show (z,(0 : ℝ)) = g (z,0) by simp [g]] at hst
      filter_upwards [(hg 0).eventually hst,hpos] with w hw hp'
      intro hy ha' hhit
      exact (mul_pos ha'.1 hp').ne' (hw hy hhit)
    rcases ha.2.eq_or_lt with rfl | h1
    · rw [show (z,flight Ω z) = g (z,1) by simp [g, he]] at hu
      filter_upwards [(hg 1).eventually hu,hpos] with w hw hp'
      intro _ ha' hhit
      exact (mul_lt_of_lt_one_left hp' ha'.2).ne' (hw.mp hhit)
    have hm : ray z (a * τ z) ∈ Ω := ht.2 _ ⟨mul_pos h0 hp,he ▸ mul_lt_of_lt_one_left hp h1⟩
    have hr : ContinuousAt (fun w : State d × ℝ => ray (g w).1 (g w).2) (z,a) :=
      ray_smooth.continuous.continuousAt.comp (hg a)
    filter_upwards [hr (h.1.mem_nhds hm)] with w hw
    intro _ _ hf
    rw [h.1.frontier_eq] at hf
    exact hf.2 hw
  filter_upwards [hb] with y hy
  rintro hsec s ⟨hs,hs'⟩
  have hpy := hs.trans hs'
  have hm := hy (s / τ y)
    ⟨(div_pos hs hpy).le, (div_lt_one hpy).mpr hs' |>.le⟩ hsec
    ⟨div_pos hs hpy,(div_lt_one hpy).mpr hs'⟩
  rwa [div_mul_cancel₀ _ hpy.ne'] at hm

theorem first_of_no_hit (h : Domain ∞ Ω) (hz : z ∈ sectionSpace Ω) {t : ℝ} (ht : 0 < t)
    (hmem : ray z t ∈ frontier Ω) (hn : ∀ s ∈ Ioo 0 t, ray z s ∉ frontier Ω) :
    flight Ω z = t ∧ First Ω z := by
  have he : flight Ω z = t := by
    apply IsLeast.csInf_eq
    refine ⟨⟨ht,hmem⟩,fun s hs => le_of_not_gt fun hst => hn s ⟨hs.1,hst⟩ hs.2⟩
  have hc : IsPreconnected (ray z '' Ioo 0 t) :=
    isPreconnected_Ioo.image _ (continuous_const.add (continuous_id'.smul continuous_const)).continuousOn
  have hme : (ray z '' Ioo 0 t ∩ Ω).Nonempty := by
    obtain ⟨s,hpos,hs,hin⟩ := (show ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s ∧ s < t ∧ ray z s ∈ Ω by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht),
        h.enters hz.1 hz.2.2] with s hs hs' hse
      exact ⟨hs,hs',hse⟩).exists
    exact ⟨_,⟨s,⟨hpos,hs⟩,rfl⟩,hin⟩
  have hh : closure Ω ∩ ray z '' Ioo 0 t ⊆ Ω := by
    rintro _ ⟨hy,s,hs,rfl⟩
    by_contra h'
    exact hn s hs (by rw [h.1.frontier_eq]; exact ⟨hy,h'⟩)
  refine ⟨he,?_⟩
  rw [First,he]
  exact ⟨⟨ht,hmem⟩,fun s hs => hc.subset_of_closure_inter_subset h.1 hme hh
    (mem_image_of_mem _ hs)⟩

end Ivrii
