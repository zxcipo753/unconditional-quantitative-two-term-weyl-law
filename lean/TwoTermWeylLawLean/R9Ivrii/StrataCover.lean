module
public import TwoTermWeylLawLean.R9Ivrii.Cover

/-! ## Smooth covers of stratified zero sets, §18.4

At a point of a stratum only one scalar component of the last
vanishing derivative is used. Its choice is local. -/

public section
noncomputable section
open Filter Set
open scoped Topology ContDiff
namespace Ivrii

variable {d m : ℕ} {U S : Set (E m)} {p : E m → State d} {M : Set (State d)}
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : E m → Y}

theorem smooth_zero_cover (hp : Patch ∞ U p) (hm : MapsTo p U M) (hs : S ⊆ U)
    (hz : ∀ x ∈ S, f x = 0)
    (hc : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    (hn : ∀ x ∈ S, fderiv ℝ f x ≠ 0) :
    Covered (m-1) M (p '' S) := by
  apply covered_image_local
  intro x hx
  let D := fderiv ℝ f x
  obtain ⟨v,hv⟩ : ∃ v, D v ≠ 0 := by
    by_contra! h
    exact hn x hx (ContinuousLinearMap.ext h)
  obtain ⟨l,_,hl⟩ := exists_dual_vector ℝ (D v) (norm_ne_zero_iff.mpr hv)
  have hd : HasStrictFDerivAt (l ∘ f) (l.comp D) x :=
    l.hasStrictFDerivAt.comp x ((hc x hx).self_of_nhds.hasStrictFDerivAt_fderiv (by simp))
  have hsur : Function.Surjective (l.comp D) := by
    apply surjective_of_ne_zero_of_finrank_eq_one (Module.finrank_self ℝ) (f := (l.comp D).toLinearMap)
    intro he
    have he' : l (D v) = 0 := DFunLike.congr_fun he v
    exact norm_ne_zero_iff.mpr hv (hl.symm.trans he')
  have he : ∀ᶠ y in 𝓝 x, y ∈ {y | y ∈ U ∧ l (f y) = 0} ↔ (l ∘ f) y = (l ∘ f) x := by
    filter_upwards [hp.1.mem_nhds (hs hx)] with y hy
    simp only [hy, true_and, Function.comp_apply, hz x hx, map_zero]
  obtain ⟨W,a,V,ha,ho,hxv,heq⟩ := level_chart (k := m-1) hd hsur
    ((hc x hx).mono fun y hy => l.contDiff.contDiffAt.comp y hy) he
    (by rw [finrank_euclideanSpace_fin,Module.finrank_self])
  have haw : MapsTo a W U := by
    intro u hu
    have h' : a u ∈ {y | y ∈ U ∧ l (f y) = 0} ∩ V := heq ▸ mem_image_of_mem a hu
    exact h'.1.1
  refine ⟨S ∩ V,inter_mem_nhdsWithin S (ho.mem_nhds hxv),?_⟩
  apply (covered_patch (hp.comp_smooth ha haw) (hm.comp haw)).mono
  rw [image_comp, heq]
  apply image_mono
  exact fun y hy => ⟨⟨hs hy.1,by rw [hz y hy.1,map_zero]⟩,hy.2⟩

theorem smooth_stratum_cover (hp : Patch ∞ U p) (hm : MapsTo p U M)
    (hs : S ⊆ U) (hc : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) (i : ℕ) :
    Covered (m-1) M (p '' (S ∩ derivativeStratum f i)) := by
  apply smooth_zero_cover (S := S ∩ derivativeStratum f i) (f := iteratedFDeriv ℝ i f) hp hm (inter_subset_left.trans hs)
    (fun _ hx => hx.2.1)
  · exact fun x hx => (hc x hx.1).mono fun _ hy => hy.iteratedFDeriv_right (by simp)
  · intro x hx hz
    apply hx.2.2.2
    ext v
    rw [iteratedFDeriv_succ_apply_left,hz]
    rfl

theorem smooth_jet_cover (hp : Patch ∞ U p) (hm : MapsTo p U M) (hs : S ⊆ U)
    (hz : ∀ x ∈ S, f x = 0)
    (hc : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    (hn : ∀ x ∈ S, ∃ i : ℕ, ContDiffAt ℝ i f x ∧ iteratedFDeriv ℝ i f x ≠ 0) :
    Covered (m-1) M (p '' S) := by
  apply (Covered.iUnion (smooth_stratum_cover hp hm hs hc)).mono
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨i,hc',hne⟩ := hn x hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp (mem_strata (hz x hx) hc' hne)
  exact mem_iUnion.mpr ⟨j,x,⟨hx,hj⟩,rfl⟩

variable {Ω : Set (E d)} {q : ℕ}

theorem fixed_cover (h : Domain ∞ Ω) (hd : ∀ z ∈ fixed Ω q, ∃ k, Detected Ω q z k) :
    Covered (2*d-3) (sectionSpace Ω) (fixed Ω q) := by
  apply Covered.of_local
  intro z hz
  obtain ⟨U,p,a,hp,ha,rfl⟩ := h.section_chart hz.1.1
  obtain ⟨V,ho,he⟩ := hp.2
  have hm : MapsTo p U (sectionSpace Ω) := fun x hx =>
    (show p x ∈ sectionSpace Ω ∩ V from he ▸ mem_image_of_mem p hx).1
  have hv : p a ∈ V := (show p a ∈ sectionSpace Ω ∩ V from he ▸ mem_image_of_mem p ha).2
  let S := U ∩ p ⁻¹' fixed Ω q
  refine ⟨p '' S,?_,?_⟩
  · apply mem_of_superset (inter_mem_nhdsWithin _ (ho.mem_nhds hv))
    rintro y ⟨hy,hyv⟩
    have hy' : y ∈ p '' U := by rw [he]; exact ⟨hy.1.1,hyv⟩
    obtain ⟨b,hb,rfl⟩ := hy'
    exact ⟨b,⟨hb,hy⟩,rfl⟩
  · rw [show 2*d-3 = 2*d-2-1 by omega]
    apply smooth_jet_cover (f := displacement Ω q ∘ p) hp.1 hm inter_subset_left
    · intro x hx
      exact sub_eq_zero.mpr (show p x ∈ fixed Ω q from hx.2).2
    · intro x hx
      have hr := (show p x ∈ fixed Ω q from hx.2).1
      filter_upwards [hp.1.1.mem_nhds hx.1,(hr.chart_smooth h le_rfl hp hx.1 rfl).1] with y hy hr'
      exact (hr'.chart_smooth h le_rfl hp hy rfl).2
    · intro x hx
      obtain ⟨k,hk⟩ := hd (p x) hx.2
      exact hk.in_chart (hp.lower (by simp)) hx.1

theorem FiniteOrder.section_cover (h : Domain ∞ Ω) (hd : FiniteOrder Ω) :
    Covered (2*d-3) (sectionSpace Ω) (periodic Ω) :=
  Covered.iUnion fun i => fixed_cover h (hd _ (Nat.succ_pos i))

end Ivrii
