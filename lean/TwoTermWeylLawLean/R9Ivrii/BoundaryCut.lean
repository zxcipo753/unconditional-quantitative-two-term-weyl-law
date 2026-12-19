module
public import TwoTermWeylLawLean.R9Ivrii.ChartOrbit

/-! ## Hypersurface covers for regular returns and constrained impacts -/

@[expose] public section
noncomputable section
open Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace Ivrii

variable {d q : ℕ} {Ω : Set (E d)} {S : Set (State d)}

theorem section_cover_of_charts (h : Domain ∞ Ω) (hs : S ⊆ sectionSpace Ω)
    (hc : ∀ {U p}, Chart ∞ Ω U p → MapsTo p U (sectionSpace Ω) →
      Covered (2*d-2-1) (sectionSpace Ω) (p '' (U ∩ p ⁻¹' S))) :
    Covered (2*d-3) (sectionSpace Ω) S := by
  rw [show 2*d-3 = 2*d-2-1 by omega]
  apply Covered.of_local
  intro z hz
  obtain ⟨U,p,a,hp,ha,rfl⟩ := h.section_chart (hs hz)
  obtain ⟨V,ho,he⟩ := hp.2
  have hm : MapsTo p U (sectionSpace Ω) := fun x hx =>
    (show p x ∈ sectionSpace Ω ∩ V from he ▸ mem_image_of_mem p hx).1
  have hv : p a ∈ V := (show p a ∈ sectionSpace Ω ∩ V from he ▸ mem_image_of_mem p ha).2
  refine ⟨_,?_,hc hp hm⟩
  apply mem_of_superset (inter_mem_nhdsWithin _ (ho.mem_nhds hv))
  rintro y ⟨hy,hyv⟩
  have hy' : y ∈ p '' U := by rw [he]; exact ⟨hs hy,hyv⟩
  obtain ⟨b,hb,rfl⟩ := hy'
  exact ⟨b,⟨hb,hy⟩,rfl⟩

theorem detected_cover (h : Domain ∞ Ω) (hs : S ⊆ fixed Ω q)
    (hd : ∀ z ∈ S, ∃ k, Detected Ω q z k) :
    Covered (2*d-3) (sectionSpace Ω) S := by
  apply section_cover_of_charts h (fun _ hz => (hs hz).1.1)
  intro U p hp hm
  apply smooth_jet_cover (f := displacement Ω q ∘ p) hp.1 hm inter_subset_left
  · exact fun _ hx => sub_eq_zero.mpr (hs hx.2).2
  · intro x hx
    have hr := (hs hx.2).1
    filter_upwards [hp.1.1.mem_nhds hx.1,(hr.chart_smooth h le_rfl hp hx.1 rfl).1] with y hy hr'
    exact (hr'.chart_smooth h le_rfl hp hy rfl).2
  · intro x hx
    obtain ⟨k,hk⟩ := hd (p x) hx.2
    exact hk.in_chart (hp.lower (by simp)) hx.1

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A smooth zero set with at least one nonzero derivative along the boundary.
The target may have arbitrary dimension and need not have full derivative rank. -/
def CutAt (Ω : Set (E d)) (g : E d → Y) (a : E d) : Prop :=
  g a = 0 ∧ (∀ᶠ b in 𝓝 a, ContDiffAt ℝ ∞ g b) ∧
    ∃ w, ⟪normal Ω a,w⟫ = 0 ∧ fderiv ℝ g a w ≠ 0

theorem cut_cover (h : Domain ∞ Ω) (g : E d → Y) (i : ℕ) :
    Covered (2*d-3) (sectionSpace Ω)
      {z | Regular Ω i z ∧ CutAt Ω g (pos ((B Ω)^[i] z))} := by
  apply section_cover_of_charts (S := {z | Regular Ω i z ∧ CutAt Ω g (pos ((B Ω)^[i] z))}) h (fun _ hz => hz.1.1)
  intro U p hp hm
  let f := pos ∘ orbitChart Ω p i
  have hc (x) (hx : x ∈ U) (hr : Regular Ω i (p x)) : ContDiffAt ℝ ∞ f x :=
    pos_smooth.contDiffAt.comp x (orbitChart_smooth h
      (hp.1.2.1.contDiffAt (hp.1.1.mem_nhds hx)) (hp.section_near hx) hr i le_rfl).1
  apply smooth_zero_cover (f := g ∘ f) hp.1 hm inter_subset_left
  · exact fun _ hx => hx.2.2.1
  · intro x hx
    have hr : Regular Ω i (p x) := hx.2.1
    have hg : CutAt Ω g (f x) := hx.2.2
    filter_upwards [hp.1.1.mem_nhds hx.1,(hr.chart_smooth h le_rfl hp hx.1 rfl).1,
      (hc x hx.1 hr).continuousAt.eventually hg.2.1] with y hy hr' hg'
    exact hg'.comp y (hc y hy hr')
  · intro x hx he
    have hr : Regular Ω i (p x) := hx.2.1
    have hg : CutAt Ω g (f x) := hx.2.2
    obtain ⟨w,hw,hw'⟩ := hg.2.2
    obtain ⟨u,hu⟩ := hp.position_lift h hx.1 hr hw
    change fderiv ℝ f x u = w at hu
    rw [fderiv_comp x (hg.2.1.self_of_nhds.differentiableAt (by simp))
      ((hc x hx.1 hr).differentiableAt (by simp))] at he
    apply hw'
    rw [← hu,← ContinuousLinearMap.comp_apply,he]
    rfl

theorem point_cut (Ω : Set (E d)) (hd : 2 ≤ d) (a : E d) : CutAt Ω (fun y => y - a) a := by
  obtain ⟨w,hw,he⟩ := tangent_exists hd (normal Ω a)
  refine ⟨sub_self _,Eventually.of_forall (fun _ => contDiffAt_id.sub contDiffAt_const),
    w,by rwa [real_inner_comm],?_⟩
  have hd' : HasFDerivAt (fun y => y - a) (ContinuousLinearMap.id ℝ (E d)) a :=
    (hasFDerivAt_id a).sub_const a
  rw [hd'.fderiv]
  exact hw

end Ivrii
