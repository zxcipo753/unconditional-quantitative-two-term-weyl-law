module
public import TwoTermWeylLawLean.R9Ivrii.SurfaceNull

/-! ## Lifting section null sets to the interior phase space

A point arriving at a prescribed outgoing state is on the line of its
incoming direction. All real times can be included in the upper bound.
No measurability of the individual null sets is required. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace
namespace Ivrii

variable {d : ℕ} {Ω : Set (E d)} {S : Set (State d)}

theorem incoming_chart_smooth (h : Domain ∞ Ω)
    {k : ℕ} {U : Set (E k)} {p : E k → State d} (hp : Patch ∞ U p)
    (hm : MapsTo p U (sectionSpace Ω)) {x : E k} (hx : x ∈ U) :
    ContDiffAt ℝ ∞ (incoming Ω ∘ p) x := by
  have hc := hp.2.1.contDiffAt (hp.1.mem_nhds hx)
  have hp' := pos_smooth.contDiffAt.comp x hc
  have hv := vel_smooth.contDiffAt.comp x hc
  obtain ⟨N,hN,he⟩ := h.normal_extension (hm hx).1
  have hn : ContDiffAt ℝ ∞ (fun y => normal Ω (pos (p y))) x := by
    apply (hN.comp x hp').congr_of_eventuallyEq
    filter_upwards [hp'.continuousAt.eventually he,hp.1.mem_nhds hx] with y hy hy'
    exact (hy (hm hy').1).symm
  exact WithLp.contDiff_toLp.contDiffAt.comp x (hp'.prodMk (hv.sub
    ((contDiffAt_const.mul (hn.inner ℝ hv)).smul hn)))

theorem chart_sweep_null (h : Domain ∞ Ω)
    {k : ℕ} {U : Set (E k)} {p : E k → State d} (hp : Patch ∞ U p)
    (hm : MapsTo p U (sectionSpace Ω)) (hs : S ⊆ p '' U) (hn : μH[(k : ℝ)] S = 0) :
    μH[((k+1 : ℕ) : ℝ)] (through (incoming Ω '' S)) = 0 := by
  obtain ⟨a,ha,ha'⟩ := hp.2.2
  have had : ∀ y ∈ S, ContDiffAt ℝ 1 a y := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := hs hy
    obtain ⟨W,hw,hc⟩ := ha' x hx
    exact (hc.contDiffAt hw).of_le (by simp)
  have hu : MapsTo a S U := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := hs hy
    rwa [ha hx]
  have hcyl := null_cylinder (smooth_image_null (by simp) hn had)
  let F := sweep (incoming Ω ∘ p)
  have hf : ∀ w ∈ (a '' S) ×ˢ (univ : Set ℝ), ContDiffAt ℝ 1 F w := by
    rintro ⟨x,t⟩ ⟨hx,_⟩
    have hpx := incoming_chart_smooth h hp hm (hu.image_subset hx)
    exact (along_smooth.contDiffAt.comp (x,t)
      ((hpx.comp (x,t) contDiffAt_fst).prodMk contDiffAt_snd)).of_le (by simp)
  refine measure_mono_null ?_ (smooth_image_null (Nat.cast_nonneg _) hcyl hf)
  rintro _ ⟨⟨y,t⟩,⟨⟨w,hw,he⟩,_⟩,rfl⟩
  change incoming Ω w = y at he
  subst y
  obtain ⟨x,hx,rfl⟩ := hs hw
  exact ⟨(x,t),⟨⟨p x,hw,ha hx⟩,mem_univ _⟩,rfl⟩

theorem incoming_sweep_null (hd : 2 ≤ d) (h : Domain ∞ Ω) (hs : S ⊆ sectionSpace Ω)
    (hn : sectionMeasure Ω S = 0) :
    μH[((2*d-1 : ℕ) : ℝ)] (through (incoming Ω '' S)) = 0 := by
  have hsurf := h.section_surface_null hs hn
  rw [show 2*d-1 = (2*d-2)+1 by omega]
  have heq (W : Set (State d)) : through (incoming Ω '' W) =
      (fun w : State d × ℝ => along (incoming Ω w.1,w.2)) '' (W ×ˢ (univ : Set ℝ)) := by
    ext y
    constructor
    · rintro ⟨⟨b,t⟩,⟨⟨x,hx,he⟩,_⟩,rfl⟩
      change incoming Ω x = b at he
      subst b
      exact ⟨(x,t),⟨hx,mem_univ _⟩,rfl⟩
    · rintro ⟨⟨x,t⟩,⟨hx,_⟩,rfl⟩
      exact ⟨(incoming Ω x,t),⟨⟨x,hx,rfl⟩,mem_univ _⟩,rfl⟩
  rw [heq]
  apply null_image_local
  rintro ⟨x,t⟩ ⟨hx,_⟩
  change x ∈ S at hx
  obtain ⟨U,p,u,hp,hu,rfl⟩ := h.section_chart (hs hx)
  obtain ⟨V,ho,he⟩ := hp.2
  have hm : MapsTo p U (sectionSpace Ω) := fun x hx =>
    (show p x ∈ sectionSpace Ω ∩ V from he ▸ mem_image_of_mem p hx).1
  have hv : p u ∈ V := (show p u ∈ sectionSpace Ω ∩ V from he ▸ mem_image_of_mem p hu).2
  have ht : S ∩ V ⊆ p '' U := by rw [he]; exact fun _ h' => ⟨hs h'.1,h'.2⟩
  refine ⟨(S ∩ V) ×ˢ (univ : Set ℝ),?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (continuousAt_fst.preimage_mem_nhds (ho.mem_nhds hv))] with w hw hw'
    exact ⟨⟨hw.1,hw'⟩,mem_univ _⟩
  · rw [← heq]
    exact chart_sweep_null h hp.1 hm ht (measure_mono_null inter_subset_left hsurf)

end Ivrii
