module

public import TwoTermWeylLawLean.Eikonal

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl

variable {d : ℕ} {Ω : Set (V d)} {v : V d}

theorem null_image_of_local {X Y : Type} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace Y] (μ : Measure Y) {S : Set X} {f : X → Y}
    (h : ∀ x ∈ S, ∃ N : Set Y, μ N = 0 ∧ ∀ᶠ y in 𝓝[S] x, f y ∈ N) :
    μ (f '' S) = 0 := by
  let B := {U : countableBasis X | μ (f '' (U.val ∩ S)) = 0}
  refine measure_mono_null (t := ⋃ u : B, f '' (u.val.val ∩ S)) ?_
    (measure_iUnion_null fun u => u.property)
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨N,hN,he⟩ := h x hx
  obtain ⟨U,hU,hs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp he
  obtain ⟨W,hW,hxW,hw⟩ := (isBasis_countableBasis X).mem_nhds_iff.mp hU
  have hn : μ (f '' (W ∩ S)) = 0 := by
    apply measure_mono_null _ hN
    rintro _ ⟨y,⟨hy,hys⟩,rfl⟩
    exact hs ⟨hw hy,hys⟩
  exact mem_iUnion.mpr ⟨⟨⟨W,hW⟩,hn⟩,x,⟨hxW,hx⟩,rfl⟩

namespace Variation

/-- A chart encodes (boundary point, time) by translating the point
along a transverse vector. The original point and time are recovered
by a single implicit equation. -/
theorem wall_chart (hΩ : Domain Ω) {y : V d} (hy : y ∈ frontier Ω) (s : ℝ) :
    ∃ (e : V d) (l : V d → ℝ),
      (∀ᶠ z : V d × ℝ in 𝓝 (y,s), z.1 ∈ frontier Ω → l (z.1 - z.2 • e) = z.2) ∧
      ∀ᶠ p in 𝓝 (y - s • e), ContDiffAt ℝ 1 l p ∧
        ∀ᶠ q in 𝓝 p, sd Ω (q + l q • e) = 0 := by
  let e := normal Ω y
  let p := y - s • e
  have he : p + s • e = y := sub_add_cancel _ _
  obtain ⟨l,hl,h₀,hi⟩ := implicit_hit (P := id) (U := fun _ => e) (p := p) (s := s)
    hΩ contDiffAt_id contDiffAt_const (by rw [id,he]; exact hy)
    (by rw [id,he,normal_self hΩ hy]; exact one_ne_zero)
  have hroot : ∀ᶠ q in 𝓝 p, sd Ω (q + l q • e) = 0 := by
    have ht : Tendsto (fun q => (q,l q)) (𝓝 p) (𝓝 (p,s)) :=
      h₀ ▸ (continuousAt_id.prodMk_nhds hl.continuousAt)
    filter_upwards [ht.eventually hi] with q hq
    exact hq.mpr rfl
  refine ⟨e,l,?_,(hl.eventually (by simp)).and hroot.eventually_nhds⟩
  have hc : Continuous (fun z : V d × ℝ => (z.1 - z.2 • e,z.2)) := by fun_prop
  filter_upwards [hc.continuousAt.eventually hi] with z hz
  intro hb
  apply hz.mp
  simpa only [id,sub_add_cancel] using sd_boundary hb

theorem tangent_critical (hΩ : Domain Ω) {p e : V d} {l : V d → ℝ}
    (hl : ContDiffAt ℝ 1 l p) (he : ∀ᶠ q in 𝓝 p, sd Ω (q + l q • e) = 0)
    (hy : p + l p • e ∈ frontier Ω)
    (ht : ⟪v,normal Ω (p + l p • e)⟫ = 0) :
    (fderiv ℝ (fun q => q + l q • e - l q • v) p).det = 0 := by
  have dl := (hl.differentiableAt one_ne_zero).hasFDerivAt
  have dY := (hasFDerivAt_id (𝕜 := ℝ) p).add (dl.smul_const e)
  have dF := dY.sub (dl.smul_const v)
  have hd := ((hΩ.2.2.2.2 _ hy).differentiableAt (by simp)).hasFDerivAt.comp p dY
  have hz := hd.unique ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) p).congr_of_eventuallyEq he)
  apply LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
  rw [Ne,LinearMap.ker_eq_bot,LinearMap.injective_iff_surjective]
  intro h
  obtain ⟨w,hw⟩ := h (normal Ω (p + l p • e))
  change fderiv ℝ (fun q => q + l q • e - l q • v) p w = _ at hw
  change fderiv ℝ ((id + fun q => l q • e) - fun q => l q • v) p w = _ at hw
  rw [dF.fderiv] at hw
  change w + fderiv ℝ l p w • e - fderiv ℝ l p w • v = _ at hw
  have hn := normal_self hΩ hy
  have hz' : fderiv ℝ (sd Ω) (p + l p • e) (w + fderiv ℝ l p w • e) = 0 :=
    DFunLike.congr_fun hz w
  nth_rw 2 [← hw] at hn
  rw [inner_sub_right,real_inner_smul_right,real_inner_comm v,ht,
    normal_eval,hz'] at hn
  simp at hn

end Variation

/-- Nullity for every fixed direction, including infinite-order contact. -/
theorem tangent_lines_null (hΩ : Domain Ω) (v : V d) :
    volume ((fun z : V d × ℝ => z.1 - z.2 • v) ''
      {z | z.1 ∈ frontier Ω ∧ ⟪v,normal Ω z.1⟫ = 0}) = 0 := by
  apply null_image_of_local
  rintro ⟨y,s⟩ ⟨hy,_⟩
  obtain ⟨e,l,hl,he⟩ := Variation.wall_chart hΩ hy s
  let F := fun p : V d => p + l p • e - l p • v
  let C := {p | DifferentiableAt ℝ F p ∧ (fderiv ℝ F p).det = 0}
  refine ⟨F '' C,addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (fun _ h => h.1.hasFDerivAt.hasFDerivWithinAt) (fun _ h => h.2),?_⟩
  have hc : Continuous (fun z : V d × ℝ => z.1 - z.2 • e) := by fun_prop
  filter_upwards [hl.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin,
    hc.continuousWithinAt.eventually he] with z hz hS hd
  have hr := hz hS.1
  have hY : z.1 - z.2 • e + l (z.1 - z.2 • e) • e = z.1 := by rw [hr,sub_add_cancel]
  refine ⟨z.1 - z.2 • e,⟨?_,Variation.tangent_critical hΩ hd.1 hd.2
    (by rw [hY]; exact hS.1) (by rw [hY]; exact hS.2)⟩,?_⟩
  · have dl := hd.1.differentiableAt one_ne_zero
    exact (differentiableAt_id.add (dl.smul_const e)).sub (dl.smul_const v)
  · simp only [F,hr,sub_add_cancel]

end Weyl
