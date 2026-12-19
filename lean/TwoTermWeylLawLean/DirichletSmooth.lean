module

public import TwoTermWeylLawLean.DirichletDecay

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric FourierTransform
open scoped ContDiff Topology ENNReal ComplexConjugate

namespace Weyl.Dirichlet

variable {d : ℕ} {Ω : Set (V d)}

theorem inv_swap {f g : Func d} (hf : Integrable f) (hg : Integrable g) :
    (∫ x, 𝓕⁻ f x • g x) = ∫ x, f x • 𝓕⁻ g x := by
  have hc : Continuous fun p : V d × V d => (-innerₗ (V d)) p.1 p.2 :=
    continuous_inner.neg
  have he : (-innerₗ (V d)).flip = -innerₗ (V d) := by
    ext x y
    exact congrArg Neg.neg (real_inner_comm x y)
  simpa [FourierTransformInv.fourierInv,he] using!
    VectorFourier.integral_fourierIntegral_smul_eq_flip (L := -innerₗ (V d))
      Real.continuous_fourierChar hc hf hg

theorem inv_ae {f : Func d} (hf : Integrable f) (hi : Integrable (𝓕 f))
    (hc : Continuous (𝓕⁻ (𝓕 f))) : 𝓕⁻ (𝓕 f) =ᵐ[volume] f := by
  apply ae_eq_of_integral_contDiff_smul_eq hc.locallyIntegrable hf.locallyIntegrable
  intro g hg hgc
  let a : Func d := fun x => g x
  have ha : ContDiff ℝ ∞ a := Complex.ofRealCLM.contDiff.comp hg
  have hca : HasCompactSupport a := hgc.comp_left (show Complex.ofReal 0 = 0 from rfl)
  let ψ := hca.toSchwartzMap ha
  have hψ : Integrable (𝓕⁻ (ψ : Func d)) := by
    rw [← SchwartzMap.fourierInv_coe]
    exact (𝓕⁻ ψ).integrable
  simp only [← Complex.coe_smul]
  change (∫ x, ψ x • 𝓕⁻ (𝓕 f) x) = ∫ x, ψ x • f x
  rw [← inv_swap ψ.integrable hi, ← F_swap hψ hf,
    ψ.continuous.fourier_fourierInv_eq ψ.integrable (𝓕 ψ).integrable]

theorem local_rep (hΩ : Domain Ω) {μ : ℝ} {u : Space Ω} (hu : InteriorEquation Ω μ u)
    {x : V d} (hx : x ∈ Ω) :
    ∃ U : Set (V d), x ∈ U ∧ IsOpen U ∧ ∃ g : Func d, ContDiff ℝ ∞ g ∧
      g =ᵐ[volume.restrict U] u := by
  have ho := hΩ.2.2.1
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  let b : ContDiffBump x := ⟨r/2,r,by positivity,by linarith⟩
  let φ : Func d := fun y => b y
  have hs : tsupport φ ⊆ Ω :=
    (tsupport_comp_subset (g := Complex.ofReal) rfl (⇑b)).trans (by
      rw [b.tsupport_eq]; exact hsub)
  have hφ : ContDiff ℝ ∞ φ := Complex.ofRealCLM.contDiff.comp b.contDiff
  let f := Ω.indicator (fun y => u y * φ y)
  have hf : Integrable f := loc_integrable ho hΩ.2.2.2.1 _ hφ
  have hm (n : ℕ) : Integrable (fun ξ => ‖ξ‖ ^ n * ‖𝓕 f ξ‖) := by
    simpa only [locF_eq ho] using all_moments hΩ hu hφ hs n
  have hi : Integrable (𝓕 f) := by
    apply (integrable_norm_iff (continuous_F hf).aestronglyMeasurable).mp
    simpa using hm 0
  have hF : ContDiff ℝ ∞ (𝓕⁻ (𝓕 f)) := by
    have h : ContDiff ℝ ∞ (𝓕 (𝓕 f)) :=
      Real.contDiff_fourier (N := ⊤) fun n _ => hm n
    exact (show 𝓕⁻ (𝓕 f) = (𝓕 (𝓕 f)) ∘ Neg.neg from
      funext (Real.fourierInv_eq_fourier_neg _)) ▸ h.comp contDiff_neg
  refine ⟨ball x b.rIn,mem_ball_self b.rIn_pos,isOpen_ball,_,hF,?_⟩
  refine EventuallyEq.trans (ae_restrict_of_ae (inv_ae hf hi hF.continuous)) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
  have hy' := ball_subset_closedBall hy
  have hyΩ : y ∈ Ω := hsub (closedBall_subset_closedBall b.rIn_lt_rOut.le hy')
  simp [f,φ,hyΩ,b.one_of_mem_closedBall hy']

/-- Local continuous representatives coincide pointwise on overlaps. Only a
countable subcover is used to transfer equality almost everywhere. -/
theorem glue (ho : IsOpen Ω) (f : Func d)
    (h : ∀ x ∈ Ω, ∃ U : Set (V d), x ∈ U ∧ IsOpen U ∧ ∃ g : Func d,
      ContDiff ℝ ∞ g ∧ g =ᵐ[volume.restrict U] f) :
    ∃ g : Func d, g =ᵐ[dx Ω] f ∧ ContDiffOn ℝ ∞ g Ω := by
  choose! U hx hu g hg he using h
  let F := fun y => g y y
  have hl (x : V d) (a : x ∈ Ω) : EqOn F (g x) (U x ∩ Ω) := by
    intro y hy
    have hae : g y =ᵐ[volume.restrict (U y ∩ U x)] g x :=
      EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset inter_subset_left (he y hy.2))
        (ae_restrict_of_ae_restrict_of_subset inter_subset_right (he x a).symm)
    exact Measure.eqOn_open_of_ae_eq hae ((hu y hy.2).inter (hu x a))
      (hg y hy.2).continuous.continuousOn (hg x a).continuous.continuousOn ⟨hx y hy.2,hy.1⟩
  refine ⟨F,?_,fun x a => ContDiffAt.contDiffWithinAt ?_⟩
  · obtain ⟨T,ht,hc,hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
      (s := Ω) (f := U) (fun x a => mem_nhdsWithin_of_mem_nhds ((hu x a).mem_nhds (hx x a)))
    have : Countable T := hc.to_subtype
    have he' : ∀ᵐ y ∂volume, ∀ x : T, y ∈ U x → g x y = f y :=
      ae_all_iff.mpr fun x => (ae_restrict_iff' (hu x (ht x.property)).measurableSet).mp
        (he x (ht x.property))
    apply (ae_restrict_iff' ho.measurableSet).mpr
    filter_upwards [he'] with y hy a
    obtain ⟨x,hx',hy'⟩ := mem_iUnion₂.mp (hcov a)
    exact (hl x (ht hx') ⟨hy',a⟩).trans (hy ⟨x,hx'⟩ hy')
  · exact (hg x a).contDiffAt.congr_of_eventuallyEq
      (((hu x a).inter ho).eventually_mem ⟨hx x a,a⟩ |>.mono fun _ hy => hl x a hy)

theorem smooth_mode (hΩ : Domain Ω) {μ : ℝ} {u : graph Ω} (hu : WeakMode Ω μ u) :
    ∃ v, ScalarMode Ω (frontier Ω) 0 μ v ∧ v.f =ᵐ[dx Ω] incl Ω u := by
  obtain ⟨f,hf,h⟩ := glue hΩ.2.2.1 _ fun _ hx => local_rep hΩ (u := incl Ω u) (μ := μ) (fun h hs => helmholtz hΩ hu h hs) hx
  exact ⟨_,as_mode hΩ.2.2.1 hΩ.2.2.2.1 hu hf h,hf⟩

end Weyl.Dirichlet
