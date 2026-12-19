module
public import TwoTermWeylLawLean.R9Ivrii.StrataCover

/-! ## Turning local inverses into embedded patches

Only differentiability at the center is needed of the prescribed left
inverse. Its derivative composed with the original map gives a square
system with identity derivative. The smooth inverse theorem then gives
an ambient left inverse on a neighborhood. -/

public section
noncomputable section
open Filter Set
open scoped Topology ContDiff
namespace Ivrii

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y} {g : Y → X} {x : X}

theorem smooth_retraction (hc : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    (hg : DifferentiableAt ℝ g (f x)) (he : g ∘ f =ᶠ[𝓝 x] id) :
    ∃ a : Y → X, (∀ᶠ y in 𝓝 x, a (f y) = y) ∧
      ∀ᶠ z in 𝓝 (f x), ContDiffAt ℝ ∞ a z := by
  let D := fderiv ℝ g (f x)
  let G := D ∘ f
  have hf := hc.self_of_nhds.hasStrictFDerivAt_fderiv (by simp)
  have heq : D.comp (fderiv ℝ f x) = ContinuousLinearMap.id ℝ X :=
    (hg.hasFDerivAt.comp x hf.hasFDerivAt).unique ((hasFDerivAt_id x).congr_of_eventuallyEq he)
  have hD : HasStrictFDerivAt G (ContinuousLinearEquiv.refl ℝ X : X →L[ℝ] X) x := by
    have ht := D.hasStrictFDerivAt.comp x hf
    rw [heq] at ht
    exact ht
  obtain ⟨H,hH,hH'⟩ := smooth_local_inverse hD
    (hc.mono fun y hy => D.contDiff.contDiffAt.comp y hy)
  refine ⟨H ∘ D, hH,?_⟩
  filter_upwards [(D.continuous.tendsto (f x)).eventually hH'] with z hz
  exact hz.2.comp z D.contDiff.contDiffAt

variable {d k : ℕ} {M : Set (State d)}

theorem patch_near {p : E k → State d} {a : State d → E k} {u : E k}
    (hc : ∀ᶠ v in 𝓝 u, ContDiffAt ℝ ∞ p v ∧ p v ∈ M)
    (ha : DifferentiableAt ℝ a (p u)) (he : a ∘ p =ᶠ[𝓝 u] id) :
    ∃ U ∈ 𝓝 u, Patch ∞ U p ∧ MapsTo p U M := by
  obtain ⟨b,hb,hb'⟩ := smooth_retraction (hc.mono fun _ h => h.1) ha he
  obtain ⟨V,hv,hvo,hv'⟩ := mem_nhds_iff.mp hb'
  have hvp := hc.self_of_nhds.1.continuousAt.eventually (hvo.eventually_mem hv')
  obtain ⟨U,hu,huo,hu'⟩ := mem_nhds_iff.mp (hc.and (hb.and hvp))
  exact ⟨U,huo.mem_nhds hu',⟨huo,fun _ h => (hu h).1.1.contDiffWithinAt,
    b,fun _ h => (hu h).2.1,fun _ h => ⟨V,hvo.mem_nhds (hu h).2.2,
      fun z h' => (show ContDiffAt ℝ ∞ b z from hv h').contDiffWithinAt⟩⟩,fun _ h => (hu h).1.2⟩

theorem image_cover_of_retractions {p : X → State d} {S : Set X}
    (hk : Module.finrank ℝ X = k)
    (hc : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ p y ∧ p y ∈ M)
    (ha : ∀ x ∈ S, ∃ a : State d → X, DifferentiableAt ℝ a (p x) ∧ a ∘ p =ᶠ[𝓝 x] id) :
    Covered k M (p '' S) := by
  let e : E k ≃L[ℝ] X := ContinuousLinearEquiv.ofFinrankEq
    (by rw [finrank_euclideanSpace_fin,hk])
  apply covered_image_local
  intro x hx
  obtain ⟨a,hd,he⟩ := ha x hx
  have ht : Tendsto e (𝓝 (e.symm x)) (𝓝 x) := by
    simpa only [e.apply_symm_apply] using e.continuous.tendsto (e.symm x)
  have hh : ∀ᶠ v in 𝓝 (e.symm x), ContDiffAt ℝ ∞ (p ∘ e) v ∧ p (e v) ∈ M :=
    (ht.eventually (hc x hx)).mono fun _ h => ⟨h.1.comp _ e.contDiff.contDiffAt,h.2⟩
  have hb : DifferentiableAt ℝ (e.symm ∘ a) ((p ∘ e) (e.symm x)) := by
    rw [Function.comp_apply,e.apply_symm_apply]
    exact e.symm.differentiableAt.comp _ hd
  have hl : (e.symm ∘ a) ∘ (p ∘ e) =ᶠ[𝓝 (e.symm x)] id := by
    filter_upwards [ht.eventually he] with u hu
    change a (p (e u)) = e u at hu
    exact (congrArg e.symm hu).trans (e.symm_apply_apply _)
  obtain ⟨U,hu,hp,hm⟩ := patch_near hh hb hl
  refine ⟨e.symm ⁻¹' U,mem_nhdsWithin_of_mem_nhds (e.symm.continuous.tendsto x hu),
    (covered_patch hp hm).mono ?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact ⟨e.symm y,hy,congrArg p (e.apply_symm_apply _)⟩

end Ivrii
