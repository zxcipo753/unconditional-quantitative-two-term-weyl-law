module
public import TwoTermWeylLawLean.R9Ivrii.ChartDensity

/-! ## Compact coordinate windows on the full boundary unit bundle

Coordinates extend across tangent states. This supplies a finite
volume bound on each target window even for nearly grazing flights. -/

@[expose] public section
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff ENNReal RealInnerProductSpace
namespace Ivrii

variable {d : ℕ} {Ω : Set (E d)} {z : State d}

structure Window (Ω : Set (E d)) where
  U : Set (E (2*d-2))
  p : E (2*d-2) → State d
  a : State d → E (2*d-2)
  V : Set (State d)
  K : Set (E (2*d-2))
  patch : Patch ∞ U p
  into : MapsTo p U (boundaryUnit Ω)
  left : LeftInvOn a p U
  smooth : ∀ x ∈ U, ContDiffAt ℝ ∞ a (p x)
  isOpen : IsOpen V
  compact : IsCompact K
  sub : K ⊆ U
  encode : ∀ y ∈ boundaryUnit Ω, y ∈ V → a y ∈ K ∧ p (a y) = y

theorem Domain.window_at (h : Domain ∞ Ω) (hz : z ∈ boundaryUnit Ω) :
    ∃ w : Window Ω, z ∈ w.V := by
  obtain ⟨U,p,V,hp,ho,hv,he⟩ := h.boundaryUnit_chart hz
  obtain ⟨x,hx,rfl⟩ := (show z ∈ p '' U by rw [he]; exact ⟨hz,hv⟩)
  obtain ⟨a,ha,ha'⟩ := hp.2.2
  have hs : ∀ y ∈ U, ContDiffAt ℝ ∞ a (p y) := by
    intro y hy
    obtain ⟨W,hw,hc⟩ := ha' y hy
    exact hc.contDiffAt hw
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hp.1.mem_nhds hx)
  let K := Metric.closedBall x r
  have hk : K ∈ 𝓝 (a (p x)) := by rw [ha hx]; exact Metric.closedBall_mem_nhds _ hr
  have hm : MapsTo p U (boundaryUnit Ω) := by
    intro y hy
    exact (show p y ∈ boundaryUnit Ω ∩ V from he ▸ mem_image_of_mem p hy).1
  have haK : ∀ y ∈ boundaryUnit Ω, y ∈ V ∩ interior (a ⁻¹' K) → a y ∈ K ∧ p (a y) = y := by
    rintro y hy ⟨hy',hyK⟩
    refine ⟨show y ∈ a ⁻¹' K from interior_subset hyK,?_⟩
    obtain ⟨u,hu,rfl⟩ := (show y ∈ p '' U by rw [he]; exact ⟨hy,hy'⟩)
    rw [ha hu]
  exact ⟨⟨U,p,a,V ∩ interior (a ⁻¹' K),K,hp,hm,ha,hs,ho.inter isOpen_interior,
    isCompact_closedBall x r,hsub,haK⟩,hv,mem_interior_iff_mem_nhds.mpr
      ((hs x hx).continuousAt.preimage_mem_nhds hk)⟩

theorem Domain.windows (h : Domain ∞ Ω) :
    ∃ s : Finset (Window Ω), ∀ y ∈ boundaryUnit Ω, ∃ w ∈ s, y ∈ w.V := by
  have he : boundaryUnit Ω ⊆ ⋃ w : Window Ω, w.V := by
    intro y hy
    exact mem_iUnion.mpr (h.window_at hy)
  obtain ⟨s,hs⟩ := h.boundaryUnit_compact.elim_finite_subcover Window.V Window.isOpen he
  refine ⟨s,?_⟩
  intro y hy
  obtain ⟨w,hw,hv⟩ := mem_iUnion₂.mp (hs hy)
  exact ⟨w,hw,hv⟩

def Window.coords (w : Window Ω) (S : Set (State d)) := w.U ∩ w.p ⁻¹' S

theorem Window.measurable_coords (w : Window Ω) {S : Set (State d)} (hs : MeasurableSet S) :
    MeasurableSet (w.coords S) := by
  classical
  have ho := w.patch.1.measurableSet
  let f := w.U.piecewise w.p (fun _ => (0 : State d))
  have hf : Measurable f := w.patch.2.1.continuousOn.measurable_piecewise
    continuousOn_const ho
  have he : w.coords S = w.U ∩ f ⁻¹' S := by
    ext x
    by_cases hx : x ∈ w.U <;> simp [Window.coords,f,hx]
  rw [he]
  exact ho.inter (hs.preimage hf)

theorem Window.section_near (w : Window Ω) (h : Domain ∞ Ω)
    {x : E (2*d-2)} (hx : x ∈ w.U) (hz : w.p x ∈ sectionSpace Ω) :
    ∀ᶠ y in 𝓝 x, w.p y ∈ sectionSpace Ω := by
  obtain ⟨N,hN,he⟩ := h.normal_extension hz.1
  have hu := w.patch.1.mem_nhds hx
  have hp := (w.patch.2.1.contDiffAt hu).continuousAt
  have hP := pos_smooth.continuous.continuousAt.comp hp
  have hV := vel_smooth.continuous.continuousAt.comp hp
  have hn : 0 < ⟪N (pos (w.p x)),vel (w.p x)⟫ := by rw [he.self_of_nhds hz.1]; exact hz.2.2
  have hN' : ContinuousAt N ((pos ∘ w.p) x) := hN.continuousAt
  have he' := ((hN'.comp hP).inner (𝕜 := ℝ) hV).eventually (lt_mem_nhds hn)
  filter_upwards [hu,hP.eventually he,he'] with y hy heY hy'
  have hb := w.into hy
  refine ⟨hb.1,hb.2,?_⟩
  simp only [Function.comp_apply] at heY
  rw [← heY hb.1]
  exact hy'

end Ivrii
