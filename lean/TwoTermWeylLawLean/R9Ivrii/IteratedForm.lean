module
public import TwoTermWeylLawLean.R9Ivrii.Windows
public import TwoTermWeylLawLean.R9Ivrii.Permanent

/-! ## Change of coordinates for arbitrarily many regular collisions

Although the total map is defined piecewise, it agrees locally along each
of these finite itineraries with the true billiard map on the section. -/

@[expose] public section
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff ENNReal
namespace Ivrii

variable {d : ℕ} {Ω : Set (E d)} {x : E (2*d-2)} {S : Set (State d)}

theorem Window.iterate_form (A : Window Ω) (h : Domain ∞ Ω)
    (hx : x ∈ A.U) (hz : A.p x ∈ live Ω) (i : ℕ) :
    ContDiffAt ℝ ∞ ((regularMap Ω)^[i] ∘ A.p) x ∧
    sectionForm ((regularMap Ω)^[i] ∘ A.p) x = sectionForm A.p x ∧
    ∀ᶠ y in 𝓝 x, (regularMap Ω)^[i] (A.p y) ∈ sectionSpace Ω := by
  induction i with
  | zero =>
    exact ⟨A.patch.2.1.contDiffAt (A.patch.1.mem_nhds hx),rfl,
      A.section_near h hx (live_step hz).1⟩
  | succ i ih =>
    let p := (regularMap Ω)^[i] ∘ A.p
    have ht : Transverse Ω (p x) := (hz i).2
    obtain ⟨hb,_,hm⟩ := parametrized_step h ih.1 ih.2.2 ht
    have he : ((regularMap Ω)^[i+1] ∘ A.p) =ᶠ[𝓝 x] (B Ω ∘ p) := by
      filter_upwards [hm] with y hy
      simp only [Function.comp_apply,Function.iterate_succ_apply',p]
      exact regularMap_apply hy.1.1 hy.1.2
    refine ⟨hb.congr_of_eventuallyEq he,(sectionForm_congr he).trans
      ((collision_form h ih.1 ih.2.2 ht).trans ih.2.1),?_⟩
    filter_upwards [he,hm] with y hey hy
    exact (show ((regularMap Ω)^[i+1] ∘ A.p) y ∈ sectionSpace Ω by rw [hey]; exact hy.2)

def Window.source (A C : Window Ω) (i : ℕ) (S : Set (State d)) :=
  A.coords (S ∩ (regularMap Ω)^[i] ⁻¹' C.V)

def Window.transfer (A C : Window Ω) (i : ℕ) :=
  C.a ∘ (regularMap Ω)^[i] ∘ A.p

theorem Window.transfer_spec (A C : Window Ω) {i : ℕ} (hs : S ⊆ live Ω)
    (hx : x ∈ A.source C i S) : A.transfer C i x ∈ C.K ∧
      C.p (A.transfer C i x) = (regularMap Ω)^[i] (A.p x) := by
  have hz := (hs hx.2.1 i).1
  exact C.encode _ ⟨hz.1,hz.2.1⟩ hx.2.2

theorem Window.transfer_inj (A C : Window Ω) (h : Domain ∞ Ω) (i : ℕ)
    (hs : S ⊆ live Ω) : InjOn (A.transfer C i) (A.source C i S) := by
  intro x hx y hy he
  have he' := congrArg C.p he
  rw [(A.transfer_spec C hs hx).2,(A.transfer_spec C hs hy).2] at he'
  exact A.left.injOn hx.1 hy.1 (h.live_inj _ (hs hx.2.1) (hs hy.2.1) he')

theorem Window.transfer_form (A C : Window Ω) (h : Domain ∞ Ω) {i : ℕ}
    (hs : S ⊆ live Ω) (hx : x ∈ A.source C i S) :
    DifferentiableAt ℝ (A.transfer C i) x ∧ DifferentiableAt ℝ C.p (A.transfer C i x) ∧
      sectionForm A.p x = sectionForm (C.p ∘ A.transfer C i) x := by
  obtain ⟨hf,he,hf'⟩ := A.iterate_form h hx.1 (hs hx.2.1) i
  obtain ⟨hk,hk'⟩ := A.transfer_spec C hs hx
  have ha := C.smooth _ (C.sub hk)
  rw [hk'] at ha
  refine ⟨(ha.comp x hf).differentiableAt (by simp),
    (C.patch.2.1.contDiffAt (C.patch.1.mem_nhds (C.sub hk))).differentiableAt (by simp),
    he.symm.trans (sectionForm_congr ?_)⟩
  filter_upwards [hf',hf.continuousAt.eventually (C.isOpen.eventually_mem hx.2.2)] with y hy hv
  exact (C.encode _ ⟨hy.1,hy.2.1⟩ hv).2.symm

theorem Window.source_measurable (A C : Window Ω) (h : Domain ∞ Ω) (i : ℕ)
    (hs : MeasurableSet S) : MeasurableSet (A.source C i S) :=
  A.measurable_coords (hs.inter (C.isOpen.measurableSet.preimage
    (h.regularMap_measurable.iterate i)))

theorem Window.transfer_volume (A C : Window Ω) (h : Domain ∞ Ω) (i : ℕ)
    (hm : MeasurableSet S) (hs : S ⊆ live Ω) :
    MeasurableSet (A.transfer C i '' A.source C i S) ∧
      chartVolume C.p (A.transfer C i '' A.source C i S) = chartVolume A.p (A.source C i S) :=
  chartVolume_change (A.source_measurable C h i hm) (A.transfer_inj C h i hs)
    (fun _ hx => (A.transfer_form C h hs hx).1)
    (fun _ hx => (A.transfer_form C h hs hx).2.1)
    (fun _ hx => (A.transfer_form C h hs hx).2.2)

end Ivrii
