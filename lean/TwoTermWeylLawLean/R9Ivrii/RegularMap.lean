module
public import TwoTermWeylLawLean.R9Ivrii.NoEarlier

/-! ## Smooth germs of all regular collision iterates (§1.1)

Ambient extensions are local. Assertions identifying them with a
billiard map are only made on the genuine outgoing section.
-/

public section
noncomputable section
open Filter Set
open scoped ContDiff Topology RealInnerProductSpace
namespace Ivrii

variable {d q : ℕ} {Ω : Set (E d)} {x : E d} {z : State d}

theorem Domain.normal_extension (h : Domain ∞ Ω) (hx : x ∈ frontier Ω) :
    ∃ N : E d → E d, ContDiffAt ℝ ∞ N x ∧
      ∀ᶠ y in 𝓝 x, y ∈ frontier Ω → N y = normal Ω y := by
  obtain ⟨f,_,_,hf⟩ := h.local_frontier hx
  have hg := gradient_smooth hf.self_of_nhds.1
  have hn := hf.self_of_nhds.2.1
  refine ⟨fun y => ‖gradient f y‖⁻¹ • gradient f y,
    ((hg.norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)).smul hg,?_⟩
  filter_upwards [hf] with y hy
  exact fun h' => (hy.2.2.2 h').symm

theorem Transverse.roof (ht : Transverse Ω z) (h : Domain ∞ Ω) (hz : z ∈ sectionSpace Ω) :
    ∃ τ : State d → ℝ, ContDiffAt ℝ ∞ τ z ∧ τ z = flight Ω z ∧
      ∀ᶠ w in 𝓝 z, w ∈ sectionSpace Ω → τ w = flight Ω w ∧ First Ω w := by
  obtain ⟨τ,he,hc,hu⟩ := implicit_hit (z := z) (t := flight Ω z) h ht.1.1.2 ht.2.ne
  refine ⟨τ,hc,he,?_⟩
  have hh : Tendsto (fun w => (w,τ w)) (𝓝 z) (𝓝 (z,flight Ω z)) := by
    rw [← he]
    exact continuousAt_id.prodMk hc.continuousAt
  have hp : 0 < τ z := he.symm ▸ ht.1.positive
  filter_upwards [no_hit_interval h hz ht.1 he hc.continuousAt hu,
    hh.eventually hu,hc.continuousAt.eventually (lt_mem_nhds hp)] with w hw hw' hp'
  intro hs
  have hf := first_of_no_hit h hs hp' (hw'.mpr rfl) (hw hs)
  exact ⟨hf.1.symm,hf.2⟩

theorem Transverse.extension (ht : Transverse Ω z) (h : Domain ∞ Ω) (hz : z ∈ sectionSpace Ω) :
    ∃ b : State d → State d, ContDiffAt ℝ ∞ b z ∧
      ∀ᶠ w in 𝓝 z, w ∈ sectionSpace Ω → Transverse Ω w ∧ b w = B Ω w := by
  obtain ⟨τ,hτ,he,hu⟩ := ht.roof h hz
  let p := fun w => ray w (τ w)
  have hp : ContDiffAt ℝ ∞ p z := pos_smooth.contDiffAt.add (hτ.smul vel_smooth.contDiffAt)
  have hpe : p z = impact Ω z := by rw [show p z = ray z (τ z) from rfl, he]; rfl
  obtain ⟨N,hN,ha⟩ := h.normal_extension (show p z ∈ frontier Ω from hpe.symm ▸ ht.1.1.2)
  let n := N ∘ p
  have hn := hN.comp z hp
  have hne : n z = normal Ω (impact Ω z) := by
    rw [show n z = N (p z) from rfl, ha.self_of_nhds (hpe.symm ▸ ht.1.1.2), hpe]
  have hv : ContDiffAt ℝ ∞ (fun w => ⟪n w, vel w⟫) z := hn.inner ℝ vel_smooth.contDiffAt
  have hlt : ⟪n z,vel z⟫ < 0 := by rw [hne]; exact ht.2
  let b := fun w => state (p w) (reflect (n w) (vel w))
  refine ⟨b,WithLp.contDiff_toLp.contDiffAt.comp z (hp.prodMk
    (vel_smooth.contDiffAt.sub ((contDiffAt_const.mul hv).smul hn))),?_⟩
  filter_upwards [hu, hp.continuousAt.eventually ha, hv.continuousAt.eventually (gt_mem_nhds hlt)]
    with w hw hm hl
  intro hs
  obtain ⟨hwτ,hwF⟩ := hw hs
  have hwp : p w = impact Ω w := by unfold p impact; rw [hwτ]
  have hwn : n w = normal Ω (impact Ω w) := by
    rw [show n w = N (p w) from rfl,hm (hwp.symm ▸ hwF.1.2),hwp]
  refine ⟨⟨hwF,?_⟩,?_⟩
  · rw [← hwn]; exact hl
  · unfold b B
    rw [hwp,hwn]

theorem Regular.section (h : Domain ∞ Ω) (hr : Regular Ω q z) :
    (B Ω)^[q] z ∈ sectionSpace Ω := by
  induction q with
  | zero => exact hr.1
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have hprev := ih ⟨hr.1,fun j hj => hr.2 j (by omega)⟩
    exact (hr.2 i (Nat.lt_succ_self _)).next h hprev.2.1

theorem Regular.extension (h : Domain ∞ Ω) (hr : Regular Ω q z) :
    ∃ b : State d → State d, ContDiffAt ℝ ∞ b z ∧
      ∀ᶠ w in 𝓝 z, w ∈ sectionSpace Ω → Regular Ω q w ∧ b w = (B Ω)^[q] w := by
  induction q with
  | zero =>
    exact ⟨id,contDiffAt_id,Eventually.of_forall fun _ hw =>
      ⟨⟨hw,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩,rfl⟩⟩
  | succ i ih =>
    have hprev : Regular Ω i z := ⟨hr.1,fun j hj => hr.2 j (by omega)⟩
    obtain ⟨b,hb,he⟩ := ih hprev
    have hez := (he.self_of_nhds hr.1).2
    have hsec : b z ∈ sectionSpace Ω := hez.symm ▸ hprev.section h
    have ht : Transverse Ω (b z) := hez.symm ▸ hr.2 i (Nat.lt_succ_self _)
    obtain ⟨a,ha,hf⟩ := ht.extension h hsec
    refine ⟨a ∘ b,ha.comp z hb,?_⟩
    filter_upwards [he, hb.continuousAt.eventually hf] with w hw hw'
    intro hs
    obtain ⟨hrw,hew⟩ := hw hs
    obtain ⟨htw,hab⟩ := hw' (hew.symm ▸ hrw.section h)
    refine ⟨⟨hs,?_⟩,?_⟩
    · intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hji | rfl
      · exact hrw.2 j hji
      · rwa [← hew]
    · rw [Function.comp_apply,hab,hew,Function.iterate_succ_apply']

theorem Regular.chart_smooth (h : Domain ∞ Ω) (hr : Regular Ω q z)
    {r : ℕ∞ω} (hle : r ≤ ∞) {U : Set (E (2*d-2))} {p : E (2*d-2) → State d}
    (hp : Chart r Ω U p) {a : E (2*d-2)} (ha : a ∈ U) (he : p a = z) :
    (∀ᶠ y in 𝓝 a, Regular Ω q (p y)) ∧ ContDiffAt ℝ r (displacement Ω q ∘ p) a := by
  subst z
  obtain ⟨b,hb,hh⟩ := hr.extension h
  obtain ⟨V,_,hV⟩ := hp.2
  have hc := hp.1.2.1.contDiffAt (hp.1.1.mem_nhds ha)
  have he : ∀ᶠ y in 𝓝 a, Regular Ω q (p y) ∧ b (p y) = (B Ω)^[q] (p y) := by
    filter_upwards [hc.continuousAt.eventually hh,hp.1.1.mem_nhds ha] with y hy hy'
    exact hy (show p y ∈ sectionSpace Ω ∩ V from hV ▸ mem_image_of_mem p hy').1
  refine ⟨he.mono fun _ hy => hy.1,(((hb.of_le hle).comp a hc).sub hc).congr_of_eventuallyEq ?_⟩
  filter_upwards [he] with y hy
  simp only [Function.comp_apply, displacement, hy.2]

end Ivrii
