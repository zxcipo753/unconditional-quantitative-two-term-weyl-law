module
public import TwoTermWeylLawLean.R9Ivrii.Tangency
import Mathlib.Tactic.Ring

/-! ## Pulling dimension bounds back through transverse flights

The incidence pair includes a signed time. Transversality is required
only at its destination. This permits the source to be a grazing state.
We do not choose a global branch of the boundary intersection. -/

@[expose] public section
noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace
namespace Ivrii

variable {d r : ℕ} {Ω : Set (E d)} {S : Set (State d)} {z : State d}

def incidencePairs (Ω : Set (E d)) (S : Set (State d)) : Set (State d × ℝ) :=
  {w | w.1 ∈ S ∧ ray w.1 w.2 ∈ frontier Ω ∧ ⟪normal Ω (ray w.1 w.2),vel w.1⟫ ≠ 0}

def transverseEnds (Ω : Set (E d)) (S : Set (State d)) : Set (State d) :=
  along '' incidencePairs Ω S

theorem DimensionBounds.pairs (hs : DimensionBounds r S) (h : Domain ∞ Ω) :
    DimensionBounds r (incidencePairs Ω S) := by
  apply DimensionBounds.of_local
  rintro ⟨y,t⟩ ⟨_,ht,hn⟩
  obtain ⟨τ,_,hc,hu⟩ := implicit_hit (z := y) (t := t) h ht hn
  have hd := (hc.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)
  obtain ⟨U,hU,hf⟩ := eventually_iff_exists_mem.mp hd
  let g := fun z => (z,τ z)
  have hg : DifferentiableOn ℝ g (S ∩ U) := differentiableOn_id.prodMk
    (fun z hz => ((hf z hz.2).differentiableAt one_ne_zero).differentiableWithinAt)
  refine ⟨g '' (S ∩ U),?_,(hs.mono inter_subset_left).image hg⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hu,
    mem_nhdsWithin_of_mem_nhds (continuousAt_fst.preimage_mem_nhds hU)] with w hw h' hw'
  exact ⟨w.1,⟨hw.1,hw'⟩,Prod.ext rfl (h'.mp hw.2.1)⟩

theorem DimensionBounds.transverseEnds (hs : DimensionBounds r S) (h : Domain ∞ Ω) :
    DimensionBounds r (transverseEnds Ω S) :=
  (hs.pairs h).image (along_smooth.differentiable (by simp)).differentiableOn

theorem back_endpoint (hz : z ∈ sectionSpace Ω) {t : ℝ} (hs : along (z,t) ∈ S) :
    z ∈ transverseEnds Ω S := by
  have he : ray (along (z,t)) (-t) = pos z := congrArg pos (along_back z t)
  exact ⟨(along (z,t),-t),⟨hs,he.symm ▸ hz.1,by
    change ⟪normal Ω (ray (along (z,t)) (-t)),vel z⟫ ≠ 0
    rw [he]; exact hz.2.2.ne'⟩,along_back z t⟩

def incoming (Ω : Set (E d)) (z : State d) :=
  state (pos z) (reflect (normal Ω (pos z)) (vel z))

theorem reflect_twice {n : E d} (hn : ‖n‖ = 1) (v : E d) :
    reflect n (reflect n v) = v := by
  unfold reflect
  rw [inner_sub_right, real_inner_smul_right,real_inner_self_eq_norm_sq,hn,
    show 2 * (⟪n,v⟫ - 2 * ⟪n,v⟫ * (1:ℝ)^2) = -(2*⟪n,v⟫) by ring,
    neg_smul, sub_neg_eq_add,sub_add_cancel]

theorem incoming_bounce (h : Domain ∞ Ω) (ht : Transverse Ω z) :
    incoming Ω (B Ω z) = along (z,flight Ω z) := by
  change state (impact Ω z) (reflect (normal Ω (impact Ω z))
    (reflect (normal Ω (impact Ω z)) (vel z))) = state (impact Ω z) (vel z)
  rw [reflect_twice (h.normal_unit (x := impact Ω z) ht.1.1.2)]

theorem incoming_smooth (h : Domain ∞ Ω) :
    DifferentiableOn ℝ (incoming Ω) (sectionSpace Ω) := by
  have hp := (pos_smooth.differentiable (by simp)).differentiableOn (s := sectionSpace Ω)
  have hv := (vel_smooth.differentiable (by simp)).differentiableOn (s := sectionSpace Ω)
  have hn := h.normal_differentiable.comp hp (fun _ hz => hz.1)
  have he : DifferentiableOn ℝ (fun z => ⟪normal Ω (pos z),vel z⟫) (sectionSpace Ω) :=
    hn.inner ℝ hv
  exact (WithLp.contDiff_toLp.differentiable (n := 1) one_ne_zero).comp_differentiableOn
    (hp.prodMk (hv.sub (((differentiableOn_const (2 : ℝ)).mul he).smul hn)))

def previous (Ω : Set (E d)) (S : Set (State d)) :=
  transverseEnds Ω (incoming Ω '' (S ∩ sectionSpace Ω))

theorem DimensionBounds.previous (hs : DimensionBounds r S) (h : Domain ∞ Ω) :
    DimensionBounds r (previous Ω S) :=
  ((hs.mono inter_subset_left).image ((incoming_smooth h).mono inter_subset_right)).transverseEnds h

theorem previous_mem (h : Domain ∞ Ω) (hz : z ∈ sectionSpace Ω) (ht : Transverse Ω z)
    (hs : B Ω z ∈ S) : z ∈ previous Ω S :=
  back_endpoint hz (t := flight Ω z)
    ⟨B Ω z,⟨hs,ht.next h hz.2.1⟩,incoming_bounce h ht⟩

end Ivrii
