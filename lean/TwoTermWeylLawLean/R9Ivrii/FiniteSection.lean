module
public import TwoTermWeylLawLean.R9Ivrii.NullSweep
import Mathlib.Tactic.Ring

/-! ## Finiteness of the collision measure, §18.3

For compactness we include all unit vectors based at the boundary.
The open outgoing section is contained in this compact regular level,
and its flux density is bounded above by one. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff Topology ENNReal RealInnerProductSpace
namespace Ivrii

variable {d k : ℕ} {Ω : Set (E d)} {z : State d}

def boundaryUnit (Ω : Set (E d)) := {z | pos z ∈ frontier Ω ∧ ‖vel z‖ = 1}

theorem Domain.boundaryUnit_compact (h : Domain ∞ Ω) : IsCompact (boundaryUnit Ω) := by
  have hb : IsCompact (frontier Ω) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_frontier,
      h.2.1.closure.subset frontier_subset_closure⟩
  let s := frontier Ω ×ˢ Metric.sphere (0 : E d) 1
  have hs : IsCompact s := hb.prod (isCompact_sphere _ _)
  let p := fun w : E d × E d => state w.1 w.2
  have he : boundaryUnit Ω = p '' s := by
    ext y
    constructor
    · rintro ⟨hy,hv⟩
      exact ⟨(pos y,vel y),⟨hy,by simpa [Metric.mem_sphere] using hv⟩,rfl⟩
    · rintro ⟨⟨x,v⟩,⟨hx,hv⟩,rfl⟩
      exact ⟨hx,by simpa [p,Metric.mem_sphere] using hv⟩
  rw [he]
  exact hs.image (WithLp.contDiff_toLp (𝕜 := ℝ) (n := 1)).continuous

theorem Domain.boundaryUnit_chart (h : Domain ∞ Ω) (hz : z ∈ boundaryUnit Ω) :
    ∃ U : Set (E (2*d-2)), ∃ p : E (2*d-2) → State d, ∃ V : Set (State d),
      Patch ∞ U p ∧ IsOpen V ∧ z ∈ V ∧ p '' U = boundaryUnit Ω ∩ V := by
  obtain ⟨f,hf,he,hf'⟩ := h.local_frontier hz.1
  let g := fun y : State d => (f (pos y), ‖vel y‖ ^ 2)
  have hp := (Ball.location d).hasStrictFDerivAt (x := z)
  have hv := (Ball.direction d).hasStrictFDerivAt (x := z)
  have hd := hf'.self_of_nhds.1.hasStrictFDerivAt_fderiv (by simp)
  have hg := (hd.comp z hp).prodMk ((hasStrictFDerivAt_norm_sq (vel z)).comp z hv)
  apply level_chart (f := g) hg
  · rintro ⟨r,s⟩
    refine ⟨state (r • normal Ω (pos z)) ((s / 2) • vel z),?_⟩
    have ht := (hf'.self_of_nhds.1.differentiableAt (by simp)).hasGradientAt.hasFDerivAt.fderiv
    change (fderiv ℝ f (pos z) (r • normal Ω (pos z)), 2 • ⟪vel z, (s / 2) • vel z⟫) = (r,s)
    rw [ht,toDual_apply_apply,← he,real_inner_smul_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,h.normal_unit hz.1,hz.2,two_smul]
    congr 1 <;> ring
  · filter_upwards [pos_smooth.continuous.continuousAt.eventually hf'] with y hy
    exact (hy.1.comp _ pos_smooth.contDiffAt).prodMk (vel_smooth.contDiffAt.norm_sq (𝕜 := ℝ))
  · filter_upwards [pos_smooth.continuous.continuousAt.eventually hf'] with y hy
    change (pos y ∈ frontier Ω ∧ ‖vel y‖ = 1) ↔ (f (pos y),‖vel y‖^2) = (f (pos z),‖vel z‖^2)
    rw [Prod.mk.injEq,hf,hz.2,← hy.2.2.1,sq_eq_sq₀ (norm_nonneg _) zero_le_one]
  · rw [Ball.state_rank,Module.finrank_prod,Module.finrank_self]

theorem patch_finite_near {S V : Set (State d)} {U : Set (E k)} {p : E k → State d}
    (hp : Patch ∞ U p) (ho : IsOpen V) (he : p '' U = S ∩ V) (hs : z ∈ S) (hz : z ∈ V) :
    ∃ T ∈ 𝓝[S] z, μH[(k : ℝ)] T < ⊤ := by
  obtain ⟨x,hx,rfl⟩ := (show z ∈ p '' U by rw [he]; exact ⟨hs,hz⟩)
  obtain ⟨a,ha,ha'⟩ := hp.2.2
  obtain ⟨W,hw,hwa⟩ := ha' x hx
  obtain ⟨K,D,hd,hl⟩ := (hp.2.1.contDiffAt (hp.1.mem_nhds hx)).hasStrictFDerivAt_fderiv
    (by simp) |>.exists_lipschitzOnWith
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hd
  let B := Metric.closedBall x r
  have hb : B ∈ 𝓝 (a (p x)) := by rw [ha hx]; exact Metric.closedBall_mem_nhds _ hr
  refine ⟨p '' B,?_,?_⟩
  · filter_upwards [inter_mem_nhdsWithin S (ho.mem_nhds hz),
      mem_nhdsWithin_of_mem_nhds ((hwa.contDiffAt hw).continuousAt.preimage_mem_nhds hb)]
      with y hy hy'
    obtain ⟨u,hu,rfl⟩ := (show y ∈ p '' U from he.symm ▸ hy)
    exact ⟨u,by simpa only [mem_preimage,ha hu] using hy',rfl⟩
  · have hf : μH[(k : ℝ)] B < ⊤ := by
      simpa only [finrank_euclideanSpace_fin] using
        (isCompact_closedBall x r).measure_lt_top (μ := μH[Module.finrank ℝ (E k)])
    apply ((hl.mono hr').hausdorffMeasure_image_le (Nat.cast_nonneg k)).trans_lt
    rw [ENNReal.rpow_natCast]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hf

theorem Domain.boundaryUnit_finite (h : Domain ∞ Ω) :
    μH[((2*d-2 : ℕ) : ℝ)] (boundaryUnit Ω) < ⊤ := by
  have hh (x) (hx : x ∈ boundaryUnit Ω) :
      ∃ T ∈ 𝓝[boundaryUnit Ω] x, μH[((2*d-2 : ℕ) : ℝ)] T < ⊤ := by
    obtain ⟨U,p,V,hp,ho,hv,he⟩ := h.boundaryUnit_chart hx
    exact patch_finite_near hp ho he hx hv
  choose! T ht hT using hh
  obtain ⟨s,hs,hsub⟩ := h.boundaryUnit_compact.elim_nhdsWithin_subcover T ht
  exact (measure_mono hsub).trans_lt (measure_biUnion_lt_top s.finite_toSet
    (fun x hx => hT x (hs x hx)))

theorem Domain.section_finite (h : Domain ∞ Ω) : IsFiniteMeasure (sectionMeasure Ω) := by
  let μ : Measure (State d) := μH[((2*d-2 : ℕ) : ℝ)]
  let ρ := fun z => ENNReal.ofReal ⟪normal Ω (pos z),vel z⟫
  have he : ∀ᵐ z ∂μ.restrict (sectionSpace Ω), ρ z ≤ 1 := by
    filter_upwards [ae_restrict_mem h.section_measurable] with z hz
    apply ENNReal.ofReal_le_one.mpr
    exact (real_inner_le_norm _ _).trans (by rw [h.normal_unit hz.1,hz.2.1,mul_one])
  constructor
  unfold sectionMeasure
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  refine (lintegral_mono_ae he).trans_lt ?_
  rw [lintegral_const,one_mul,Measure.restrict_apply_univ]
  exact (measure_mono (show sectionSpace Ω ⊆ boundaryUnit Ω from fun _ hz =>
    ⟨hz.1,hz.2.1⟩)).trans_lt h.boundaryUnit_finite

end Ivrii
