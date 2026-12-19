module

public import TwoTermWeylLawLean.ImpactGerm
public import TwoTermWeylLawLean.VanishingJets
public import TwoTermWeylLawLean.SmallPeriods

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Variation

open Impact

variable {d q : ℕ} {Ω : Set (V d)} {x : Logbook d} {S : Set (Logbook d)}

def itineraryMap (Ω : Set (V d)) (x : Logbook d) : ℕ → Phase d → Phase d
  | 0 => id
  | i+1 => impactMap Ω (x.2.1 i) (elapsed x i) ∘ itineraryMap Ω x i

theorem crossing_meets {i : ℕ} (hc : crossing Ω x i) :
    meets Ω (x.2.1 i) (elapsed x i) := by
  change site x i + elapsed x i • speedVec x i ∈ frontier Ω ∧
    ⟪speedVec x i,normal Ω (site x i + elapsed x i • speedVec x i)⟫ ≠ 0
  rw [← hc.1]
  exact ⟨hc.2.1,hc.2.2.1⟩

/-- Nearby records select the same implicit branches. This refers to
relative neighborhoods of records, including all the chosen hit times. -/
theorem nearby_impact (hΩ : Domain Ω) {i : ℕ} (hc : ∀ y ∈ S, crossing Ω y i)
    (hx : x ∈ S) :
    ∀ᶠ y in 𝓝[S] x, impactMap Ω (x.2.1 i) (elapsed x i) (y.2.1 i) = y.2.1 (i+1) := by
  have ht : Continuous (fun y : Logbook d => (y.2.1 i, elapsed y i)) := by
    unfold elapsed
    fun_prop
  have hr := root_spec hΩ (crossing_meets (hc x hx))
  filter_upwards [self_mem_nhdsWithin,ht.continuousWithinAt.eventually hr.2.2] with y hy he
  have hs := hc y hy
  let l := rootTime Ω (x.2.1 i) (elapsed x i)
  have hl : l (y.2.1 i) = elapsed y i :=
    he.mp (sd_boundary (crossing_meets hs).1)
  have hpt : point l (y.2.1 i) = site y (i+1) := by
    rw [point,hl]
    exact hs.1.symm
  exact Prod.ext hpt (show reflect (normal Ω (point l (y.2.1 i))) (speedVec y i) =
    speedVec y (i+1) by rw [hpt,hs.2.2.2])

theorem smooth_itinerary (hΩ : Domain Ω) (hs : ∀ y ∈ S, history Ω q y)
    (hx : x ∈ S) (i : ℕ) (hi : i ≤ q) :
    ContDiffAt ℝ ∞ (itineraryMap Ω x i) x.1 ∧
    ∀ᶠ y in 𝓝[S] x, itineraryMap Ω x i y.1 = y.2.1 i := by
  induction i with
  | zero =>
    refine ⟨contDiffAt_id,?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (Prod.ext (hs y hy).2.1 (hs y hy).2.2.1 : y.2.1 0 = y.1).symm
  | succ i ih =>
    obtain ⟨hd,he⟩ := ih (by omega)
    have hc : ∀ y ∈ S, crossing Ω y i := fun y hy => (hs y hy).2.2.2.2 i hi
    rw [itineraryMap]
    constructor
    · apply ContDiffAt.comp _ _ hd
      rw [he.self_of_nhdsWithin hx]
      exact impact_smooth hΩ (crossing_meets (hc x hx))
    · filter_upwards [he,nearby_impact hΩ hc hx] with y hy hh
      rw [Function.comp_apply,hy,hh]

/-- Difference of outgoing position and velocity after q additional
impacts. Both velocities have the initial speed, not necessarily one. -/
def sectionDefect (Ω : Set (V d)) (q : ℕ) (x : Logbook d) : Phase d → Phase d :=
  itineraryMap Ω x (q+1) - itineraryMap Ω x 1

theorem defect_germ (hΩ : Domain Ω) (hs : ∀ y ∈ S, history Ω (q+1) y)
    (hc : ∀ y ∈ S, y.2.1 (q+1) = y.2.1 1) (hx : x ∈ S) :
    ContDiffAt ℝ ∞ (sectionDefect Ω q x) x.1 ∧
      ∀ᶠ y in 𝓝[S] x, sectionDefect Ω q x y.1 = 0 := by
  obtain ⟨h₁,e₁⟩ := smooth_itinerary hΩ hs hx 1 (by omega)
  obtain ⟨h₂,e₂⟩ := smooth_itinerary hΩ hs hx (q+1) le_rfl
  refine ⟨h₂.sub h₁,?_⟩
  filter_upwards [e₁,e₂,self_mem_nhdsWithin] with y hy hy' hys
  rw [sectionDefect,Pi.sub_apply,hy',hy,hc y hys,sub_self]

end Variation
end Weyl
