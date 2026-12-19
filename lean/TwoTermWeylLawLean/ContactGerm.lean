module

public import TwoTermWeylLawLean.PeriodThree
public import TwoTermWeylLawLean.WallSlice
public import TwoTermWeylLawLean.TrialRank

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Jet

open Variation

variable {d k j : ℕ}

open Impact

variable {q : ℕ} {Ω : Set (V d)} {x : Logbook d}

/-- Regular cyclic data, including the first contact on the next lap. -/
structure Cycle (Ω : Set (V d)) (q : ℕ) (x : Logbook d) : Prop where
  hist : history Ω (q+1) x
  pos : ∀ i ∈ Icc 1 q, 0 < elapsed x i
  endpt : x.2.1 (q+1) = x.2.1 1

theorem recorded_cycle (hΩ : Domain Ω) (hx : x ∈ periodicRecords Ω q) : Cycle Ω q x := by
  obtain ⟨z,o,t,r,h,hr,hi,he,hv,rfl⟩ := hx
  obtain ⟨hy,hu⟩ := h.next_same hΩ.2.2.1 hi he hv
  refine ⟨record_history h hr _,fun i hm => Triangle.time_positive h hr i
    (Nat.ne_of_gt hm.1),?_⟩
  simp [recordPath,hy,hu]

theorem frontier_of_sd (hΩ : Domain Ω) {y : V d} (he : sd Ω y = 0) : y ∈ frontier Ω := by
  have hy : y ∉ Ω := by
    intro hy
    have hc := Collar.exterior_nonempty hΩ
    exact ((sd_positive hΩ.2.2.1 hc).mpr hy).ne' he
  have hz : infDist y Ω = 0 := by
    rw [sd,infDist_zero_of_mem (show y ∈ Ωᶜ from hy),zero_sub,neg_eq_zero] at he
    exact he
  rw [frontier_eq_closure_inter_closure]
  exact ⟨(mem_closure_iff_infDist_zero hΩ.2.1).mpr hz,subset_closure hy⟩

theorem Cycle.smooth (h : Cycle Ω q x) (hΩ : Domain Ω) (i : ℕ) (hi : i ≤ q+1) :
    ContDiffAt ℝ ∞ (itineraryMap Ω x i) x.1 ∧ itineraryMap Ω x i x.1 = x.2.1 i := by
  have hs : ∀ y ∈ ({x} : Set (Logbook d)), history Ω (q+1) y := by
    rintro _ rfl
    exact h.hist
  obtain ⟨hd,he⟩ := smooth_itinerary hΩ hs (mem_singleton x) i hi
  exact ⟨hd,he.self_of_nhdsWithin (mem_singleton x)⟩

theorem Cycle.time (h : Cycle Ω q x) (hΩ : Domain Ω) (i : ℕ) (hi : i ≤ q) :
    ContDiffAt ℝ ∞ (Triangle.branchTime Ω x i) x.1 ∧
      Triangle.branchTime Ω x i x.1 = elapsed x i := by
  have hc := h.hist.2.2.2.2 i (Nat.lt_succ_of_le hi)
  have hr := root_spec hΩ (crossing_meets hc)
  obtain ⟨hd,he⟩ := h.smooth hΩ i (by omega)
  unfold Triangle.branchTime
  rw [Function.comp_apply,he]
  exact ⟨ContDiffAt.comp _ (by rw [he]; exact hr.1) hd,hr.2.1⟩

/-- The chosen implicit contact remains on the wall throughout an
ambient neighborhood. It need not remain a first contact there. -/
theorem Cycle.wall (h : Cycle Ω q x) (hΩ : Domain Ω) (i : ℕ) (hi : i ≤ q) :
    ∀ᶠ p in 𝓝 x.1, (itineraryMap Ω x (i+1) p).1 ∈ frontier Ω := by
  have hc := h.hist.2.2.2.2 i (Nat.lt_succ_of_le hi)
  have hr := root_spec hΩ (crossing_meets hc)
  obtain ⟨hd,he⟩ := h.smooth hΩ i (by omega)
  obtain ⟨hl,ht⟩ := h.time hΩ i hi
  have hh : Tendsto (fun p => (itineraryMap Ω x i p,Triangle.branchTime Ω x i p))
      (𝓝 x.1) (𝓝 (x.2.1 i,elapsed x i)) := by
    rw [← he,← ht]
    exact hd.continuousAt.prodMk_nhds hl.continuousAt
  filter_upwards [hh.eventually hr.2.2] with p hp
  exact frontier_of_sd hΩ (hp.mpr rfl)

theorem Cycle.speed (h : Cycle Ω q x) (hΩ : Domain Ω) (i : ℕ) (hi : i ≤ q+1) :
    ∀ᶠ p in 𝓝 x.1, ‖(itineraryMap Ω x i p).2‖ = ‖p.2‖ := by
  induction i with
  | zero => exact Eventually.of_forall fun _ => rfl
  | succ i ih =>
    filter_upwards [ih (by omega),h.wall hΩ i (by omega)] with p hp hy
    change ‖reflect (normal Ω (itineraryMap Ω x (i+1) p).1) (itineraryMap Ω x i p).2‖ = _
    exact (reflect_norm hΩ hy _).trans hp

end Jet
end Weyl
