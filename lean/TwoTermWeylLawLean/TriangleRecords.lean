module

public import TwoTermWeylLawLean.TriangleChart

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Triangle

open Variation

variable {d : ℕ} {Ω : Set (V d)} {x : Logbook d} {S : Set (Logbook d)}

def readFrame (x : Logbook d) : Frame d :=
  ⟨site x 1,site x 2,site x 3,speedVec x 0,speedVec x 1,speedVec x 2,
    elapsed x 0,elapsed x 1,elapsed x 2,elapsed x 3⟩

theorem record_positive {z : State d} {o : Orbit d} {r : ℝ} (h : Regular Ω z o)
    (hr : 0 < r) (i : ℕ) :
    0 < ⟪speedVec (recordPath z o r) i,normal Ω (site (recordPath z o r) (i+1))⟫ := by
  have ha := h.incidence (i+1)
  rw [add_sub_cancel_right] at ha
  simp only [speedVec,recordPath,site,Nat.succ_ne_zero,ite_false,Nat.cast_succ,real_inner_smul_left]
  exact mul_pos hr ha

theorem time_positive {z : State d} {o : Orbit d} {r : ℝ} (h : Regular Ω z o)
    (hr : 0 < r) (i : ℕ) (hi : i ≠ 0) : 0 < elapsed (recordPath z o r) i := by
  simp only [elapsed,recordPath,ite_eq_right hi]
  exact div_pos (sub_pos.mpr (h.mono (by omega))) hr

theorem recorded (hΩ : Domain Ω) (hx : x ∈ periodicRecords Ω 3) :
    Ray Ω (readFrame x) ∧ (readFrame x).v = x.1.2 ∧
      (readFrame x).A = x.1.1 + (readFrame x).l • (readFrame x).v := by
  obtain ⟨z,o,t,r,h,hr,hi,he,hv,rfl⟩ := hx
  let y := recordPath z o r
  have hy : site y 4 = site y 1 := by
    have heq := (h.next_same hΩ.2.2.1 hi he hv).1
    simpa [site,y,recordPath] using heq
  have hu : speedVec y 3 = speedVec y 0 := by
    simp only [speedVec,y,recordPath,Nat.cast_zero,h.2.2.2.2.1,hv]
  obtain ⟨h₀,ha⟩ := record_crossing h hr 0
  obtain ⟨h₁,hb⟩ := record_crossing h hr 1
  obtain ⟨h₂,hc⟩ := record_crossing h hr 2
  have h₃ : site y 4 = site y 3 + elapsed y 3 • speedVec y 3 := (record_crossing h hr 3).1
  rw [hy,hu] at h₃
  refine ⟨⟨ha.1,hb.1,hc.1,record_positive h hr 0,record_positive h hr 1,record_positive h hr 2,
    ha.2.2,hb.2.2,hu.symm.trans hc.2.2,time_positive h hr 1 (by decide),
    time_positive h hr 2 (by decide),time_positive h hr 3 (by decide),h₁,h₂,h₃⟩,
    (record_history h hr 3).2.2.1,h₀⟩

def branchTime (Ω : Set (V d)) (x : Logbook d) (i : ℕ) :=
  rootTime Ω (x.2.1 i) (elapsed x i) ∘ itineraryMap Ω x i

theorem time_germ (hΩ : Domain Ω) (hs : ∀ y ∈ S, history Ω 4 y) (hx : x ∈ S)
    (i : ℕ) (hi : i < 4) :
    ContDiffAt ℝ 1 (branchTime Ω x i) x.1 ∧
    ∀ᶠ y in 𝓝[S] x, branchTime Ω x i y.1 = elapsed y i := by
  obtain ⟨hd,he⟩ := smooth_itinerary hΩ hs hx i hi.le
  have hc (y : Logbook d) (hy : y ∈ S) := (hs y hy).2.2.2.2 i hi
  have ht : Continuous (fun y : Logbook d => (y.2.1 i,elapsed y i)) := by
    unfold elapsed
    fun_prop
  have hr := root_spec hΩ (crossing_meets (hc x hx))
  constructor
  · apply ContDiffAt.comp _ _ (hd.of_le (by simp))
    rw [he.self_of_nhdsWithin hx]
    exact hr.1.of_le (by simp)
  · filter_upwards [self_mem_nhdsWithin,ht.continuousWithinAt.eventually hr.2.2,he]
      with y hy hly hey
    rw [branchTime,Function.comp_apply,hey]
    exact hly.mp (sd_boundary (crossing_meets (hc y hy)).1)

end Triangle
end Weyl
