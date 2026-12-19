module

public import TwoTermWeylLawLean.TriangleRecords

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Triangle

open Variation

variable {d : ℕ} {Ω : Set (V d)} {x : Logbook d}

/-- All data at the three vertices extend to smooth functions of the
initial free line near any chosen record. The extensions need only match
on the recorded subset. -/
theorem local_chart (hΩ : Domain Ω) (hx : x ∈ periodicRecords Ω 3) :
    ∃ F, (∀ᶠ p in 𝓝 x.1, Chart F p) ∧
      ∀ᶠ y in 𝓝[periodicRecords Ω 3] x, Fits Ω F y.1 := by
  have hs : ∀ y ∈ periodicRecords Ω 3, history Ω 4 y := by
    rintro _ ⟨z,o,t,r,h,hr,_,_,_,rfl⟩
    exact record_history h hr _
  obtain ⟨h₀,e₀⟩ := smooth_itinerary hΩ hs hx 0 (by decide)
  obtain ⟨h₁,e₁⟩ := smooth_itinerary hΩ hs hx 1 (by decide)
  obtain ⟨h₂,e₂⟩ := smooth_itinerary hΩ hs hx 2 (by decide)
  obtain ⟨h₃,e₃⟩ := smooth_itinerary hΩ hs hx 3 (by decide)
  obtain ⟨hl,el⟩ := time_germ hΩ hs hx 0 (by decide)
  obtain ⟨hf,ef⟩ := time_germ hΩ hs hx 1 (by decide)
  obtain ⟨hg,eg⟩ := time_germ hΩ hs hx 2 (by decide)
  obtain ⟨hh,eh⟩ := time_germ hΩ hs hx 3 (by decide)
  let P := itineraryMap Ω x
  let L := branchTime Ω x
  let F : Phase d → Frame d := fun p => ⟨(P 1 p).1,(P 2 p).1,(P 3 p).1,
    (P 0 p).2,(P 1 p).2,(P 2 p).2,L 0 p,L 1 p,L 2 p,L 3 p⟩
  refine ⟨F,chart_of_smooth (F := F) (h₁.fst.of_le (by simp)) (h₂.fst.of_le (by simp))
    (h₃.fst.of_le (by simp)) (h₀.snd.of_le (by simp)) (h₁.snd.of_le (by simp))
    (h₂.snd.of_le (by simp)) hl hf hg hh,?_⟩
  filter_upwards [self_mem_nhdsWithin,e₀,e₁,e₂,e₃,el,ef,eg,eh]
    with y hy h₀' h₁' h₂' h₃' hl' hf' hg' hh'
  have he : F y.1 = readFrame y := by
    unfold F P L
    rw [h₀',h₁',h₂',h₃',hl',hf',hg',hh']
    rfl
  rw [Fits,he]
  exact recorded hΩ hy

end Triangle
end Weyl
