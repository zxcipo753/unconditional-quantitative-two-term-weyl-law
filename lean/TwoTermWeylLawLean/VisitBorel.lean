module

public import TwoTermWeylLawLean.Residence

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Collar

open Impact BorelFlight

variable {d : ℕ} {Ω : Set (V d)} {r C a : ℝ} {M : ℝ≥0∞}

def event (Ω : Set (V d)) (A B a : ℝ) (i : ℤ) : Set (Data d × ℝ) :=
  {p | p.2 ∈ Icc A B ∧ p.2 ∈ Icc ((read p.1).t i) ((read p.1).t (i+1)) ∧
   (((read p.1).atFlight i p.2 ∈ closure Ω ∧ sd Ω ((read p.1).atFlight i p.2) ≤ a^2) ∧
     |⟪normal Ω ((read p.1).atFlight i p.2),(read p.1).u i⟫| ≤ a)}

theorem event_closed (hb : Bounds Ω r C M) (ha : a^2 ≤ r) (A B : ℝ) (i : ℤ) :
    IsClosed (event Ω A B a i) := by
  let x := fun p : Data d × ℝ => (read p.1).atFlight i p.2
  let S := {p | x p ∈ closure Ω ∧ sd Ω (x p) ≤ a^2}
  have hs : IsClosed S := (isClosed_closure.preimage (line_cont i)).inter
    (isClosed_le ((sd_cont Ω).comp (line_cont i)) continuous_const)
  have hn : ContinuousOn (fun p => normal Ω (x p)) S := by
    intro p hp
    exact ((hb.smooth _ hp.1 (hp.2.trans ha)).2.1.continuousAt.comp
      (line_cont i).continuousAt).continuousWithinAt
  have hv : ContinuousOn (fun p => |⟪normal Ω (x p),(read p.1).u i⟫|) S :=
    (hn.inner (𝕜 := ℝ) ((vel_cont i).comp continuous_fst).continuousOn).abs
  exact (isClosed_Icc.preimage continuous_snd).inter
    (((isClosed_le ((time_cont i).comp continuous_fst) continuous_snd).inter
      (isClosed_le continuous_snd ((time_cont (i+1)).comp continuous_fst))).inter
      (hs.isClosed_le hv continuousOn_const))

theorem visits_measurable (ho : IsOpen Ω) (hb : Bounds Ω r C M)
    (ha : a^2 ≤ r) (A B : ℝ) : MeasurableSet (visits Ω A B a) := by
  let S := {p : Data d | ∃ i : ℤ, ∃ t : ℝ, (p,t) ∈ event Ω A B a i}
  have hs : MeasurableSet S := by
    unfold S
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun i => project_closed (event_closed hb ha A B i)
  convert project_regular ho hs using 1
  ext z
  constructor
  · rintro ⟨⟨o,h⟩,t,ht,hh⟩
    obtain ⟨i,hi⟩ := h.cover t
    have hi' : t ∈ Icc (o.t i) (o.t (i+1)) := ⟨hi.1,hi.2.le⟩
    have hx := flow_closure ho h t
    have he := hh.1
    have hv := hh.2
    rw [flight_position ho h hi'] at hx he
    rw [flight_incidence ho h hi'] at hv
    exact ⟨o,h,i,t,ht,hi',⟨hx,he⟩,hv⟩
  · rintro ⟨o,h,i,t,ht,hi,⟨_,he⟩,hv⟩
    refine ⟨⟨o,h⟩,t,ht,?_⟩
    have hi' : t ∈ Icc (o.t i) (o.t (i+1)) := hi
    unfold thin
    rw [Set.mem_ofPred_eq,flight_position ho h hi',flight_incidence ho h hi']
    exact ⟨he,hv⟩

end Collar
end Weyl
