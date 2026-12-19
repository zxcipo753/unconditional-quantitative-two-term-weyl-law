module

public import TwoTermWeylLawLean.Transit

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Impact

open BorelFlight

variable {d : ℕ} {Ω : Set (V d)} {z w v : State d} {T : ℝ} {o : Orbit d}

def embedState (z : State d) : Phase d := (z.1,z.2.val)

def Reach (Ω : Set (V d)) (T : ℝ) (z w : State d) : Prop :=
  ∃ o, Regular Ω z o ∧ ∃ i : ℤ, T ∈ Ico (o.t i) (o.t (i+1)) ∧
    (o.atFlight i T,o.u i) = embedState w

theorem reaches (h : Regular Ω z o) (T : ℝ) : ∃ w, Reach Ω T z w := by
  obtain ⟨i,hi⟩ := h.cover T
  exact ⟨(o.atFlight i T,⟨o.u i,mem_sphere_zero_iff_norm.mpr (h.speed i)⟩),o,h,i,hi,rfl⟩

theorem embedState_inj (d : ℕ) : Function.Injective (embedState (d := d)) := by
  intro a b he
  exact Prod.ext (show (embedState a).1 = (embedState b).1 from congrArg Prod.fst he)
    (Subtype.ext (congrArg Prod.snd he))

theorem Reach.unique (h : Reach Ω T z w) (g : Reach Ω T z v) (ho : IsOpen Ω) : w = v := by
  obtain ⟨o,h,i,hi,he⟩ := h
  obtain ⟨p,g,j,hj,hf⟩ := g
  obtain rfl := h.unique g ho
  obtain rfl := (h.idx_eq hi).symm.trans (h.idx_eq hj)
  exact embedState_inj d (he.symm.trans hf)

/-- At a hit, keep the outgoing direction. Extend by the identity on
initial data that have no complete regular trajectory. -/
def flow (Ω : Set (V d)) (T : ℝ) (z : State d) : State d := by
  classical
  exact if h : ∃ w, Reach Ω T z w then h.choose else z

theorem Reach.eval (h : Reach Ω T z w) (ho : IsOpen Ω) : flow Ω T z = w := by
  have he : ∃ v, Reach Ω T z v := ⟨w,h⟩
  rw [flow,dite_eq_left he]
  exact he.choose_spec.unique h ho

theorem reach_at_measurable (ho : IsOpen Ω) {H : Set (State d)} (hm : MeasurableSet H) :
    MeasurableSet {p : State d × ℝ | ∃ w ∈ H, Reach Ω p.2 p.1 w} := by
  have : PolishSpace (Dir d) := isClosed_sphere.polishSpace
  have he := hm.image_of_continuousOn_injOn
    (show Continuous (embedState (d := d)) by unfold embedState; fun_prop).continuousOn
    (embedState_inj d).injOn
  let S := {p : Data d × ℝ | Regular Ω p.1.1 (read p.1) ∧
    ∃ i : ℤ, p.2 ∈ Ico ((read p.1).t i) ((read p.1).t (i+1)) ∧
      ((read p.1).atFlight i p.2,(read p.1).u i) ∈ embedState '' H}
  have hs : MeasurableSet S := by
    unfold S
    rw [Set.ofPred_and]
    apply (measurable_fst (BorelFlight.graph_measurable ho)).inter
    rw [ofPred_exists]
    apply MeasurableSet.iUnion
    intro i
    exact ((measurableSet_le ((time_cont i).measurable.comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd ((time_cont (i+1)).measurable.comp measurable_fst))).inter
      (((line_cont i).prodMk ((vel_cont i).comp continuous_fst)).measurable he)
  let f := fun p : Data d × ℝ => (p.1.1,p.2)
  have hf : InjOn f S := by
    intro a ha b hb hab
    exact Prod.ext (graph_injective ho ha.1 hb.1 (show (f a).1 = (f b).1 from congrArg Prod.fst hab))
      (show (f a).2 = (f b).2 from congrArg Prod.snd hab)
  convert hs.image_of_continuousOn_injOn (show Continuous f by unfold f; fun_prop).continuousOn hf using 1
  ext ⟨z,t⟩
  constructor
  · rintro ⟨w,hw,o,h,i,hi,heq⟩
    exact ⟨((z,o.t,o.y,o.u),t),⟨h,i,hi,w,hw,heq.symm⟩,rfl⟩
  · rintro ⟨⟨p,s⟩,⟨h,i,hi,w,hw,heq⟩,he'⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he'
    exact ⟨w,hw,read p,h,i,hi,heq.symm⟩

theorem flow_joint (ho : IsOpen Ω) :
    Measurable (fun p : State d × ℝ => flow Ω p.2 p.1) := by
  intro H hm
  convert (reach_at_measurable ho hm).union
    ((measurable_fst hm).diff (reach_at_measurable ho MeasurableSet.univ)) using 1
  ext ⟨z,t⟩
  simp only [mem_preimage,mem_union,mem_ofPred_eq,Set.mem_sdiff,mem_univ,true_and]
  by_cases h : ∃ w, Reach Ω t z w
  · obtain ⟨w,hw⟩ := h
    rw [hw.eval ho]
    exact ⟨fun hh => Or.inl ⟨w,hh,hw⟩,by
      rintro (⟨v,hv,g⟩ | ⟨_,hn⟩)
      · exact (g.unique hw ho) ▸ hv
      · exact (hn ⟨w,hw⟩).elim⟩
  · rw [flow,dite_eq_right h]
    exact ⟨fun hh => Or.inr ⟨hh,h⟩,by
      rintro (⟨v,_,g⟩ | ⟨hz,_⟩)
      · exact (h ⟨v,g⟩).elim
      · exact hz⟩

theorem flow_measurable (ho : IsOpen Ω) (T : ℝ) : Measurable (flow Ω T) :=
  (flow_joint ho).comp (measurable_id.prodMk measurable_const)

end Impact
end Weyl
