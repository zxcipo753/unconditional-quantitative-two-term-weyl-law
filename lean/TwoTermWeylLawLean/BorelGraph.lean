module

public import TwoTermWeylLawLean.Projection
public import TwoTermWeylLawLean.Backward
public import TwoTermWeylLawLean.Reduction

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics Metric
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl

namespace BorelFlight

abbrev Code (d : ℕ) := (ℤ → ℝ) × (ℤ → V d) × (ℤ → V d)
abbrev Data (d : ℕ) := State d × Code d

variable {d : ℕ} {Ω : Set (V d)}

def read (p : Data d) : Orbit d := ⟨p.2.1,p.2.2.1,p.2.2.2⟩

theorem measurable_normal (Ω : Set (V d)) : Measurable (normal Ω) :=
  ((InnerProductSpace.toDual ℝ (V d)).symm.continuous.measurable.comp
    (measurable_fderiv ℝ (sd Ω))).neg

theorem time_cont (i : ℤ) : Continuous (fun p : Data d => (read p).t i) := by
  unfold read
  fun_prop

theorem point_cont (i : ℤ) : Continuous (fun p : Data d => (read p).y i) := by
  unfold read
  fun_prop

theorem vel_cont (i : ℤ) : Continuous (fun p : Data d => (read p).u i) := by
  unfold read
  fun_prop

theorem line_cont (i : ℤ) :
    Continuous (fun p : Data d × ℝ => (read p.1).atFlight i p.2) := by
  unfold Orbit.atFlight read
  fun_prop

theorem no_touch (hΩ : IsOpen Ω) (i : ℤ) :
    MeasurableSet {p : Data d | ∀ s ∈ Ioo ((read p).t i) ((read p).t (i+1)),
      (read p).atFlight i s ∈ Ω} := by
  let S := (fun p : Data d × ℝ => (read p.1).atFlight i p.2) ⁻¹' Ωᶜ
  let U := {p : Data d × ℝ | (read p.1).t i < p.2 ∧ p.2 < (read p.1).t (i+1)}
  have hS : IsClosed S := hΩ.isClosed_compl.preimage (line_cont i)
  have hU : IsOpen U := by
    exact (isOpen_lt ((time_cont i).comp continuous_fst) continuous_snd).inter
      (isOpen_lt continuous_snd ((time_cont (i+1)).comp continuous_fst))
  convert (project_mixed hS hU).compl using 1
  ext p
  simp only [mem_compl_iff,mem_ofPred_eq,mem_Ioo, S,U,mem_preimage]
  exact ⟨fun h ⟨t,h₁,h₂⟩ => h₁ (h t h₂),fun h t ht => by
    by_contra he
    exact h ⟨t,he,ht⟩⟩

theorem strict_times : MeasurableSet {p : Data d | StrictMono (read p).t} := by
  change MeasurableSet {p : Data d | ∀ i j : ℤ, i < j → (read p).t i < (read p).t j}
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro j
  by_cases h : i < j
  · simp only [h,true_implies]
    exact measurableSet_lt (time_cont _).measurable (time_cont _).measurable
  · simp [h]

theorem graph_measurable (hΩ : IsOpen Ω) :
    MeasurableSet {p : Data d | Regular Ω p.1 (read p)} := by
  have T := fun i => (time_cont (d := d) i).measurable
  have Y := fun i => (point_cont (d := d) i).measurable
  have U := fun i => (vel_cont (d := d) i).measurable
  have N := fun i => (measurable_normal Ω).comp (Y i)
  have F := fun i => (line_cont (d := d) i).measurable
  unfold Regular
  rw [Set.ofPred_and,Set.ofPred_and,Set.ofPred_and,Set.ofPred_and,Set.ofPred_and,
    Set.ofPred_and,Set.ofPred_and,Set.ofPred_and]
  refine MeasurableSet.inter ((measurable_fst.comp measurable_fst) hΩ.measurableSet) ?_
  refine MeasurableSet.inter (measurableSet_lt (T 0) measurable_const) ?_
  refine MeasurableSet.inter (measurableSet_lt measurable_const (T 1)) ?_
  refine MeasurableSet.inter (measurableSet_eq_fun ((F 0).comp
    (measurable_id.prodMk measurable_const)) (measurable_fst.comp measurable_fst)) ?_
  refine MeasurableSet.inter (measurableSet_eq_fun (U 0)
    (measurable_subtypeVal.comp (measurable_snd.comp measurable_fst))) ?_
  refine MeasurableSet.inter strict_times ?_
  refine MeasurableSet.inter (measurableSet_tendsto (l := atTop) atTop T) ?_
  refine MeasurableSet.inter (measurableSet_tendsto (l := atBot) atBot T) ?_
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  rw [Set.ofPred_and,Set.ofPred_and,Set.ofPred_and,Set.ofPred_and,Set.ofPred_and]
  refine MeasurableSet.inter (Y i isClosed_frontier.measurableSet) ?_
  refine MeasurableSet.inter (measurableSet_eq_fun (U i).norm measurable_const) ?_
  have m := (U (i-1)).inner (𝕜 := ℝ) (N i)
  refine MeasurableSet.inter (measurableSet_lt measurable_const m) ?_
  refine MeasurableSet.inter (measurableSet_eq_fun (U i)
    ((U (i-1)).sub ((measurable_const.mul m).smul (N i)))) ?_
  exact MeasurableSet.inter (measurableSet_eq_fun
    ((F i).comp (measurable_id.prodMk (T (i+1)))) (Y (i+1))) (no_touch hΩ i)

theorem graph_injective (hΩ : IsOpen Ω) :
    Set.InjOn Prod.fst {p : Data d | Regular Ω p.1 (read p)} := by
  rintro ⟨z,⟨t,y,u⟩⟩ h ⟨z',⟨t',y',u'⟩⟩ g he
  change z = z' at he
  subst z'
  have hh := Regular.unique h g hΩ
  simp only [read,Orbit.mk.injEq] at hh
  obtain ⟨rfl,rfl,rfl⟩ := hh
  rfl

theorem project_regular (hΩ : IsOpen Ω) {S : Set (Data d)} (hs : MeasurableSet S) :
    MeasurableSet {z : State d | ∃ o, Regular Ω z o ∧ (z,o.t,o.y,o.u) ∈ S} := by
  have : PolishSpace (Dir d) := isClosed_sphere.polishSpace
  have hm := ((graph_measurable hΩ).inter hs).image_of_continuousOn_injOn
    continuous_fst.continuousOn ((graph_injective hΩ).mono inter_subset_left)
  convert hm using 1
  ext z
  constructor
  · rintro ⟨o,ho,h⟩
    exact ⟨(z,o.t,o.y,o.u),⟨ho,h⟩,rfl⟩
  · rintro ⟨p,⟨ho,h⟩,rfl⟩
    exact ⟨read p,ho,h⟩

theorem singular_measurable (hΩ : IsOpen Ω) : MeasurableSet (singular Ω) := by
  have h := project_regular (d := d) hΩ MeasurableSet.univ
  simp only [mem_univ,and_true] at h
  exact (measurable_fst hΩ.measurableSet).inter h.compl

end BorelFlight

end Weyl

