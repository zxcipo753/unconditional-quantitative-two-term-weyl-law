module

public import TwoTermWeylLawLean.Impacts

@[expose] public section
noncomputable section

open Function Set Filter MeasureTheory Asymptotics Metric
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Impact

variable {d : ℕ} {Ω : Set (V d)} {z : State d} {m n : ℕ} {T : ℝ}

theorem leg_open_segment (ho : IsOpen Ω) :
    MeasurableSet {p : Stamp d × Stamp d | ∀ s ∈ Ioo p.1.2 p.2.2, line p.1 s ∈ Ω} := by
  let S := (fun p : (Stamp d × Stamp d) × ℝ => line p.1.1 p.2) ⁻¹' Ωᶜ
  let U := {p : (Stamp d × Stamp d) × ℝ | p.1.1.2 < p.2 ∧ p.2 < p.1.2.2}
  have hS : IsClosed S := ho.isClosed_compl.preimage (by unfold line; fun_prop)
  have hU : IsOpen U :=
    (isOpen_lt (by fun_prop) continuous_snd).inter (isOpen_lt continuous_snd (by fun_prop))
  convert (BorelFlight.project_mixed hS hU).compl using 1
  ext p
  simp only [mem_compl_iff,mem_ofPred_eq,mem_Ioo,S,U,mem_preimage]
  exact ⟨fun h ⟨t,h₁,h₂⟩ => h₁ (h t h₂),fun h t ht => by
    by_contra he
    exact h ⟨t,he,ht⟩⟩

theorem leg_measurable (ho : IsOpen Ω) :
    MeasurableSet {p : Stamp d × Stamp d | Leg Ω p.1 p.2} := by
  have mx : Measurable (fun p : Stamp d × Stamp d => p.2.1.1) := by fun_prop
  have mv : Measurable (fun p : Stamp d × Stamp d => p.1.1.2.val) := by fun_prop
  have mn := (BorelFlight.measurable_normal Ω).comp mx
  have mi := mv.inner (𝕜 := ℝ) mn
  unfold Leg
  rw [Set.ofPred_and,Set.ofPred_and,Set.ofPred_and,Set.ofPred_and,Set.ofPred_and]
  refine MeasurableSet.inter (measurableSet_lt (by fun_prop) (by fun_prop)) ?_
  refine MeasurableSet.inter (mx isClosed_frontier.measurableSet) ?_
  refine MeasurableSet.inter (measurableSet_eq_fun (by unfold line; fun_prop) mx) ?_
  refine MeasurableSet.inter (measurableSet_lt measurable_const mi) ?_
  exact MeasurableSet.inter (measurableSet_eq_fun (by fun_prop)
    (mv.sub ((measurable_const.mul mi).smul mn))) (leg_open_segment ho)

theorem prefix_measurable (ho : IsOpen Ω) (n : ℕ) :
    MeasurableSet {p : State d × Stamp d | Prefix Ω p.1 n p.2} := by
  have : PolishSpace (Dir d) := isClosed_sphere.polishSpace
  induction n with
  | zero =>
    simp only [Prefix,Set.ofPred_and]
    exact ((measurable_fst.comp measurable_fst) ho.measurableSet).inter
      (measurableSet_eq_fun measurable_snd (measurable_fst.prodMk measurable_const))
  | succ n ih =>
    let A := {p : (State d × Stamp d) × Stamp d |
      Prefix Ω p.1.1 n p.2 ∧ Leg Ω p.2 p.1.2}
    have hm : MeasurableSet A :=
      ((((measurable_fst.comp measurable_fst).prodMk measurable_snd) ih).inter
        ((measurable_snd.prodMk (measurable_snd.comp measurable_fst)) (leg_measurable ho)))
    have hj : Set.InjOn Prod.fst A := by
      rintro ⟨p,a⟩ ha ⟨q,b⟩ hb he
      change p = q at he
      subst q
      exact Prod.ext rfl (ha.1.deterministic hb.1 ho)
    convert hm.image_of_continuousOn_injOn continuous_fst.continuousOn hj using 1
    ext p
    constructor
    · rintro ⟨a,ha,hl⟩
      exact ⟨(p,a),⟨ha,hl⟩,rfl⟩
    · rintro ⟨⟨q,a⟩,ha,rfl⟩
      exact ⟨a,ha⟩

/-- Index n stands for impact number n+1. -/
def graph (Ω : Set (V d)) (T : ℝ) (n : ℕ) : Set (State d × Stamp d) :=
  {p | Prefix Ω p.1 (n+1) p.2 ∧ p.2.2 < T}

def starts (Ω : Set (V d)) (T : ℝ) (n : ℕ) := Prod.fst '' graph Ω T n
def ends (Ω : Set (V d)) (T : ℝ) (n : ℕ) := Prod.snd '' graph Ω T n

theorem graph_measurable (ho : IsOpen Ω) (T : ℝ) (n : ℕ) : MeasurableSet (graph Ω T n) :=
  (prefix_measurable ho (n+1)).inter
    (measurableSet_lt (measurable_snd.comp measurable_snd) measurable_const)

theorem starts_measurable (ho : IsOpen Ω) (T : ℝ) (n : ℕ) :
    MeasurableSet (starts Ω T n) := by
  have : PolishSpace (Dir d) := isClosed_sphere.polishSpace
  apply (graph_measurable ho T n).image_of_continuousOn_injOn continuous_fst.continuousOn
  rintro ⟨z,a⟩ ha ⟨w,b⟩ hb he
  change z = w at he
  subst w
  exact Prod.ext rfl (ha.1.deterministic hb.1 ho)

theorem ends_measurable (ho : IsOpen Ω) (T : ℝ) (n : ℕ) :
    MeasurableSet (ends Ω T n) := by
  have : PolishSpace (Dir d) := isClosed_sphere.polishSpace
  apply (graph_measurable ho T n).image_of_continuousOn_injOn continuous_snd.continuousOn
  rintro ⟨z,a⟩ ha ⟨w,b⟩ hb he
  change a = b at he
  subst b
  exact Prod.ext (ha.1.recover hb.1 ho).2 rfl

theorem ends_disjoint (ho : IsOpen Ω) (T : ℝ) :
    Pairwise (Disjoint on ends Ω T) := by
  intro m n hmn
  apply Set.disjoint_left.mpr
  rintro p ⟨⟨z,a⟩,ha,he⟩ ⟨⟨w,b⟩,hb,hg⟩
  change a = p at he
  change b = p at hg
  subst a b
  exact hmn (Nat.succ.inj (ha.1.recover hb.1 ho).1)

theorem starts_nested (Ω : Set (V d)) (T : ℝ) : Antitone (starts Ω T) := by
  apply antitone_nat_of_succ_le
  rintro n _ ⟨⟨z,b⟩,⟨hp,ht⟩,rfl⟩
  obtain ⟨a,ha,hl⟩ := hp
  exact ⟨(z,a),⟨ha,hl.1.trans ht⟩,rfl⟩

end Impact

end Weyl

