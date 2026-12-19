module

public import TwoTermWeylLawLean.ImpactGraph

@[expose] public section
noncomputable section

open Function Set Filter MeasureTheory Asymptotics Metric
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Impact

variable {d : ℕ} {Ω : Set (V d)} {n : ℕ} {H : Set (Stamp d)} {ν : Measure (State d)}

def liftTo (Ω : Set (V d)) (n : ℕ) (H : Set (Stamp d)) : Set (State d) :=
  {z | ∃ b ∈ H, Prefix Ω z (n+1) b}

def reach (Ω : Set (V d)) (n : ℕ) : Set (Stamp d) :=
  {b | ∃ z, Prefix Ω z (n+1) b}

def pull (Ω : Set (V d)) (H : Set (Stamp d)) : Set (Stamp d) :=
  {a | ∃ b ∈ H, Leg Ω a b}

def advance (Ω : Set (V d)) (A : Set (Stamp d)) : Set (Stamp d) :=
  {b | ∃ a ∈ A, Leg Ω a b}

theorem reach_measurable (ho : IsOpen Ω) (n : ℕ) : MeasurableSet (reach Ω n) := by
  have he : reach Ω n = ⋃ k : ℕ, ends Ω (k : ℝ) n := by
    ext b
    constructor
    · rintro ⟨z,h⟩
      obtain ⟨k,hk⟩ := exists_nat_gt b.2
      exact mem_iUnion.mpr ⟨k,(z,b),⟨h,hk⟩,rfl⟩
    · intro h
      obtain ⟨_,⟨z,b⟩,⟨hp,_⟩,rfl⟩ := mem_iUnion.mp h
      exact ⟨z,hp⟩
  rw [he]
  exact MeasurableSet.iUnion (fun _ => ends_measurable ho _ _)

theorem pull_measurable (ho : IsOpen Ω) (hH : MeasurableSet H) :
    MeasurableSet (pull Ω H) := by
  have : PolishSpace (Dir d) := isClosed_sphere.polishSpace
  let G := {p : Stamp d × Stamp d | Leg Ω p.1 p.2 ∧ p.2 ∈ H}
  have hj : Set.InjOn Prod.fst G := by
    rintro ⟨a,b⟩ hb ⟨a',c⟩ hc he
    change a = a' at he
    subst a'
    exact Prod.ext rfl (hb.1.unique hc.1 ho)
  have hm : MeasurableSet G := (leg_measurable ho).inter (measurable_snd hH)
  convert hm.image_of_continuousOn_injOn continuous_fst.continuousOn hj using 1
  ext a
  constructor
  · rintro ⟨b,hb,hl⟩
    exact ⟨(a,b),⟨hl,hb⟩,rfl⟩
  · rintro ⟨⟨a,b⟩,⟨hl,hb⟩,rfl⟩
    exact ⟨b,hb,hl⟩

theorem pull_source (Ω : Set (V d)) (n : ℕ) (H : Set (Stamp d)) :
    liftTo Ω (n+1) H = liftTo Ω n (pull Ω H) := by
  ext z
  constructor
  · rintro ⟨b,hb,a,ha,hl⟩
    exact ⟨a,⟨b,hb,hl⟩,ha⟩
  · rintro ⟨a,⟨b,hb,hl⟩,ha⟩
    exact ⟨b,hb,a,ha,hl⟩

theorem advance_reach (ho : IsOpen Ω) (n : ℕ) (H : Set (Stamp d)) :
    advance Ω (reach Ω n ∩ pull Ω H) = reach Ω (n+1) ∩ H := by
  ext b
  constructor
  · rintro ⟨a,⟨⟨z,ha⟩,⟨c,hc,hl⟩⟩,hg⟩
    exact ⟨⟨z,a,ha,hg⟩,(hl.unique hg ho) ▸ hc⟩
  · rintro ⟨⟨z,a,ha,hl⟩,hb⟩
    exact ⟨a,⟨⟨z,ha⟩,⟨b,hb,hl⟩⟩,hl⟩

/-- The two remaining Jacobian identities. The first is the suspension
formula at a first hit, restricted to a measurable target set. The second
concerns a single section step with elapsed time recorded. Neither
assumption quantifies over the number of impacts. -/
structure FluxIdentities (Ω : Set (V d)) (ν : Measure (State d)) : Prop where
  first : ∀ H : Set (Stamp d), MeasurableSet H →
    liouville Ω (liftTo Ω 0 H) = (ν.prod volume) (reach Ω 0 ∩ H)
  step : ∀ A : Set (Stamp d), MeasurableSet A →
    (∀ a ∈ A, 0 < a.2 ∧ (∃ p, Leg Ω p a) ∧ ∃ b, Leg Ω a b) →
    (ν.prod volume) A = (ν.prod volume) (advance Ω A)

theorem transport (ho : IsOpen Ω) (hf : FluxIdentities Ω ν) (n : ℕ)
    (hH : MeasurableSet H) :
    liouville Ω (liftTo Ω n H) = (ν.prod volume) (reach Ω n ∩ H) := by
  induction n generalizing H with
  | zero => exact hf.first H hH
  | succ n ih =>
    have hm := pull_measurable ho hH
    rw [pull_source,ih hm,← advance_reach ho]
    apply hf.step _ ((reach_measurable ho n).inter hm)
    rintro a ⟨⟨z,hz⟩,⟨b,_,hl⟩⟩
    refine ⟨hz.positive,?_,b,hl⟩
    obtain ⟨p,_,hp⟩ := hz
    exact ⟨p,hp⟩

theorem volume_stamp (ho : IsOpen Ω) (hf : FluxIdentities Ω ν) (T : ℝ) (n : ℕ) :
    liouville Ω (starts Ω T n) = (ν.prod volume) (ends Ω T n) := by
  let H := {b : Stamp d | b.2 < T}
  have he : starts Ω T n = liftTo Ω n H := by
    ext z
    constructor
    · rintro ⟨⟨z,b⟩,⟨hp,ht⟩,rfl⟩
      exact ⟨b,ht,hp⟩
    · rintro ⟨b,ht,hp⟩
      exact ⟨(z,b),⟨hp,ht⟩,rfl⟩
  have he' : ends Ω T n = reach Ω n ∩ H := by
    ext b
    constructor
    · rintro ⟨⟨z,b⟩,⟨hp,ht⟩,rfl⟩
      exact ⟨⟨z,hp⟩,ht⟩
    · rintro ⟨⟨z,hp⟩,ht⟩
      exact ⟨(z,b),⟨hp,ht⟩,rfl⟩
  rw [he,he']
  exact transport ho hf n (measurableSet_lt measurable_snd measurable_const)

end Impact

end Weyl

