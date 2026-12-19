module

public import TwoTermWeylLawLean.CompleteRays

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Impact

variable {d n m : ℕ} {Ω : Set (V d)} {T : ℝ} {z w : State d} {a b : Stamp d}

def lasts (Ω : Set (V d)) (T : ℝ) (a : Stamp d) : Prop :=
  a.2 ≤ T ∧ ∀ s ∈ Ioc a.2 T, line a s ∈ Ω

def baseLine (a : Stamp d) : State d := (line a 0,a.1.2)

theorem lasts_measurable (ho : IsOpen Ω) (T : ℝ) :
    MeasurableSet {a | lasts Ω T a} := by
  let S := {p : Stamp d × ℝ | line p.1 p.2 ∉ Ω ∧ p.2 ≤ T}
  let U := {p : Stamp d × ℝ | p.1.2 < p.2}
  have hs : IsClosed S :=
    (ho.isClosed_compl.preimage (show Continuous (fun p : Stamp d × ℝ => line p.1 p.2)
      by unfold line; fun_prop)).inter (isClosed_le continuous_snd continuous_const)
  have hu : IsOpen U := isOpen_lt (by fun_prop) continuous_snd
  unfold lasts
  rw [Set.ofPred_and]
  apply (measurableSet_le measurable_snd measurable_const).inter
  convert (BorelFlight.project_mixed hs hu).compl using 1
  ext a
  simp only [S,U,mem_compl_iff,mem_ofPred_eq,mem_Ioc]
  exact ⟨fun h ⟨s,⟨hn,hr⟩,hl⟩ => hn (h s ⟨hl,hr⟩),
    fun h s hs => by by_contra hh; exact h ⟨s,⟨hh,hs.2⟩,hs.1⟩⟩

theorem baseLine_cont (d : ℕ) : Continuous (baseLine (d := d)) := by
  unfold baseLine line
  fun_prop

theorem baseLine_at (a : Stamp d) (s : ℝ) :
    (baseLine a).1 + s • (baseLine a).2.val = line a s := by
  simp only [baseLine,line]
  module

theorem lasts_time_le (ho : IsOpen Ω) (hb : Prefix Ω w m b)
    (ha : Prefix Ω z n a) (hl : lasts Ω T a) (hk : lasts Ω T b)
    (he : baseLine a = baseLine b) : b.2 ≤ a.2 := by
  by_contra! ht
  have hh := hl.2 b.2 ⟨ht,hk.1⟩
  rw [← baseLine_at,he,baseLine_at,line,sub_self,zero_smul,add_zero] at hh
  exact hb.boundary ho (ha.nonneg.trans_lt ht) hh

theorem lasts_recover (ho : IsOpen Ω) (ha : Prefix Ω z n a) (hb : Prefix Ω w m b)
    (hl : lasts Ω T a) (hk : lasts Ω T b) (he : baseLine a = baseLine b) :
    n = m ∧ z = w ∧ a = b := by
  have ht := le_antisymm (lasts_time_le ho ha hb hk hl he.symm) (lasts_time_le ho hb ha hl hk he)
  have h₁ : a.1.1 = b.1.1 := by
    have he' : line a a.2 = line b b.2 := by rw [← baseLine_at,ht,he,baseLine_at]
    simpa [line] using he'
  have hab : a = b := Prod.ext (Prod.ext h₁ (show (baseLine a).2 = (baseLine b).2 from congrArg Prod.snd he)) ht
  subst b
  exact ⟨(ha.recover hb ho).1,(ha.recover hb ho).2,rfl⟩

def crossingSet (Ω : Set (V d)) (T : ℝ) (H : Set (State d)) (n : ℕ) :
    Set (State d × Stamp d) :=
  {p | Prefix Ω p.1 n p.2 ∧ lasts Ω T p.2 ∧ baseLine p.2 ∈ H}

theorem crossing_measurable (ho : IsOpen Ω) (T : ℝ) {H : Set (State d)} (hm : MeasurableSet H)
    (n : ℕ) : MeasurableSet (crossingSet Ω T H n) :=
  (prefix_measurable ho n).inter ((measurable_snd (lasts_measurable ho T)).inter
    (((baseLine_cont d).measurable.comp measurable_snd) hm))

def entryLines (Ω : Set (V d)) (T : ℝ) (H : Set (State d)) (n : ℕ) :=
  Prod.fst '' crossingSet Ω T H n
def exitLines (Ω : Set (V d)) (T : ℝ) (H : Set (State d)) (n : ℕ) :=
  (baseLine ∘ Prod.snd) '' crossingSet Ω T H n

theorem entryLines_measurable (ho : IsOpen Ω) (T : ℝ) {H : Set (State d)} (hm : MeasurableSet H)
    (n : ℕ) : MeasurableSet (entryLines Ω T H n) := by
  have : PolishSpace (Dir d) := isClosed_sphere.polishSpace
  apply (crossing_measurable ho T hm n).image_of_continuousOn_injOn continuous_fst.continuousOn
  rintro ⟨z,a⟩ ha ⟨w,b⟩ hb he
  change z = w at he
  subst w
  exact Prod.ext rfl (ha.1.deterministic hb.1 ho)

theorem exitLines_measurable (ho : IsOpen Ω) (T : ℝ) {H : Set (State d)} (hm : MeasurableSet H)
    (n : ℕ) : MeasurableSet (exitLines Ω T H n) := by
  have : PolishSpace (Dir d) := isClosed_sphere.polishSpace
  apply (crossing_measurable ho T hm n).image_of_continuousOn_injOn
    ((baseLine_cont d).comp continuous_snd).continuousOn
  intro p hp q hq he
  have hh := lasts_recover ho hp.1 hq.1 hp.2.1 hq.2.1 he
  exact Prod.ext hh.2.1 hh.2.2

theorem exitLines_disjoint (ho : IsOpen Ω) (T : ℝ) (H : Set (State d)) :
    Pairwise (Function.onFun Disjoint (exitLines Ω T H)) := by
  intro n m hnm
  apply disjoint_left.mpr
  rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,he⟩
  exact hnm (lasts_recover ho hp.1 hq.1 hp.2.1 hq.2.1 he.symm).1

end Impact
end Weyl
