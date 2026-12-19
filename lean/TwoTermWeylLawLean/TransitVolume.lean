module

public import TwoTermWeylLawLean.PolarVolume
public import TwoTermWeylLawLean.Transit

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Impact

variable {d : ℕ} {Ω : Set (V d)} {H : Set (State d)}

theorem crossing_volume (hΩ : Domain Ω) (T : ℝ) (hm : MeasurableSet H) (n : ℕ) :
    entire d (entryLines Ω T H n) ≤ entire d (exitLines Ω T H n) := by
  have ho := hΩ.2.2.1
  have : PolishSpace (Dir d) := isClosed_sphere.polishSpace
  let S : Set (Entry d) := crossingSet Ω T H n ×ˢ Ioo 0 1
  have hs : MeasurableSet S := (crossing_measurable ho T hm n).prod measurableSet_Ioo
  have hj : InjOn terminal S := by
    intro p hp q hq he
    obtain ⟨hr,hv⟩ := speed_recovers (v := p.1.2.1.2) (w := q.1.2.1.2)
      hp.2.1 hq.2.1 (congrArg Prod.snd he)
    have hb : baseLine p.1.2 = baseLine q.1.2 :=
      Prod.ext (show (terminal p).1 = (terminal q).1 from congrArg Prod.fst he) hv
    obtain ⟨_,hz,ha⟩ := lasts_recover ho hp.1.1 hq.1.1 hp.1.2.1 hq.1.2.1 hb
    exact Prod.ext (Prod.ext hz ha) hr
  have hle : ambient d (source '' S) ≤ ambient d (terminal '' S) :=
    prefix_volume hΩ n hs (continuous_fst.comp continuous_fst) (continuous_snd.comp continuous_fst)
      continuous_snd (fun _ h => ⟨h.2.1,h.1.1⟩) hj
  rw [cone_volume (entryLines_measurable ho T hm n),cone_volume (exitLines_measurable ho T hm n)]
  apply mul_le_mul_right
  refine le_trans (measure_mono ?_) (hle.trans (measure_mono ?_))
  · rintro _ ⟨⟨_,r⟩,⟨⟨p,hp,rfl⟩,hr⟩,rfl⟩
    exact ⟨(p,r),⟨hp,hr⟩,rfl⟩
  · rintro _ ⟨⟨p,r⟩,⟨hp,hr⟩,rfl⟩
    exact ⟨(baseLine p.2,r),⟨⟨p,hp,rfl⟩,hr⟩,rfl⟩

theorem transit_le (hΩ : Domain Ω) (T : ℝ) (hm : MeasurableSet H) :
    entire d (⋃ n, entryLines Ω T H n) ≤ entire d H := by
  refine (measure_iUnion_le _).trans ((tsum_le_tsum (fun n => crossing_volume hΩ T hm n)).trans ?_)
  rw [← measure_iUnion (exitLines_disjoint hΩ.2.2.1 T H) (exitLines_measurable hΩ.2.2.1 T hm)]
  apply measure_mono
  apply iUnion_subset
  rintro n _ ⟨p,hp,rfl⟩
  exact hp.2.2

end Impact
end Weyl
