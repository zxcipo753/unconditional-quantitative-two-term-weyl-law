module

public import TwoTermWeylLawLean.CompleteRays

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Impact

open scoped Pointwise
variable {d : ℕ} {Ω : Set (V d)}

def entire (d : ℕ) : Measure (State d) := (volume : Measure (V d)).prod (directions d)

def cone (S : Set (State d)) : Set (Phase d) :=
  (fun p : State d × ℝ => phase p.1 p.2) '' (S ×ˢ Ioo 0 1)

theorem speed_recovers {v w : Dir d} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (he : r • v.val = s • w.val) : r = s ∧ v = w := by
  have hr' : r = s := by
    simpa [norm_smul,abs_of_pos hr,abs_of_pos hs] using congrArg norm he
  subst s
  exact ⟨rfl,Subtype.ext (smul_right_injective _ hr.ne' he)⟩

theorem cone_measurable {S : Set (State d)} (hs : MeasurableSet S) :
    MeasurableSet (cone S) := by
  have : PolishSpace (Dir d) := isClosed_sphere.polishSpace
  apply (hs.prod measurableSet_Ioo).image_of_continuousOn_injOn
    (by unfold phase; fun_prop)
  rintro ⟨z,r⟩ hz ⟨w,s⟩ hw he
  obtain ⟨hr,hv⟩ := speed_recovers (v := z.2) (w := w.2) hz.2.1 hw.2.1
    (congrArg Prod.snd he)
  exact Prod.ext (Prod.ext (show (phase z r).1 = (phase w s).1 from congrArg Prod.fst he) hv) hr

theorem cone_volume {S : Set (State d)} (hS : MeasurableSet S) :
    entire d S = (d : ℝ≥0∞) * ambient d (cone S) := by
  have : IsFiniteMeasure (directions d) := by unfold directions; infer_instance
  rw [entire,ambient,Measure.prod_apply hS,Measure.prod_apply (cone_measurable hS),
    ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top d)]
  apply lintegral_congr
  intro x
  have hm : MeasurableSet (Prod.mk x ⁻¹' S) := hS.preimage measurable_prodMk_left
  have he : Prod.mk x ⁻¹' cone S =
      Ioo (0 : ℝ) 1 • (Subtype.val '' (Prod.mk x ⁻¹' S)) := by
    ext u
    constructor
    · rintro ⟨⟨⟨y,v⟩,r⟩,⟨hy,hr⟩,he⟩
      have hx : y = x := congrArg Prod.fst he
      subst y
      exact ⟨r,hr,_,⟨v,hy,rfl⟩,congrArg Prod.snd he⟩
    · rintro ⟨r,hr,_,⟨v,hv,rfl⟩,rfl⟩
      exact ⟨((x,v),r),⟨hv,hr⟩,rfl⟩
  rw [directions,Measure.toSphere_apply' _ hm,he]
  simp [V]

def coast (T : ℝ) (z : State d) : State d := (z.1 + T • z.2.val,z.2)

theorem coast_measure (T : ℝ) {S : Set (State d)} (hs : MeasurableSet S) :
    entire d (coast T ⁻¹' S) = entire d S := by
  have : IsFiniteMeasure (directions d) := by unfold directions; infer_instance
  have hc : Measurable (coast T : State d → State d) := by unfold coast; fun_prop
  rw [entire,Measure.prod_apply_symm (hc hs),Measure.prod_apply_symm hs]
  exact lintegral_congr fun v =>
    measure_preimage_add_right volume (T • v.val) ((fun x => (x,v)) ⁻¹' S)

theorem wall_null (hΩ : Domain Ω) : volume (frontier Ω) = 0 := by
  apply measure_mono_null _ (Variation.thin_null volume (frontier Ω))
  intro y hy
  have hd := (hΩ.2.2.2.2 y hy).differentiableAt (by simp)
  refine ⟨hy,sd Ω,_,hd.hasFDerivAt,fun _ h => sd_boundary h,?_⟩
  intro he
  have hn := normal_self hΩ hy
  rw [Variation.normal_eval,he] at hn
  simp at hn

theorem liouville_eq (Ω : Set (V d)) :
    liouville Ω = (entire d).restrict (Ω ×ˢ univ) := by
  have : IsFiniteMeasure (directions d) := by unfold directions; infer_instance
  rw [entire,← Measure.prod_restrict,Measure.restrict_univ]
  rfl

theorem closure_eq (hΩ : Domain Ω) {S : Set (State d)} (hs : MeasurableSet S) :
    entire d (S ∩ (closure Ω ×ˢ univ)) = liouville Ω S := by
  rw [liouville_eq,Measure.restrict_apply hs]
  apply measure_congr
  have hnull : entire d (frontier Ω ×ˢ (univ : Set (Dir d))) = 0 := by
    have : IsFiniteMeasure (directions d) := by unfold directions; infer_instance
    rw [entire,Measure.prod_prod,wall_null hΩ,zero_mul]
  have ha : ∀ᵐ z ∂entire d, z ∉ frontier Ω ×ˢ (univ : Set (Dir d)) :=
    ae_iff.mpr (by simpa only [not_not,Set.ofPred_mem_eq] using hnull)
  filter_upwards [ha] with z hz
  exact ⟨fun h => ⟨h.1,by
    refine ⟨?_,mem_univ _⟩
    by_contra hn
    exact hz ⟨⟨h.2.1,fun hi => hn (interior_subset hi)⟩,mem_univ _⟩⟩,
    fun h => ⟨h.1,subset_closure h.2.1,mem_univ _⟩⟩

end Impact
end Weyl
