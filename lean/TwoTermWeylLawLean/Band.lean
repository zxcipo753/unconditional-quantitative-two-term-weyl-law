module

public import TwoTermWeylLawLean.StampCharts

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Impact

variable {d : ℕ} {Ω : Set (V d)} {n m : ℕ} {U : Set (Cylinder d)}
  {e : V d} {l : V d → ℝ}

def stampOf (p : Entry d) : Cylinder d := (p.1.2,p.2)
def code (e : V d) : Entry d → Phase d := encode e ∘ stampOf

theorem stampOf_cont (d : ℕ) : Continuous (stampOf (d := d)) := by
  unfold stampOf
  fun_prop

theorem code_cont (e : V d) : Continuous (code e) :=
  (encode_cont e).comp (stampOf_cont _)

def band (Ω : Set (V d)) (n : ℕ) (U : Set (Cylinder d)) : Set (Entry d) :=
  bundle Ω n univ ∩ stampOf ⁻¹' U

theorem band_measurable (ho : IsOpen Ω) (n : ℕ) (hU : MeasurableSet U) :
    MeasurableSet (band Ω n U) :=
  (bundle_measurable ho _ MeasurableSet.univ).inter ((stampOf_cont d).measurable hU)

theorem code_recovers (ho : IsOpen Ω) (hu : U ⊆ chartSet e l)
    {p q : Entry d} (hp : p ∈ band Ω n U) (hq : q ∈ band Ω m U)
    (he : code e p = code e q) : n = m ∧ p = q := by
  have h : stampOf p = stampOf q := encode_inj e l (hu hp.2) (hu hq.2) he
  have hb : p.1.2 = q.1.2 := congrArg Prod.fst h
  exact recover_entry ho hp.1 hq.1 (congrArg (fun b => b.1.2) hb)
    (congrArg (fun b => b.1.1) hb) (congrArg Prod.snd hb) (show (stampOf p).2 = (stampOf q).2 from congrArg Prod.snd h)

theorem code_injective (ho : IsOpen Ω) (hu : U ⊆ chartSet e l) (n : ℕ) :
    InjOn (code e) (band Ω n U) := fun _ hp _ hq he => (code_recovers ho hu hp hq he).2

theorem code_disjoint (ho : IsOpen Ω) (hu : U ⊆ chartSet e l) :
    Pairwise (Function.onFun Disjoint (fun n => code e '' band Ω n U)) := by
  intro m n hmn
  apply disjoint_left.mpr
  rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,he⟩
  exact hmn (code_recovers ho hu hp hq he.symm).1

theorem band_volume (hΩ : Domain Ω) (hm : MeasurableSet U) (hu : U ⊆ chartSet e l)
    {C : ℝ} (hb : ∀ c ∈ U, DifferentiableAt ℝ (decode e l) (encode e c) ∧
      |(fderiv ℝ (decode e l) (encode e c)).det| ≤ C) (n : ℕ) :
    ambient d (source '' band Ω n U) ≤ ENNReal.ofReal C * ambient d (code e '' band Ω n U) := by
  have : PolishSpace (Dir d) := isClosed_sphere.polishSpace
  have hj := code_injective hΩ.2.2.1 hu n
  have hs := band_measurable hΩ.2.2.1 n hm
  apply local_image_le_mul _ _ hs (code_cont e) hj
  intro x hx
  obtain ⟨V,hV,_,hVi⟩ := terminal_local hΩ hx.1
  have hsub : band Ω n U ⊆ bundle Ω n univ := inter_subset_left
  refine ⟨V ∩ band Ω n U,inter_mem (nhdsWithin_mono x hsub hV) self_mem_nhdsWithin,?_⟩
  intro D hd hdM
  have hD : D ⊆ band Ω n U := hd.trans inter_subset_right
  refine (bundle_volume hΩ hdM (hD.trans hsub) (hVi.mono (hd.trans inter_subset_left))).trans ?_
  have he : terminal '' D = decode e l '' (code e '' D) := by
    rw [image_image]
    exact Set.EqOn.image_eq (fun _ hy => (decode_free (hu (hD hy).2)).symm)
  rw [he]
  apply area_le (hdM.image_of_continuousOn_injOn (code_cont e).continuousOn (hj.mono hD))
  rintro _ ⟨p,hp,rfl⟩
  have h := hb (stampOf p) (hD hp).2
  exact ⟨h.1,ENNReal.ofReal_le_ofReal h.2⟩

end Impact
end Weyl
