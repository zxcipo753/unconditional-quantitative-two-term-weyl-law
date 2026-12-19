module

public import TwoTermWeylLawLean.Moving

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Variation

/-! Work on the graph of the whole itinerary. The relative neighborhoods
retain the selected roots of the successive wall equations. -/

abbrev Logbook (d : ℕ) := Phase d × (ℕ → Phase d) × (ℕ → ℝ)

variable {d : ℕ} {Ω : Set (V d)} {S : Set (Logbook d)} {x : Logbook d}
  {P U : Phase d → V d}

def site (x : Logbook d) (i : ℕ) := (x.2.1 i).1
def speedVec (x : Logbook d) (i : ℕ) := (x.2.1 i).2
def elapsed (x : Logbook d) (i : ℕ) := x.2.2 i

def crossing (Ω : Set (V d)) (x : Logbook d) (i : ℕ) : Prop :=
  site x (i+1) = site x i + elapsed x i • speedVec x i ∧
  site x (i+1) ∈ frontier Ω ∧
  ⟪speedVec x i,normal Ω (site x (i+1))⟫ ≠ 0 ∧
  speedVec x (i+1) = reflect (normal Ω (site x (i+1))) (speedVec x i)

def history (Ω : Set (V d)) (q : ℕ) (x : Logbook d) : Prop :=
  x.1.2 ≠ 0 ∧ site x 0 = x.1.1 ∧ speedVec x 0 = x.1.2 ∧
  (∀ i ≤ q, ‖speedVec x i‖ = ‖x.1.2‖) ∧ ∀ i < q, crossing Ω x i

theorem speed_variation (h : Full Prod.fst S x) (hu : ContDiffAt ℝ 1 U x.1)
    (hs : ∀ᶠ y in 𝓝[S] x, ‖U y.1‖ = ‖y.1.2‖) (a : Phase d) (ha : ⟪a.2,x.1.2⟫ = 0) :
    ⟪fderiv ℝ U x.1 a,U x.1⟫ = 0 := by
  have du := (hu.differentiableAt one_ne_zero).hasFDerivAt
  have dv : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ (V d) (V d)) x.1 :=
    hasFDerivAt_snd
  have he := h ((du.inner ℝ du).sub (dv.inner ℝ dv)) (by
    filter_upwards [hs] with y hy
    simp [hy])
  have hh := DFunLike.congr_fun he a
  change ⟪U x.1,fderiv ℝ U x.1 a⟫ + ⟪fderiv ℝ U x.1 a,U x.1⟫ -
    (⟪x.1.2,a.2⟫ + ⟪a.2,x.1.2⟫) = 0 at hh
  rw [real_inner_comm (fderiv ℝ U x.1 a),real_inner_comm a.2,ha] at hh
  linarith

theorem wall_variation (hΩ : Domain Ω) (hx : x ∈ S) (h : Full Prod.fst S x)
    (hp : ContDiffAt ℝ 1 P x.1)
    (hs : ∀ᶠ y in 𝓝[S] x, P y.1 ∈ frontier Ω) (a : Phase d) :
    ⟪normal Ω (P x.1),fderiv ℝ P x.1 a⟫ = 0 := by
  have hy := hs.self_of_nhdsWithin hx
  have hd := (hΩ.2.2.2.2 _ hy).differentiableAt (by simp)
  have he := h (hd.hasFDerivAt.comp x.1
    (hp.differentiableAt one_ne_zero).hasFDerivAt) (hs.mono fun _ hy => sd_boundary hy)
  rw [normal_eval,neg_eq_zero]
  exact DFunLike.congr_fun he a

theorem next_time (hΩ : Domain Ω) (hx : x ∈ S) {i : ℕ}
    (hp : ContDiffAt ℝ 1 P x.1) (hu : ContDiffAt ℝ 1 U x.1)
    (he : ∀ᶠ y in 𝓝[S] x, P y.1 = site y i ∧ U y.1 = speedVec y i)
    (hc : ∀ y ∈ S, crossing Ω y i) :
    ∃ l : Phase d → ℝ, ContDiffAt ℝ 1 l x.1 ∧
      ∀ᶠ y in 𝓝[S] x, (P + l • U) y.1 = site y (i+1) := by
  obtain ⟨hP,hU⟩ := he.self_of_nhdsWithin hx
  obtain ⟨heq,hy,ha,_⟩ := hc x hx
  have h₀ : P x.1 + elapsed x i • U x.1 = site x (i+1) := by rw [hP,hU,← heq]
  obtain ⟨l,hl,_,hr⟩ := implicit_hit (s := elapsed x i) hΩ hp hu
    (by rw [h₀]; exact hy) (by rw [h₀,hU]; exact ha)
  have ht : Continuous (fun y : Logbook d => (y.1,elapsed y i)) := by
    unfold elapsed
    fun_prop
  refine ⟨l,hl,?_⟩
  filter_upwards [he,self_mem_nhdsWithin,ht.continuousWithinAt.eventually hr] with y hpy hys hly
  have hc' := hc y hys
  have h₁ : P y.1 + elapsed y i • U y.1 = site y (i+1) := by
    rw [hpy.1,hpy.2,← hc'.1]
  have hv : l y.1 = elapsed y i := hly.mp (h₁.symm ▸ sd_boundary hc'.2.1)
  change P y.1 + l y.1 • U y.1 = _
  rw [hv,h₁]

theorem itinerary (hΩ : Domain Ω) (hx : x ∈ S) (h : Full Prod.fst S x)
    {q : ℕ} (hs : ∀ y ∈ S, history Ω q y) (i : ℕ) (hi : i ≤ q) :
    ∃ P U, Motion Ω x.1 P U ∧
      ∀ᶠ y in 𝓝[S] x, P y.1 = site y i ∧ U y.1 = speedVec y i := by
  induction i with
  | zero =>
    refine ⟨Prod.fst,Prod.snd,initial_motion _ _,?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact ⟨(hs y hy).2.1.symm,(hs y hy).2.2.1.symm⟩
  | succ i ih =>
    obtain ⟨P,U,hm,he⟩ := ih (by omega)
    have hc : ∀ y ∈ S, crossing Ω y i := fun y hy => (hs y hy).2.2.2.2 i hi
    obtain ⟨l,hl,hY⟩ := next_time hΩ hx hm.1 hm.2.1 he hc
    have hd := hm.move hl (speed_variation h hm.2.1 (by
      filter_upwards [he,self_mem_nhdsWithin] with y hp hy
      rw [hp.2,(hs y hy).2.2.2.1 i (by omega)]))
    have hw : ∀ᶠ y in 𝓝[S] x, (P + l • U) y.1 ∈ frontier Ω := by
      filter_upwards [hY,self_mem_nhdsWithin] with y hpy hy
      rw [hpy]
      exact (hc y hy).2.1
    refine ⟨_,_,hd.turn hΩ (hw.self_of_nhdsWithin hx) (wall_variation hΩ hx h hd.1 hw),?_⟩
    filter_upwards [he,hY,self_mem_nhdsWithin] with y hp hpy hy
    refine ⟨hpy,?_⟩
    rw [hpy,hp.2,← (hc y hy).2.2.2]

end Variation
end Weyl
