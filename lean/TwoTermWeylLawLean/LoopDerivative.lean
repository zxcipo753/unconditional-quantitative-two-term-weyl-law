module

public import TwoTermWeylLawLean.Itinerary

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Variation

variable {d : ℕ} {Ω : Set (V d)} {q : ℕ} {S : Set (Logbook d)} {x : Logbook d}

def closedPath (Ω : Set (V d)) (q : ℕ) (x : Logbook d) : Prop :=
  history Ω q x ∧ ∃ s : ℝ, site x q + s • speedVec x q = x.1.1

theorem last_time {P U : Phase d → V d} (hx : x ∈ S)
    (hs : ∀ y ∈ S, closedPath Ω q y)
    (hm : Motion Ω x.1 P U)
    (he : ∀ᶠ y in 𝓝[S] x, P y.1 = site y q ∧ U y.1 = speedVec y q) :
    ∃ l : Phase d → ℝ, ContDiffAt ℝ 1 l x.1 ∧
      ∀ᶠ y in 𝓝[S] x, (P + l • U) y.1 = y.1.1 := by
  let l := fun z : Phase d => ⟪z.1 - P z,U z⟫ / ⟪U z,U z⟫
  have hn (y : Logbook d) (hy : y ∈ S) (hv : U y.1 = speedVec y q) :
      ⟪U y.1,U y.1⟫ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq,hv,(hs y hy).1.2.2.2.1 q le_rfl]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (hs y hy).1.1)
  have hu := hm.2.1
  refine ⟨l, ((contDiffAt_fst.sub hm.1).inner ℝ hu).div (hu.inner ℝ hu)
    (hn x hx (he.self_of_nhdsWithin hx).2),?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with y hpy hy
  obtain ⟨t,ht⟩ := (hs y hy).2
  rw [← hpy.1,← hpy.2] at ht
  have hl : l y.1 = t := by
    change ⟪y.1.1 - P y.1,U y.1⟫ / ⟪U y.1,U y.1⟫ = t
    rw [← ht,add_sub_cancel_left,real_inner_smul_left,mul_div_cancel_right₀ _ (hn y hy hpy.2)]
  change P y.1 + l y.1 • U y.1 = _
  rw [hl,ht]

theorem horizontal {Y U : Phase d → V d} (hΩ : Domain Ω)
    (hm : Motion Ω x.1 Y U) (h : Full Prod.fst S x)
    (he : ∀ᶠ y in 𝓝[S] x, Y y.1 = y.1.1)
    (w : V d) (hw : ⟪w,x.1.2⟫ = 0) : fderiv ℝ U x.1 (0,w) = w := by
  have dy := (hm.1.differentiableAt one_ne_zero).hasFDerivAt
  have df : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ (V d) (V d)) x.1 :=
    hasFDerivAt_fst
  have hy := sub_eq_zero.mp (h.vector (dy.sub df) (he.mono fun _ ha => sub_eq_zero.mpr ha))
  let v := fderiv ℝ U x.1 (0,w) - w
  have hp := (hm.2.2 (0,w) (v,0) hw (inner_zero_left _)).preserve hΩ
  change ⟪fderiv ℝ U x.1 (0,w),fderiv ℝ Y x.1 (v,0)⟫ -
    ⟪fderiv ℝ U x.1 (v,0),fderiv ℝ Y x.1 (0,w)⟫ = ⟪w,v⟫ - ⟪(0 : V d),0⟫ at hp
  rw [hy] at hp
  change ⟪fderiv ℝ U x.1 (0,w),v⟫ - ⟪fderiv ℝ U x.1 (v,0),0⟫ =
    ⟪w,v⟫ - ⟪(0 : V d),0⟫ at hp
  simp only [inner_zero_right,sub_zero] at hp
  apply sub_eq_zero.mp
  change v = 0
  suffices ⟪v,v⟫ = 0 from inner_self_eq_zero.mp this
  change ⟪fderiv ℝ U x.1 (0,w) - w,v⟫ = 0
  rw [inner_sub_left,hp,sub_self]

/-- Projecting out the last time gives both the tangential derivative
of the final velocity and the orthogonality it must satisfy. -/
theorem final_velocity (hΩ : Domain Ω) (hx : x ∈ S)
    (h : Full Prod.fst S x) (hs : ∀ y ∈ S, closedPath Ω q y) :
    ∃ U : Phase d → V d, ContDiffAt ℝ 1 U x.1 ∧
      (∀ᶠ y in 𝓝[S] x, U y.1 = speedVec y q) ∧
      ∀ w : V d, ⟪w,x.1.2⟫ = 0 → fderiv ℝ U x.1 (0,w) = w ∧ ⟪w,speedVec x q⟫ = 0 := by
  obtain ⟨P,U,hm,he⟩ := itinerary hΩ hx h (q := q) (fun y hy => (hs y hy).1) q le_rfl
  obtain ⟨l,hl,hY⟩ := last_time hx hs hm he
  have hu := speed_variation h hm.2.1 (by
    filter_upwards [he,self_mem_nhdsWithin] with y hpy hy
    rw [hpy.2,(hs y hy).1.2.2.2.1 q le_rfl])
  refine ⟨U,hm.2.1,he.mono fun _ hp => hp.2,?_⟩
  intro w hw
  have hid := horizontal hΩ (hm.move hl hu) h hY w hw
  have hn := hu (0,w) hw
  rw [hid,(he.self_of_nhdsWithin hx).2] at hn
  exact ⟨hid,hn⟩

end Variation
end Weyl
