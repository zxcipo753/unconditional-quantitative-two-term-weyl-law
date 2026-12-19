module

public import TwoTermWeylLawLean.LineCharts
public import TwoTermWeylLawLean.Itinerary

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Variation

open Impact

variable {d : ℕ} {Ω : Set (V d)} {p : Phase d} {s : ℝ}

theorem smooth_normal (hΩ : Domain Ω) {y : V d} (hy : y ∈ frontier Ω) :
    ContDiffAt ℝ ∞ (normal Ω) y := by
  let T : StrongDual ℝ (V d) →L[ℝ] V d :=
    (InnerProductSpace.toDual ℝ (V d)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (sd Ω)) y :=
    (hΩ.2.2.2.2 y hy).fderiv_right (by simp)
  exact (T.contDiff.contDiffAt.comp y hd).neg

/-- A branch is specified by its root at the reference point. -/
def Root (Ω : Set (V d)) (p : Phase d) (s : ℝ) (l : Phase d → ℝ) : Prop :=
  ContDiffAt ℝ ∞ l p ∧ l p = s ∧ ∀ᶠ a : Phase d × ℝ in 𝓝 (p,s),
    sd Ω (a.1.1 + a.2 • a.1.2) = 0 ↔ l a.1 = a.2

theorem root_exists (hΩ : Domain Ω) (hm : meets Ω p s) : ∃ l, Root Ω p s l := by
  let f := fun a : Phase d × ℝ => sd Ω (a.1.1 + a.2 • a.1.2)
  have hd := hΩ.2.2.2.2 _ hm.1
  have hf : ContDiffAt ℝ ∞ f (p,s) :=
    hd.comp (p,s) ((contDiffAt_fst.fst).add (contDiffAt_snd.smul contDiffAt_fst.snd))
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have h₁ : HasFDerivAt (fun t : ℝ => p.1 + t • p.2)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight p.2) s :=
    ((hasFDerivAt_id s).smul_const p.2).const_add p.1
  have h₂ := (hd.differentiableAt hn).hasFDerivAt.comp s h₁
  have he := ((hf.differentiableAt hn).hasFDerivAt.comp s
    (hasFDerivAt_prodMk_right p s)).unique h₂
  have hi : (fderiv ℝ f (p,s) ∘L ContinuousLinearMap.inr ℝ (Phase d) ℝ).IsInvertible := by
    apply scalar_invertible
    rw [he]
    have ha := hm.2
    rw [real_inner_comm,normal_eval,neg_ne_zero] at ha
    simpa using ha
  refine ⟨hf.implicitFunction hn hi,hf.contDiffAt_implicitFunction hn hi,
    hf.implicitFunction_apply_self hn hi,?_⟩
  have hz : f (p,s) = 0 := sd_boundary hm.1
  filter_upwards [hf.eventually_apply_eq_iff_implicitFunction hn hi] with z hz'
  rw [hz] at hz'
  exact hz'

def rootTime (Ω : Set (V d)) (p : Phase d) (s : ℝ) : Phase d → ℝ := by
  classical
  exact if h : ∃ l, Root Ω p s l then h.choose else 0

theorem root_spec (hΩ : Domain Ω) (hm : meets Ω p s) :
    Root Ω p s (rootTime Ω p s) := by
  have h := root_exists hΩ hm
  rw [rootTime,dite_eq_left h]
  exact h.choose_spec

theorem Root.same_germ {l k : Phase d → ℝ} (h : Root Ω p s l) (g : Root Ω p s k) :
    l =ᶠ[𝓝 p] k := by
  have ht : Tendsto (fun z => (z,k z)) (𝓝 p) (𝓝 (p,s)) := by
    rw [← g.2.1]
    exact continuousAt_id.prodMk_nhds g.1.continuousAt
  filter_upwards [ht.eventually h.2.2,ht.eventually g.2.2] with z hl hk
  exact hl.mp (hk.mpr rfl)

def impactMap (Ω : Set (V d)) (p : Phase d) (s : ℝ) (z : Phase d) : Phase d :=
  (point (rootTime Ω p s) z,spin Ω (rootTime Ω p s) z)

theorem impact_smooth (hΩ : Domain Ω) (hm : meets Ω p s) :
    ContDiffAt ℝ ∞ (impactMap Ω p s) p := by
  have h := root_spec hΩ hm
  let l := rootTime Ω p s
  have hY : ContDiffAt ℝ ∞ (point l) p := contDiffAt_fst.add (h.1.smul contDiffAt_snd)
  have hy : point l p ∈ frontier Ω := by rw [point,show l p = s from h.2.1]; exact hm.1
  have hN := (smooth_normal hΩ hy).comp p hY
  exact hY.prodMk (contDiffAt_snd.sub ((contDiffAt_const.mul
    (contDiffAt_snd.inner ℝ hN)).smul hN))

end Variation
end Weyl
