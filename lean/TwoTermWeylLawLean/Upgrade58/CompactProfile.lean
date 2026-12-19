module
public import TwoTermWeylLawLean.Upgrade58.LocalProfile
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet Real Asymptotics

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}


def fluctuation (R : Spectrum d) (x : V d) (r : ℝ) (c : Cut) (s : ℝ) :=
  (diagonal R c (r+s) x - a d*r^d)/r^(d-1)

theorem compact_profile (hR : Realization Ω D U R) {x : V d} {u : ℕ → ℝ}
    (hu : Tendsto u atTop atTop)
    (h : ∀ s : ℝ, Tendsto (fun j => fluctuation R x (u j) .closed s) atTop
      (𝓝 (a d*(d*s)))) {K : Set ℝ} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ s ∈ K, ∀ c, |fluctuation R x (u j) c s - a d*(d*s)| < ε := by
  let L := fun s : ℝ => a d*(d*s)
  let P := fun E : Set ℝ => ∀ᶠ j in atTop, ∀ s ∈ E, ∀ c,
    |fluctuation R x (u j) c s - L s| < ε
  refine hK.induction_on (p:=P) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun _ _ ht => (notMem_empty _ ht).elim
  · exact fun _ _ hsub he => he.mono fun _ hj s hs => hj s (hsub hs)
  · intro E F hE hF
    exact (hE.and hF).mono fun _ hj s hs => hs.elim (hj.1 s) (hj.2 s)
  intro y _
  have hc : Continuous L := by unfold L; fun_prop
  obtain ⟨δ,hδ,hδ'⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x:=y))
    (ε/3) (by positivity)
  let p := y - δ/2
  let q := y + δ/2
  have hb (s : ℝ) (hs : s ∈ Icc p q) : |L s - L y| < ε/3 := by
    rw [← Real.dist_eq]
    apply hδ'
    rw [Real.dist_eq,abs_lt]
    unfold p q at hs
    constructor <;> linarith [hs.1,hs.2]
  have hp : p < y := by unfold p; linarith
  have hq : y < q := by unfold q; linarith
  have hp' := abs_lt.mp (hb p (left_mem_Icc.mpr (hp.trans hq).le))
  have hq' := abs_lt.mp (hb q (right_mem_Icc.mpr (hp.trans hq).le))
  refine ⟨Ioo p q,mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hp hq),?_⟩
  filter_upwards [(h p).eventually (lt_mem_nhds
      (show L y - 2*(ε/3) < L p by linarith [hp'.1])),
    (h q).eventually (gt_mem_nhds (show L q < L y + 2*(ε/3) by linarith [hq'.2])),
    hu.eventually (eventually_gt_atTop (-p)),hu.eventually (eventually_gt_atTop 0)]
    with j hj hj' h₁ h₂
  intro s hs c
  have he := abs_lt.mp (hb s (Ioo_subset_Icc_self hs))
  have h₃ : fluctuation R x (u j) .closed p ≤ fluctuation R x (u j) c s :=
    div_le_div_of_nonneg_right (sub_le_sub (hR.ordered x .closed c (u j+p) (u j+s) (by linarith)
      (by linarith [hs.1])) le_rfl) (by positivity)
  have h₄ : fluctuation R x (u j) c s ≤ fluctuation R x (u j) .closed q :=
    div_le_div_of_nonneg_right (sub_le_sub (hR.ordered x c .closed (u j+s) (u j+q) (by linarith [hs.1])
      (by linarith [hs.2])) le_rfl) (by positivity)
  exact abs_lt.mpr ⟨by linarith [he.2],by linarith [he.1]⟩

end Weyl.Upgrade58.NonlocalRobinTraceNorm

