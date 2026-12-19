module
public import TwoTermWeylLawLean.Upgrade58.ThreeZones
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet Real Asymptotics

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}


def Cumulative (hS : Realization Ω D T S) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ r : ℝ in atTop, bandMass hS (lowSet hS .closed r) ≤ A*r^d

theorem Cumulative.bounds (hΩ : Domain Ω) {hS : Realization Ω D (constantOp Ω 0) S}
    (hm : Cumulative hS) (hR : Realization Ω D U R) (c : Cut) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ r : ℝ in atTop,
      bandMass hS (lowSet hS .closed (2*r)) ≤ B*r^d ∧
      bandMass hR (lowSet hR c r) ≤ B*r^d := by
  obtain ⟨A,hA,ha⟩ := hm
  refine ⟨4*(A*2^d)+1,by positivity,?_⟩
  have h : Tendsto (fun r : ℝ => 2*r) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [h.eventually ha,boundary_dilation hΩ hS hR,eventually_gt_atTop 0] with r hr hd hp
  rw [mul_pow,← mul_assoc] at hr
  constructor
  · exact hr.trans (mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ A*2^d by positivity])
      (by positivity))
  have hsub : lowSet hR c r ⊆ lowSet hR .closed r :=
    fun i hi => (hR.finite .closed r).mem_toFinset.mpr (in_low hR c _ hi)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => sq_nonneg _)).trans
    (hd.trans ((mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 4)).trans ?_))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

theorem SmallShell.narrow (hΩ : Domain Ω) {hS : Realization Ω D (constantOp Ω 0) S}
    (hw : SmallShell hS)
    (hc : mixedRemainder Ω D S .closed =o[atTop] (fun t : ℝ => t^(d-1)))
    (c : Cut) {η : ℝ} (he : 0 < η) :
    ∃ t : ℝ, 0 < t ∧ ∀ᶠ r : ℝ in atTop,
      count S.μ .closed 1 (r+t) - count S.μ c 1 r ≤ η*r^(d-1) := by
  let A := a d * vol Ω * d
  let t := η/(2*(|A|+1))
  have ht : 0 < t := by unfold t; positivity
  have ha : a d * vol Ω * (d*t) < η/2 := by
    have hh : (|A|+1)*t = η/2 := by unfold t; field_simp
    rw [← mul_assoc,← hh]
    exact mul_lt_mul_of_pos_right (show A < |A|+1 by linarith [le_abs_self A]) ht
  have hd : 1 ≤ d := le_trans (by decide) hΩ.1
  have h := hw.count_difference hΩ (constantOp_symm _ _) hc hS c
  refine ⟨t,ht,?_⟩
  filter_upwards [h.bound (half_pos he),eventually_gt_atTop 0,
    ((twoTerms.counting hc).translate hd t).eventually (gt_mem_nhds ha)] with r hr hp hu
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ r^(d-1)),Real.norm_eq_abs,abs_le] at hr
  linarith [(div_lt_iff₀ (by positivity : 0 < r^(d-1))).mp hu,hr.1]

theorem zone_constants (N : ℝ) {η B t : ℝ} (he : 0 < η) (ht : 0 < t) :
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧ N*√B*√B ≤ η*(2*K) ∧ N*√δ*√B ≤ η*(2*t) := by
  have h : Tendsto (fun x : ℝ => N * √x * √B) (𝓝[>] 0) (𝓝 0) := by
    have hf : Continuous (fun x : ℝ => N * √x * √B) := by fun_prop
    simpa using hf.continuousAt.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  obtain ⟨δ,hδ,hδ'⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and
    (h.eventually (gt_mem_nhds (show 0 < η*(2*t) by positivity)))).exists
  obtain ⟨K,hK,hK'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (eventually_gt_atTop (N*√B*√B/η))).exists
  exact ⟨K,δ,hK,hδ,by nlinarith [(div_lt_iff₀ he).mp hK'],hδ'.le⟩

end Weyl.Upgrade58.NonlocalRobinTraceNorm

