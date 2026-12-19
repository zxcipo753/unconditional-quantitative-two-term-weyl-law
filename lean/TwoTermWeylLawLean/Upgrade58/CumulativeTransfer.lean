module
public import TwoTermWeylLawLean.Upgrade58.CumulativeMass
public import TwoTermWeylLawLean.Upgrade58.ZoneProjection
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet Real Asymptotics

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}


set_option maxHeartbeats 1500000 in
/-- Only a cumulative estimate on the natural wall traces is imposed.
The small shell follows from the interior and count laws or from
the weighted law. Both the projection gap and the rank gap are uniform
in the choice of ordering and the treatment of equal frequencies. -/
theorem Cumulative.transfer (hΩ : Domain Ω) (hD : MeasurableSet D)
    {hS : Realization Ω D (constantOp Ω 0) S} (hm : Cumulative hS)
    (hw : SmallShell hS)
    (hc : mixedRemainder Ω D S .closed =o[atTop] (fun t : ℝ => t^(d-1)))
    (ht : U.IsSymmetric) (hR : Realization Ω D U R) (c : Cut)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ r : ℝ in atTop, traceClose hS hR c r ε := by
  let η := ε/8
  have he : 0 < η := by unfold η; positivity
  have hs : BasisFor Ω D 0 S := (constantOp_iff hD 0).mp hS
  obtain ⟨B,hB,hb⟩ := hm.bounds hΩ hR c
  obtain ⟨t,ht',hn⟩ := hw.narrow hΩ hc c he
  obtain ⟨K,δ,hK,hδ,hk,hd⟩ := zone_constants (B := B) ‖U‖ he ht'
  obtain ⟨L,hL,hl⟩ := far_mass (T := constantOp Ω 0) (U := U) (S := S) (R := R)
    (D := D) hΩ
  obtain ⟨A,hA,ha⟩ := heat_size hR (hw.count_law hΩ ht hc hR .closed)
  let C := ‖U‖ * L * √(exp 1 * A) * √B
  have hC : 0 ≤ C := by unfold C; positivity
  have ho : Tendsto (fun r => 4*C*(1/log r)) atTop (𝓝 0) := by
    simpa only [one_div,mul_zero,Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp tendsto_log_atTop).const_mul (4*C)
  have hdif := (hw.count_difference hΩ ht hc hR c).sub
    (hw.count_difference hΩ (constantOp_symm _ _) hc hS c)
  have hgap := hdif.bound he
  filter_upwards [ha,hb,hn,hgap,ho.eventually (gt_mem_nhds he),eventually_ge_atTop (exp 1),
    hw K hK δ hδ,eventually_ge_atTop K] with r har hbr hnr hg hr' hr hsh hrk
  have hr₁ : 1 ≤ r := (one_le_exp zero_le_one).trans hr
  have hr₀ : 0 < r := zero_lt_one.trans_le hr₁
  change ‖(count R.μ c 1 r - count S.μ .closed 1 r) - (count S.μ c 1 r - count S.μ .closed 1 r)‖ ≤ _ at hg
  rw [sub_sub_sub_cancel_right] at hg
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (by positivity : 0 ≤ r^(d-1))] at hg
  obtain ⟨f,hf,h0,hz⟩ := three_zones hS c hr₀ t K
  let I := fun j => (hf j).toFinset
  have mem {i j : ℕ} (hi : i ∈ I j) : f i = j := (hf j).mem_toFinset.mp hi
  have out {j : ℕ} (hj : j ≠ 0) (i) (hi : i ∈ I j) : i ∉ below S c r := by
    rw [← h0]
    exact fun h => hj ((mem hi).symm.trans h)
  rw [show ε = 8*η by unfold η; ring]
  refine zone_projection hΩ hS hR c hr hC hr'.le f hf h0 hg ?_ ?_ ?_
  · exact (mid_count hS c hr₀ ht' (I 1) (out (by decide)) fun i hi =>
      (hz i).1 (mem hi)).trans hnr
  · intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl
    · have h (i) (hi : i ∈ I 2) := (hz i).2.1 (mem hi)
      refine zone_estimate hΩ hS hs hR c (I 2) hr₀ ht' (fun i hi => by linarith [(h i hi).1])
        hδ.le hB.le (hsh _ ?_) hbr.2 hd
      intro i hi
      have hn' : 0 < S.μ i := sqrt_pos.mp (by linarith [(h i hi).1])
      rw [← sq_sqrt hn'.le]
      exact ⟨pow_lt_pow_left₀ (by linarith [(h i hi).1]) (by linarith) (by decide),
        pow_le_pow_left₀ (by positivity) (by linarith [(h i hi).2]) _⟩
    · have h (i) (hi : i ∈ I 3) := (hz i).2.2.1 (mem hi)
      refine zone_estimate hΩ hS hs hR c (I 3) hr₀ hK (fun i hi => by linarith [(h i hi).1])
        hB.le hB.le (le_trans ?_ hbr.1) hbr.2 hk
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => sq_nonneg _)
      intro i hi
      exact (hS.finite .closed _).mem_toFinset.mpr (sqrt_le_iff.mp
        (show √(S.μ i) ≤ 2*r by linarith [(h i hi).2])).2
  · intro j
    let v := spanWidth r j
    have hv : r ≤ v := le_mul_of_one_le_left hr₀.le (one_le_pow₀ (by norm_num))
    have hh (i) (hi : i ∈ I (j+4)) : r + v ≤ √(S.μ i) ∧ √(S.μ i) ≤ r + 2*v := by
      obtain ⟨h₁,h₂⟩ := (hz i).2.2.2 j (mem hi)
      unfold v
      constructor <;> linarith
    have hcard := (heat_card hR c hr₀ har.1).trans
      ((mul_le_mul_of_nonneg_left har.2 (exp_pos _).le).trans_eq (mul_assoc _ _ _).symm)
    exact (hl hS hs hR c (I (j+4)) (fun i => √(S.μ i))
      (fun i hi => nonlow_square c r (out (by omega) i hi)) hr₁ hv
      (fun i hi => (hh i hi).1) (fun i hi => (hh i hi).2)).trans
      (far_scale hr₀ (hr₀.trans_le hv) (by positivity) (by positivity) hB.le hcard hbr.2)

end Weyl.Upgrade58.NonlocalRobinTraceNorm

