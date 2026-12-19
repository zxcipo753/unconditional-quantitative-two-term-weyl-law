module
public import TwoTermWeylLawLean.Upgrade58.LocalSubsequence
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet Real Asymptotics

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}


/-- A common subsequence for all rational translates of the frequency. -/
theorem common_shifts {hS : Realization Ω D T S} {hR : Realization Ω D U R}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in atTop, traceClose hS hR .closed r ε)
    {u : ℕ → ℝ} (hu : Tendsto u atTop atTop) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ᵐ x ∂dx Ω, ∀ q : ℚ,
      Tendsto (fun j => diagGap R S .closed (u (n j)+q) x) atTop (𝓝 0) := by
  obtain ⟨q,hq⟩ := exists_surjective_nat ℚ
  let f := fun i j => diagGap R S .closed (u j + q i)
  have hi (i j) : Integrable (f i j) (dx Ω) :=
    ((hR.integrable .closed _).sub (hS.integrable .closed _)).div_const _
  let g := fun k j x => ∑ i ∈ Finset.range k, ‖f i j x‖
  have hg (k j) : Integrable (g k j) (dx Ω) :=
    integrable_finsetSum _ fun i _ => (hi i j).norm
  have ht (k : ℕ) : Tendsto (fun j => ∫ x, g k j x ∂dx Ω) atTop (𝓝 0) := by
    have hh (i) : Tendsto (fun j => ∫ x, ‖f i j x‖ ∂dx Ω) atTop (𝓝 0) :=
      (gap_l1 h).comp (tendsto_atTop_add_const_right atTop (q i : ℝ) hu)
    have he := tendsto_finsetSum (Finset.range k) (fun i _ => hh i)
    simp only [Finset.sum_const_zero] at he
    exact he.congr fun j => (integral_finsetSum _ fun i _ => (hi i j).norm).symm
  have hh (k : ℕ) := eventually_atTop.mp ((ht k).eventually
    (gt_mem_nhds (by positivity : (0:ℝ) < (1/2:ℝ)^k)))
  choose b hb using hh
  let p := fun k => k + (Finset.range (k+1)).sup b
  have hp : StrictMono p := by
    intro i j hij
    exact Nat.add_lt_add_of_lt_of_le hij (Finset.sup_mono
      (Finset.range_mono (Nat.succ_le_succ hij.le)))
  have hn (k x) : 0 ≤ g k (p k) x := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hl : Tendsto (fun k => ∫ x, g k (p k) x ∂dx Ω) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => integral_nonneg (hn k)) (fun k => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    exact (hb k (p k) ((Finset.le_sup (f:=b) (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans
      (Nat.le_add_left _ _))).le
  have hm : TendstoInMeasure (dx Ω) (fun k => g k (p k)) atTop 0 := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p:=1) one_ne_zero
    have he := ENNReal.tendsto_ofReal hl
    rw [ENNReal.ofReal_zero] at he
    refine he.congr' (Eventually.of_forall fun k => ?_)
    dsimp only
    rw [sub_zero,eLpNorm_one_eq_lintegral_eNorm (hg _ _).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hg _ _)]
    simp only [Real.norm_of_nonneg (hn k _)]
  obtain ⟨m,hm',he⟩ := hm.exists_seq_tendsto_ae
  refine ⟨p ∘ m,hp.comp hm',?_⟩
  filter_upwards [he] with x hx
  intro t
  obtain ⟨i,rfl⟩ := hq t
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun j => norm_nonneg _) ?_ hx
  filter_upwards [hm'.tendsto_atTop.eventually (eventually_gt_atTop i)] with j hj
  exact Finset.single_le_sum (f:=fun l => ‖f l (p (m j)) x‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr hj)

end Weyl.Upgrade58.NonlocalRobinTraceNorm

