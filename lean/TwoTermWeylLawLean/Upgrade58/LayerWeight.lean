module
public import TwoTermWeylLawLean.Upgrade58.DiagonalMass
public import TwoTermWeylLawLean.UniformTube
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet Real Asymptotics

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

open Metric

open Collar

theorem all_layers (hΩ : Domain Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → (dx Ω).real (layer Ω t) ≤ C*t := by
  obtain ⟨a,B,M,h⟩ := uniform hΩ
  have ha := h.radius
  have := finite_dx hΩ.2.2.2.1
  refine ⟨M.toReal + (dx Ω).real univ/a,by positivity,fun t ht => ?_⟩
  rcases le_total t a with hl|hl
  · have he := ENNReal.toReal_mono (ENNReal.mul_ne_top h.finite ENNReal.ofReal_ne_top)
      (h.volume_le t ht hl)
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal ht] at he
    rw [measureReal_def,dx,Measure.restrict_apply (layer_measurable hΩ.2.2.1 t),
      inter_eq_left.mpr (show layer Ω t ⊆ Ω from fun _ hx => hx.1)]
    exact he.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) ht)
  refine (measureReal_mono (μ := dx Ω) (subset_univ _)).trans ?_
  rw [add_mul]
  refine le_add_of_nonneg_of_le (by positivity) ?_
  exact (le_of_eq (div_mul_cancel₀ _ ha.ne').symm).trans
    (mul_le_mul_of_nonneg_left hl (by positivity))

theorem layer_exp (hΩ : Domain Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r →
      (∫ x, exp (-r * sd Ω x) ∂dx Ω) ≤ C/r := by
  have := finite_dx hΩ.2.2.2.1
  obtain ⟨A,hA,h⟩ := all_layers hΩ
  let g := fun n : ℕ => (n:ℝ) ^ 1 * exp (-1)^n
  have gs : Summable g := summable_pow_mul_geometric_of_norm_lt_one 1 (by
    rw [Real.norm_of_nonneg (exp_pos _).le,exp_lt_one_iff]; norm_num)
  have gn (n) : 0 ≤ g n := by unfold g; positivity
  have gp : 0 ≤ ∑' n, g n := tsum_nonneg gn
  refine ⟨exp 1 * A * ∑' n, g n,by positivity,fun r hr => ?_⟩
  obtain ⟨B,hB⟩ := hΩ.2.2.2.1.isCompact_closure.exists_bound_of_continuousOn
    (continuous_const.mul (sd_cont Ω) : Continuous fun x => r * sd Ω x).continuousOn
  obtain ⟨N,hN⟩ := exists_nat_gt (B+1)
  let J := Finset.range N
  let p (n : ℕ) := (layer Ω (n/r)).indicator (fun _ => exp 1 * exp (-1)^n)
  have hi (n) : Integrable (p n) (dx Ω) :=
    (integrable_const _).indicator (layer_measurable hΩ.2.2.1 _)
  have hh : Integrable (fun x => exp (-r * sd Ω x)) (dx Ω) := by
    refine (integrable_const (1:ℝ)).mono
      ((continuous_const.mul (sd_cont Ω)).rexp.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with x hx
    rw [Real.norm_of_nonneg (exp_pos _).le,norm_one,exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
      ((sd_positive hΩ.2.2.1 (exterior_nonempty hΩ)).mpr hx).le
  refine le_trans (b := ∫ x, ∑ n ∈ J, p n x ∂dx Ω)
    (integral_mono_ae hh (integrable_finsetSum _ (fun n _ => hi n)) ?_) ?_
  · filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with x hx
    let n := ⌊r * sd Ω x⌋₊ + 1
    have hp : 0 ≤ r * sd Ω x := mul_nonneg hr.le
      ((sd_positive hΩ.2.2.1 (exterior_nonempty hΩ)).mpr hx).le
    have hn : (n:ℝ) ≤ r * sd Ω x + 1 := by
      rw [show n = ⌊r * sd Ω x⌋₊ + 1 from rfl,Nat.cast_succ]; exact add_le_add_left (Nat.floor_le hp) _
    have hx' := hB x (subset_closure hx)
    change ‖r * sd Ω x‖ ≤ B at hx'
    rw [Real.norm_of_nonneg hp] at hx'
    have hj : n ∈ J := Finset.mem_range.mpr (by exact_mod_cast (by linarith : (n:ℝ) < N))
    refine le_trans ?_ (Finset.single_le_sum (f := fun m => p m x)
      (fun m _ => Set.indicator_nonneg (fun _ _ => by positivity) _) hj)
    have hm : x ∈ layer Ω (n/r) := by
      refine ⟨hx,(le_div_iff₀ hr).mpr ?_⟩
      rw [mul_comm,show n = ⌊r * sd Ω x⌋₊ + 1 from rfl,Nat.cast_succ]
      exact (Nat.lt_floor_add_one _).le
    rw [show p n x = exp 1 * exp (-1)^n from indicator_of_mem hm _,← exp_natCast_mul,← exp_add,exp_le_exp]
    linarith
  rw [integral_finsetSum _ (fun n _ => hi n)]
  refine le_trans (b := exp 1*A*(∑ n ∈ J, g n)/r) ?_
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (gs.sum_le_tsum J (fun n _ => gn n)) (by positivity)) hr.le)
  rw [Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_le_sum fun n _ => ?_
  unfold p
  rw [integral_indicator (layer_measurable hΩ.2.2.1 _),setIntegral_const,smul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (h _ (by positivity : 0 ≤ (n:ℝ)/r))
    (by positivity : 0 ≤ exp 1 * exp (-1)^n)).trans_eq (by unfold g; ring)

end Weyl.Upgrade58.NonlocalRobinTraceNorm

