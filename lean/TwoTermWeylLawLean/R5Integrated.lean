module
public import TwoTermWeylLawLean.R5Fubini

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Windows
open Upgrade58.NonlocalRobinTraceNorm
variable {d : ℕ} {N : ℝ → ℝ} {A B : ℝ}
variable {Ω D : Set (V d)} {σ : V d → ℝ} {S R : Spectrum d}

variable {τ : V d → ℝ} {T U : Operator Ω}

theorem span_mass (hΩ : Domain Ω) (hs : BasisFor Ω D σ S) (hr : BasisFor Ω D τ R)
    {hS : Realization Ω D T S} {hR : Realization Ω D U R} {n : ℕ} (hn : 2 ≤ n)
    {δ : ℝ} (hd : 0 ≤ δ)
    (h : ∀ s ∈ Icc (-1:ℝ) 2, traceClose hS hR .closed (n+s) δ) :
    (∫ x, spanGap R S n x ∂dx Ω) ≤ 3 * (δ*2^(d-1)) := by
  have := Dirichlet.finite_dx hΩ.2.2.2.1
  let f := fun (x : V d) (s : ℝ) => discrepancy d (sectionDiag R x) (sectionDiag S x) n s
  have hi : Integrable (Function.uncurry f) ((dx Ω).prod offsetMeasure) :=
    span_gap_integrable hΩ hs hr n
  change (∫ x, ∫ s, f x s ∂offsetMeasure ∂dx Ω) ≤ _
  rw [integral_integral_swap hi]
  have hc : (∫ _ : ℝ, δ*2^(d-1) ∂offsetMeasure) = 3 * (δ*2^(d-1)) := by
    rw [offsetMeasure,setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le (by norm_num)]
    ring
  rw [← hc]
  refine integral_mono_ae hi.integral_prod_right (integrable_const _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs'
  have hp : (2:ℝ) ≤ n := by exact_mod_cast hn
  have ht : 0 < (n:ℝ)+s := by linarith [hs'.1]
  simp only [f,discrepancy,sectionDiag,integral_div]
  rw [div_le_iff₀ (pow_pos (by linarith : 0 < (n:ℝ)) _),mul_assoc,← mul_pow]
  exact ((h s hs').l1 ht.le hd).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ht.le (by linarith [hs'.2]) _) hd)

theorem span_nonneg (R S : Spectrum d) (n : ℕ) (x : V d) : 0 ≤ spanGap R S n x :=
  integral_nonneg fun _ => div_nonneg (abs_nonneg _) (by positivity)

theorem span_l1 (hΩ : Domain Ω) (hs : BasisFor Ω D σ S) (hr : BasisFor Ω D τ R)
    {hS : Realization Ω D T S} {hR : Realization Ω D U R}
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ t : ℝ in atTop, traceClose hS hR .closed t δ) :
    Tendsto (fun n => ∫ x, ‖spanGap R S n x‖ ∂dx Ω) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let δ := ε/(6*2^(d-1))
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨M,hM⟩ := eventually_atTop.mp (h δ hd)
  filter_upwards [eventually_ge_atTop 2,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (M+1))] with n hn hn'
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simp_rw [Real.norm_of_nonneg (span_nonneg _ _ _ _)]
  have hh : 3 * (δ*2^(d-1)) = ε/2 := by unfold δ; field_simp; norm_num
  exact (span_mass hΩ hs hr hn hd.le (fun s h' => hM _ (by linarith [h'.1]))).trans_lt
    (hh.trans_lt (half_lt_self he))

theorem span_entry (hΩ : Domain Ω) (hs : BasisFor Ω D σ S) (hr : BasisFor Ω D τ R)
    (n : ℕ) {ε : ℝ} (he : 0 ≤ ε) :
    ε * (dx Ω).real (entry (spanGap R S) ε n) ≤ ∫ x, ‖spanGap R S (n+1) x‖ ∂dx Ω := by
  have := Dirichlet.finite_dx hΩ.2.2.2.1
  have hi : Integrable (spanGap R S (n+1)) (dx Ω) :=
    (span_gap_integrable hΩ hs hr _).integral_prod_left
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) he)
    (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hi.norm ε)
  intro x hx
  exact (hx.2.le.trans_eq (Real.norm_eq_abs _).symm)


end Weyl.Windows
