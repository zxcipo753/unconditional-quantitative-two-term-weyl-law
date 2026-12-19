module

public import TwoTermWeylLawLean.Upgrade58.VanishingTransfer

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet Real Asymptotics

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

/-- Abelian estimate for a positive spectral measure. The enumeration need
not be ordered, and the support may extend below zero. -/
theorem heat_growth (hS : Realization Ω D T S) {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i)
    {A : ℝ} (hA : 0 ≤ A)
    (hg : ∀ᶠ r : ℝ in atTop, ∑ i ∈ lowSet hS .closed r, w i ≤ A * r^d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℝ in atTop,
      Summable (fun i => heatTerm S (r^2)⁻¹ i * w i) ∧
      ∑' i, heatTerm S (r^2)⁻¹ i * w i ≤ C * r^d := by
  obtain ⟨m,hm⟩ := bddBelow_range_of_tendsto_atTop_atTop hS.2.2.2
  obtain ⟨R,hR⟩ := eventually_atTop.mp hg
  let g := fun n : ℕ => (n:ℝ)^d * exp (-1)^n
  have gn (n) : 0 ≤ g n := by unfold g; positivity
  have gs : Summable g := summable_pow_mul_geometric_of_norm_lt_one d (by
    rw [Real.norm_of_nonneg (exp_pos _).le,exp_lt_one_iff]; norm_num)
  have gp : 0 ≤ ∑' n, g n := tsum_nonneg gn
  refine ⟨exp 2 * A * ∑' n, g n,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop R,eventually_ge_atTop 1,eventually_ge_atTop (-m)]
    with r hr hr₁ hrm
  have hr' : 0 < r := by linarith
  let f := fun i => ⌊S.μ i / r^2⌋₊ + 1
  have hf (i) : S.μ i ≤ (f i * r)^2 ∧
      heatTerm S (r^2)⁻¹ i ≤ exp 2 * exp (-1)^(f i) := by
    have hu : S.μ i / r^2 < (f i : ℝ) := by
      unfold f; rw [Nat.cast_succ]; exact Nat.lt_floor_add_one _
    have hi : 1 ≤ (f i : ℝ) := by exact_mod_cast (by unfold f; omega : 1 ≤ f i)
    constructor
    · rw [mul_pow,← div_le_iff₀ (by positivity : 0 < r^2)]
      exact hu.le.trans (by nlinarith)
    rw [heatTerm,← exp_natCast_mul,← exp_add,exp_le_exp,neg_mul,← div_eq_inv_mul]
    unfold f
    rw [Nat.cast_succ]
    by_cases h : 0 ≤ S.μ i / r^2
    · linarith [Nat.floor_le h]
    · rw [Nat.floor_of_nonpos (le_of_not_ge h),Nat.cast_zero]
      have he : -1 ≤ S.μ i / r^2 := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [show m ≤ S.μ i from hm (mem_range_self i)]
      linarith
  have hb (I : Finset ℕ) : ∑ i ∈ I, heatTerm S (r^2)⁻¹ i * w i ≤
      exp 2 * A * (∑' n, g n) * r^d := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (gs.sum_le_tsum (I.image f) (fun n _ => gn n)) (by positivity : 0 ≤ exp 2 * A))
      (by positivity : 0 ≤ r^d))
    rw [← Finset.sum_fiberwise_of_maps_to (fun i => Finset.mem_image_of_mem f),
      Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_le_sum fun n hn => ?_
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hn
    have hj : 1 ≤ (f j : ℝ) := by exact_mod_cast (by unfold f; omega : 1 ≤ f j)
    have hs : I.filter (fun i => f i = f j) ⊆ lowSet hS .closed (f j * r) := by
      intro i hi
      rw [← (Finset.mem_filter.mp hi).2]
      exact (hS.finite .closed _).mem_toFinset.mpr (hf i).1
    have h := (Finset.sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => hw i)).trans
      (hR _ (hr.trans (le_mul_of_one_le_left hr'.le hj)))
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left h
      (by positivity : 0 ≤ exp 2 * exp (-1)^(f j))).trans_eq (by unfold g; rw [mul_pow]; ring))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
      ((hf i).2.trans_eq (by rw [(Finset.mem_filter.mp hi).2])) (hw i)
  exact ⟨summable_of_sum_le (fun i => mul_nonneg (exp_pos _).le (hw i)) hb,
    tsum_le_of_sum_le' (by positivity) hb⟩

theorem heat_size (hS : Realization Ω D T S)
    (hl : mixedRemainder Ω D S .closed =o[atTop] (fun r : ℝ => r^(d-1))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℝ in atTop,
      Summable (heatTerm S (r^2)⁻¹) ∧ ∑' i, heatTerm S (r^2)⁻¹ i ≤ C * r^d := by
  let a₀ := a d * vol Ω
  let b₀ := b d * ((area Ω).real (frontier Ω \ D) - (area Ω).real D)
  have hg : ∀ᶠ r : ℝ in atTop, ∑ _i ∈ lowSet hS .closed r, (1 : ℝ) ≤
      (|a₀| + |b₀| + 1) * r^d := by
    filter_upwards [hl.bound (by norm_num : (0:ℝ) < 1),eventually_ge_atTop 1] with r hr h
    have hp : 0 ≤ r := by linarith
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one,low_count hS]
    rw [Real.norm_eq_abs,Real.norm_of_nonneg (by positivity : 0 ≤ r^(d-1))] at hr
    have hh := (le_abs_self _).trans hr
    unfold mixedRemainder at hh
    have hb := (mul_le_mul_of_nonneg_right (le_abs_self b₀)
      (by positivity : 0 ≤ r^(d-1))).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ h (Nat.sub_le d 1)) (abs_nonneg _))
    have ha := mul_le_mul_of_nonneg_right (le_abs_self a₀) (by positivity : 0 ≤ r^d)
    unfold a₀ b₀ at *
    linarith [pow_le_pow_right₀ h (Nat.sub_le d 1)]
  simpa only [mul_one] using heat_growth hS (w := fun _ => 1)
    (fun _ => zero_le_one) (by positivity) hg

end Weyl.Upgrade58.NonlocalRobinTraceNorm
