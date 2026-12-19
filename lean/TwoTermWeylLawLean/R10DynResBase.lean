module

public import TwoTermWeylLawLean.R10DynTauber
public import TwoTermWeylLawLean.R10GaussDiv

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric BigOperators
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate RealInnerProductSpace

namespace Weyl.Dyn

open Dirichlet Boundary GaussDiv Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d}

/-! ## Section 0: Small calculus helpers -/

private theorem contDiff_deriv_infty {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → F} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (deriv g) := by
  have heq : deriv g = fun x => fderiv ℝ g x 1 := funext fun _ => rfl
  rw [heq]
  exact (hg.fderiv_right (by simp)).clm_apply contDiff_const

private theorem contDiff_iteratedDeriv_infty {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → F} (hg : ContDiff ℝ ∞ g) (r : ℕ) : ContDiff ℝ ∞ (iteratedDeriv r g) := by
  induction r with
  | zero => simpa [iteratedDeriv_zero] using hg
  | succ r ih => rw [iteratedDeriv_succ]; exact contDiff_deriv_infty ih

private theorem continuous_finset_sum' {α ι F : Type*} [TopologicalSpace α]
    [AddCommMonoid F] [TopologicalSpace F] [ContinuousAdd F]
    (s : Finset ι) (f : ι → α → F) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-! ## Section 1: Boundary partitions, Green identity, and spectral growth -/

/-- Homogeneous mixed boundary condition on a clopen boundary partition `D ⊆ frontier Ω`:
Dirichlet (`f = 0`) on `D` and Neumann (`∂_ν f = 0`) on `frontier Ω \ D`. -/
def PartitionBC (Ω D : Set (V d)) (f : Func d) : Prop :=
  (∀ y ∈ D, f y = 0) ∧ (∀ y ∈ frontier Ω \ D, fderiv ℝ f y (normal Ω y) = 0)

theorem partition_wall (Ω : Set (V d)) (w : Wall) : Partition Ω (w.D Ω) := by
  cases w with
  | dirichlet =>
    refine ⟨Subset.rfl, isClosed_frontier, ?_⟩
    simp [Wall.D]
  | neumann =>
    refine ⟨empty_subset _, isClosed_empty, ?_⟩
    simpa [Wall.D] using isClosed_frontier (s := Ω)

theorem partitionBC_of_wallBC {w : Wall} {f : Func d} (h : WallBC Ω w f) :
    PartitionBC Ω (w.D Ω) f := by
  cases w with
  | dirichlet =>
    exact ⟨h, fun y hy => False.elim (hy.2 hy.1)⟩
  | neumann =>
    exact ⟨fun _ hy => False.elim hy, fun y hy => h y hy.1⟩

/-- Disjoint compact boundary components `D` and `frontier Ω \ D` are separated by a positive distance. -/
theorem partition_sep (hΩ : Domain Ω) (hD : Partition Ω D) :
    ∃ d_sep : ℝ, 0 < d_sep ∧ ∀ x ∈ D, ∀ y ∈ frontier Ω \ D, d_sep ≤ ‖x - y‖ := by
  have hfr_comp : IsCompact (frontier Ω) :=
    hΩ.2.2.2.1.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hD_comp : IsCompact D := hfr_comp.of_isClosed_subset hD.2.1 hD.1
  have hN_comp : IsCompact (frontier Ω \ D) := hfr_comp.of_isClosed_subset hD.2.2 sdiff_subset
  by_cases hne : (D ×ˢ (frontier Ω \ D)).Nonempty
  · have hprod_comp : IsCompact (D ×ˢ (frontier Ω \ D)) := hD_comp.prod hN_comp
    have hcont : ContinuousOn (fun p : V d × V d => dist p.1 p.2) (D ×ˢ (frontier Ω \ D)) :=
      continuous_dist.continuousOn
    obtain ⟨p₀, hp₀, hmin⟩ := hprod_comp.exists_isMinOn hne hcont
    have hne_pt : p₀.1 ≠ p₀.2 := by
      intro heq
      have h1 : p₀.1 ∈ D := hp₀.1
      have h2 : p₀.2 ∉ D := hp₀.2.2
      rw [heq] at h1
      exact h2 h1
    have hpos : 0 < dist p₀.1 p₀.2 := dist_pos.mpr hne_pt
    refine ⟨dist p₀.1 p₀.2, hpos, fun x hx y hy => ?_⟩
    rw [← dist_eq_norm]
    exact isMinOn_iff.mp hmin (x, y) ⟨hx, hy⟩
  · refine ⟨1, zero_lt_one, fun x hx y hy => ?_⟩
    exfalso
    exact hne ⟨(x, y), ⟨hx, hy⟩⟩

/-- Every eigenvalue of a zero-Robin (`σ = 0`) mixed Dirichlet/Neumann realization is nonnegative. -/
theorem eigenvalue_nonneg_partition (hS : BasisFor Ω D 0 S) (j : ℕ) :
    0 ≤ S.μ j := by
  have hmode := (hS.1 j).2.2 (S.φ j) (hS.1 j).1
  simp only [Pi.zero_apply, Complex.ofReal_zero, zero_mul, integral_zero, add_zero] at hmode
  have hnorm : pair Ω (S.φ j).f (S.φ j).f = 1 := by
    simpa using hS.2.1 j j
  rw [hnorm, mul_one] at hmode
  have hre := congrArg Complex.re hmode
  rw [Complex.ofReal_re, Complex.re_sum] at hre
  rw [← hre]
  refine Finset.sum_nonneg fun i _ => ?_
  have hint : Integrable (fun x => (S.φ j).g i x * conj ((S.φ j).g i x)) (dx Ω) :=
    ((hS.1 j).1.1.2.2 i).1.integrable_mul ((hS.1 j).1.1.2.2 i).1.star
  unfold pair
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint]
  refine integral_nonneg fun x => ?_
  rw [Complex.reCLM_apply, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  positivity

/-- Global polynomial eigenvalue growth for any boundary partition `Partition Ω D`. -/
theorem count_growth_partition (hΩ : Domain Ω) (hD : Partition Ω D) (hS : BasisFor Ω D 0 S) :
    ∃ B : ℝ, 0 < B ∧ ∀ r : ℝ, 0 ≤ r → count S.μ .closed 1 r ≤ B * (1 + r) ^ d := by
  have hD_meas : MeasurableSet D := hD.2.1.measurableSet
  have hreal : Realization Ω D (constantOp Ω 0) S := by
    refine (multiplier_iff hD_meas (σ := 0) ?_).mpr hS
    intro x
    have h0 : constantOp Ω (0 : ℝ) x = 0 := by unfold constantOp; simp
    rw [h0]
    exact (Lp.coeFn_zero _ _ _).trans (Eventually.of_forall fun _ => by simp)
  obtain ⟨B₀, hB₀, hev⟩ := count_growth hΩ hD_meas (constantOp_symm Ω 0) hreal
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hev
  let R₁ : ℝ := max R₀ 1
  let B : ℝ := B₀ + count S.μ .closed 1 R₁ + 1
  have hB : 0 < B := by
    have hc0 : 0 ≤ (count S.μ .closed 1 R₁ : ℝ) := Nat.cast_nonneg _
    dsimp only [B]; linarith
  refine ⟨B, hB, fun r hr => ?_⟩
  by_cases hle : R₁ ≤ r
  · have h1 : count S.μ .closed 1 r ≤ B₀ * r ^ d := hR₀ r ((le_max_left _ _).trans hle) .closed
    have h2 : B₀ * r ^ d ≤ B * (1 + r) ^ d :=
      mul_le_mul (by dsimp only [B]; linarith [show (0 : ℝ) ≤ count S.μ .closed 1 R₁ from Nat.cast_nonneg _])
        (pow_le_pow_left₀ hr (by linarith) d) (pow_nonneg hr d) hB.le
    exact h1.trans h2
  · push Not at hle
    have hfin : ({j : ℕ | S.μ j ^ 1 ≤ R₁ ^ (2 * 1)} : Set ℕ).Finite := by
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hS.2.2.2.eventually (eventually_gt_atTop (R₁ ^ 2)))
      exact (Set.finite_lt_nat N).subset fun j hj => by
        by_contra hge
        have hgt := hN j (Nat.le_of_not_lt hge)
        simp only [mem_ofPred_eq, pow_one, mul_one] at hj
        linarith
    have hsub : {j : ℕ | S.μ j ^ 1 ≤ r ^ (2 * 1)} ⊆ {j : ℕ | S.μ j ^ 1 ≤ R₁ ^ (2 * 1)} := by
      intro j hj
      simp only [mem_ofPred_eq, pow_one, mul_one] at hj ⊢
      exact hj.trans (pow_le_pow_left₀ hr hle.le 2)
    have hmono : count S.μ .closed 1 r ≤ count S.μ .closed 1 R₁ := by
      unfold count Cut.test
      exact_mod_cast Set.ncard_le_ncard hsub hfin
    have h1r : (1 : ℝ) ≤ (1 + r) ^ d := one_le_pow₀ (by linarith)
    have hleB : count S.μ .closed 1 R₁ ≤ B := by dsimp only [B]; linarith
    exact hmono.trans (hleB.trans (le_mul_of_one_le_right hB.le h1r))

/-- Exact Green identity for smooth trial functions satisfying `PartitionBC Ω D f`
against every eigenmode `φ_j` of a mixed realization `BasisFor Ω D 0 S`. -/
theorem green_mode_partition (hΩ : Domain Ω) (hD : Partition Ω D)
    (hS : BasisFor Ω D 0 S) {f : Func d} (hf : ContDiff ℝ ∞ f)
    (hbc : PartitionBC Ω D f) (j : ℕ) :
    pair Ω (fun x => -lap f x) (S.φ j).f = (S.μ j : ℂ) * pair Ω f (S.φ j).f := by
  have ho := hΩ.2.2.1
  have hb := hΩ.2.2.2.1
  let v : Field d := ⟨f, fun i => partialAt i f, f⟩
  have hv : Essential Ω D v := by
    refine ⟨smooth_H1 hΩ hf, ?_⟩
    filter_upwards [ae_restrict_mem hD.2.1.measurableSet] with y hy
    exact hbc.1 y hy
  have hmode := (hS.1 j).2.2 v hv
  simp only [Pi.zero_apply, Complex.ofReal_zero, zero_mul, integral_zero, add_zero] at hmode
  let K := Complex.conjCLE.toContinuousLinearMap
  have hterm : ∀ i : Fin d,
      pair Ω ((S.φ j).g i) (partialAt i f) + pair Ω (S.φ j).f (partialAt i (partialAt i f)) =
        ∫ y, (S.φ j).tr y * (conj (partialAt i f y) * weight Ω i y) ∂area Ω := by
    intro i
    have hpi : ContDiff ℝ ∞ (partialAt i f) := smooth_partial hf i
    have hK : ContDiff ℝ ∞ (K ∘ partialAt i f) := K.contDiff.comp hpi
    have hh := ((hS.1 j).1.1.2.2 i).2 _ hK
    have he : ∀ x, fderiv ℝ (K ∘ partialAt i f) x (axis i) = conj (partialAt i (partialAt i f) x) := by
      intro x
      rw [(K.comp_hasFDerivAt (hpi.differentiable (by simp) x).hasFDerivAt).fderiv]
      rfl
    simp_rw [he] at hh
    have hK_app : ∀ x, (K ∘ partialAt i f) x = conj (partialAt i f x) := fun _ => rfl
    simp_rw [hK_app] at hh
    have hi1 : Integrable (fun x => (S.φ j).g i x * conj (partialAt i f x)) (dx Ω) :=
      ((hS.1 j).1.1.2.2 i).1.integrable_mul (bounded_memLp ho hb hpi.continuous).star
    have hi2 : Integrable (fun x => (S.φ j).f x * conj (partialAt i (partialAt i f) x)) (dx Ω) :=
      (hS.1 j).1.1.1.integrable_mul (bounded_memLp ho hb (smooth_partial hpi i).continuous).star
    rw [integral_add hi1 hi2] at hh
    exact hh.trans (integral_congr_ae (Eventually.of_forall fun y => by simp [weight, mul_assoc]))
  have hbd_int : ∀ i : Fin d,
      Integrable (fun y => (S.φ j).tr y * (conj (partialAt i f y) * weight Ω i y)) (area Ω) :=
    fun i => (hS.1 j).1.1.2.1.integrable_mul
      (test_mem hΩ i (Complex.continuous_conj.comp (smooth_partial hf i).continuous))
  have hbulk_int : ∀ i : Fin d,
      Integrable (fun x => (S.φ j).f x * conj (partialAt i (partialAt i f) x)) (dx Ω) :=
    fun i => (hS.1 j).1.1.1.integrable_mul
      (bounded_memLp ho hb (smooth_partial (smooth_partial hf i) i).continuous).star
  have hsum_eq : (∑ i : Fin d, pair Ω ((S.φ j).g i) (partialAt i f)) +
      pair Ω (S.φ j).f (lap f) =
      ∫ y, (S.φ j).tr y * (∑ i : Fin d, conj (partialAt i f y) * weight Ω i y) ∂area Ω := by
    have hlap : pair Ω (S.φ j).f (lap f) = ∑ i : Fin d, pair Ω (S.φ j).f (partialAt i (partialAt i f)) := by
      unfold pair
      rw [← integral_finsetSum _ (fun i _ => hbulk_int i)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [lap_eq_sum_partialAt hf x, map_sum, Finset.mul_sum]
    rw [hlap, ← Finset.sum_add_distrib]
    simp_rw [hterm]
    rw [← integral_finsetSum _ (fun i _ => hbd_int i)]
    exact integral_congr_ae (Eventually.of_forall fun y => by dsimp only; rw [Finset.mul_sum])
  have hbd_zero : (∫ y, (S.φ j).tr y * (∑ i : Fin d, conj (partialAt i f y) * weight Ω i y) ∂area Ω) = 0 := by
    apply integral_eq_zero_of_ae
    have htrD : ∀ᵐ y ∂area Ω, y ∈ D → (S.φ j).tr y = 0 := by
      have ht := (hS.1 j).1.2
      rwa [ae_restrict_iff' hD.2.1.measurableSet] at ht
    filter_upwards [wall_ae Ω, htrD] with y hy htr_y
    by_cases hyD : y ∈ D
    · simp [htr_y hyD]
    · have hnorm : (∑ i : Fin d, conj (partialAt i f y) * weight Ω i y) =
          conj (fderiv ℝ f y (normal Ω y)) := by
        have hdecomp : normal Ω y = ∑ i : Fin d, (normal Ω y i) • axis i := by
          ext k
          simp [axis, Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
        conv_rhs => rw [hdecomp, map_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, Complex.real_smul, map_mul, Complex.conj_ofReal, mul_comm]
        rfl
      simp [hnorm, hbc.2 y ⟨hy, hyD⟩]
  rw [hbd_zero] at hsum_eq
  have hconj : pair Ω (fun x => -lap f x) (S.φ j).f =
      conj (-(pair Ω (S.φ j).f (lap f))) := by
    rw [← pair_swap Ω (S.φ j).f (fun x => -lap f x)]
    congr 1
    unfold pair
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x => by simp)
  rw [hconj]
  have hlin : -(pair Ω (S.φ j).f (lap f)) = (S.μ j : ℂ) * pair Ω (S.φ j).f f := by
    rw [← hmode]
    exact (eq_neg_of_add_eq_zero_left hsum_eq).symm
  rw [hlin, map_mul, Complex.conj_ofReal, pair_swap]

/-! ## Section 2: Exact spectral resolvent `(h² A - z)^{-k}`, Hilbert-Schmidt ideal, and HS norm bounds -/

/-- Spectral multiplier `((h² μ_j : ℂ) - z)⁻¹ ^ k` of `(h² A - z)^{-k}`. -/
def resMul (h : ℝ) (S : Spectrum d) (z : ℂ) (k : ℕ) (j : ℕ) : ℂ :=
  ((((h ^ 2 * S.μ j : ℝ) : ℂ) - z)⁻¹) ^ k

theorem norm_real_sub_complex_ge_abs_im (r : ℝ) (z : ℂ) :
    |z.im| ≤ ‖(r : ℂ) - z‖ := by
  have h1 : |((r : ℂ) - z).im| ≤ ‖(r : ℂ) - z‖ := Complex.abs_im_le_norm _
  simpa using h1

theorem real_sub_complex_ne_zero {z : ℂ} (hz : z.im ≠ 0) (r : ℝ) :
    (r : ℂ) - z ≠ 0 := by
  intro h0
  have hle := norm_real_sub_complex_ge_abs_im r z
  rw [h0, norm_zero] at hle
  exact hz (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))

theorem norm_resMul_le {z : ℂ} (hz : z.im ≠ 0) (h : ℝ) (S : Spectrum d) (k j : ℕ) :
    ‖resMul h S z k j‖ ≤ |z.im|⁻¹ ^ k := by
  unfold resMul
  rw [norm_pow, norm_inv]
  refine pow_le_pow_left₀ (by positivity) ?_ k
  exact inv_anti₀ (abs_pos.mpr hz) (norm_real_sub_complex_ge_abs_im _ z)

theorem norm_resMul_neg_one_le (hS : BasisFor Ω D 0 S) (h : ℝ) (k j : ℕ) :
    ‖resMul h S (-1 : ℂ) k j‖ ≤ 1 := by
  unfold resMul
  rw [norm_pow, norm_inv]
  have hge : (1 : ℝ) ≤ ‖((h ^ 2 * S.μ j : ℝ) : ℂ) - (-1 : ℂ)‖ := by
    have hre : 1 ≤ (((h ^ 2 * S.μ j : ℝ) : ℂ) - (-1 : ℂ)).re := by
      rw [sub_neg_eq_add, Complex.add_re, Complex.ofReal_re, Complex.one_re]
      have hnn : 0 ≤ h ^ 2 * S.μ j := mul_nonneg (sq_nonneg h) (eigenvalue_nonneg_partition hS j)
      linarith
    exact hre.trans (Complex.re_le_norm _)
  have hinv : ‖((h ^ 2 * S.μ j : ℝ) : ℂ) - (-1 : ℂ)‖⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ hge
  exact pow_le_one₀ (by positivity) hinv

/-- Bounded diagonal multiplier on `lp (fun _ : ℕ => ℂ) 2`. -/
def lpDiag (m : ℕ → ℂ) (M : ℝ) (hM : 0 ≤ M) (hm : ∀ j, ‖m j‖ ≤ M) :
    lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun j => m j * x j, by
        have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
        have hx := (memℓp_gen_iff h2).mp x.2
        refine (memℓp_gen_iff h2).mpr ?_
        refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun j => ?_) (hx.mul_left (M ^ (2 : ℝ)))
        simp only [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (norm_nonneg _) (hm j) (by norm_num)) (by positivity)⟩
      map_add' := fun x y => by ext j; exact mul_add (m j) (x j) (y j)
      map_smul' := fun c x => by
        ext j
        change m j * (c * x j) = c * (m j * x j)
        ring }
    M
    (fun x => by
      have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
      let y : lp (fun _ : ℕ => ℂ) 2 := ⟨fun j => m j * x j, by
        have hx := (memℓp_gen_iff h2).mp x.2
        refine (memℓp_gen_iff h2).mpr ?_
        refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun j => ?_) (hx.mul_left (M ^ (2 : ℝ)))
        simp only [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (norm_nonneg _) (hm j) (by norm_num)) (by positivity)⟩
      change ‖y‖ ≤ M * ‖x‖
      have hsq : ‖y‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
        have hL : ‖y‖ ^ 2 = ∑' j, ‖m j * x j‖ ^ 2 := by
          have := lp.hasSum_norm h2 y
          simpa [y, Real.rpow_two] using this.tsum_eq.symm
        have hR : ‖x‖ ^ 2 = ∑' j, ‖x j‖ ^ 2 := by
          have := lp.hasSum_norm h2 x
          simpa [Real.rpow_two] using this.tsum_eq.symm
        have hx_summ : Summable fun j => ‖x j‖ ^ 2 := by
          have := (lp.hasSum_norm h2 x).summable
          simpa [Real.rpow_two] using this
        rw [hL, mul_pow, hR, ← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun j => ?_)
          ((hx_summ.mul_left (M ^ 2)).of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => by
            rw [norm_mul, mul_pow]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hm j) 2) (sq_nonneg _)))
          (hx_summ.mul_left (M ^ 2))
        rw [norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hm j) 2) (sq_nonneg _)
      exact le_of_sq_le_sq hsq (mul_nonneg hM (norm_nonneg x)))

theorem lpDiag_apply (m : ℕ → ℂ) (M : ℝ) (hM : 0 ≤ M) (hm : ∀ j, ‖m j‖ ≤ M)
    (x : lp (fun _ : ℕ => ℂ) 2) (j : ℕ) :
    lpDiag m M hM hm x j = m j * x j := rfl

/-- Bounded diagonal spectral multiplier on `Space Ω`. -/
def specMulOp (hS : BasisFor Ω D σ S) (m : ℕ → ℂ) (M : ℝ) (hM : 0 ≤ M) (hm : ∀ j, ‖m j‖ ≤ M) :
    Space Ω →L[ℂ] Space Ω :=
  (hilbertBasis hS).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((lpDiag m M hM hm).comp (hilbertBasis hS).repr.toContinuousLinearEquiv.toContinuousLinearMap)

theorem coeff_specMulOp (hS : BasisFor Ω D σ S) (m : ℕ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hm : ∀ j, ‖m j‖ ≤ M) (u : Space Ω) (j : ℕ) :
    coeff hS (specMulOp hS m M hM hm u) j = m j * coeff hS u j := by
  simp [coeff, specMulOp, lpDiag_apply]

theorem opNorm_specMulOp_le (hS : BasisFor Ω D σ S) (m : ℕ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hm : ∀ j, ‖m j‖ ≤ M) :
    ‖specMulOp hS m M hM hm‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun u => ?_
  change ‖(hilbertBasis hS).repr.symm (lpDiag m M hM hm ((hilbertBasis hS).repr u))‖ ≤ M * ‖u‖
  rw [(hilbertBasis hS).repr.symm.norm_map]
  calc ‖lpDiag m M hM hm ((hilbertBasis hS).repr u)‖
      ≤ ‖lpDiag m M hM hm‖ * ‖(hilbertBasis hS).repr u‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ M * ‖(hilbertBasis hS).repr u‖ :=
        mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ hM _) (norm_nonneg _)
    _ = M * ‖u‖ := by rw [(hilbertBasis hS).repr.norm_map]

/-- Exact spectral resolvent power `(h² A - z)^{-k}` for `z.im ≠ 0`. -/
def resOpPow (h : ℝ) (hS : BasisFor Ω D σ S) {z : ℂ} (hz : z.im ≠ 0) (k : ℕ) :
    Space Ω →L[ℂ] Space Ω :=
  specMulOp hS (resMul h S z k) (|z.im|⁻¹ ^ k) (by positivity) (norm_resMul_le hz h S k)

/-- Exact positive shifted resolvent power `(h² A + 1)^{-k}` (valid for all `σ = 0` realizations). -/
def resNegOnePow (h : ℝ) (hS : BasisFor Ω D 0 S) (k : ℕ) : Space Ω →L[ℂ] Space Ω :=
  specMulOp hS (resMul h S (-1 : ℂ) k) 1 zero_le_one (norm_resMul_neg_one_le hS h k)

theorem coeff_resOpPow (h : ℝ) (hS : BasisFor Ω D σ S) {z : ℂ} (hz : z.im ≠ 0) (k : ℕ)
    (u : Space Ω) (j : ℕ) :
    coeff hS (resOpPow h hS hz k u) j = resMul h S z k j * coeff hS u j :=
  coeff_specMulOp hS _ _ _ _ u j

theorem coeff_resNegOnePow (h : ℝ) (hS : BasisFor Ω D 0 S) (k : ℕ) (u : Space Ω) (j : ℕ) :
    coeff hS (resNegOnePow h hS k u) j = resMul h S (-1 : ℂ) k j * coeff hS u j :=
  coeff_specMulOp hS _ _ _ _ u j

theorem opNorm_resOpPow_le (h : ℝ) (hS : BasisFor Ω D σ S) {z : ℂ} (hz : z.im ≠ 0) (k : ℕ) :
    ‖resOpPow h hS hz k‖ ≤ |z.im|⁻¹ ^ k :=
  opNorm_specMulOp_le hS _ _ _ _

theorem opNorm_resNegOnePow_le (h : ℝ) (hS : BasisFor Ω D 0 S) (k : ℕ) :
    ‖resNegOnePow h hS k‖ ≤ 1 :=
  opNorm_specMulOp_le hS _ _ _ _

theorem resNegOnePow_add (h : ℝ) (hS : BasisFor Ω D 0 S) (k₁ k₂ : ℕ) :
    resNegOnePow h hS (k₁ + k₂) = (resNegOnePow h hS k₁).comp (resNegOnePow h hS k₂) := by
  refine ContinuousLinearMap.ext fun u => ?_
  apply (hilbertBasis hS).repr.injective
  ext j
  change coeff hS (resNegOnePow h hS (k₁ + k₂) u) j =
    coeff hS (resNegOnePow h hS k₁ (resNegOnePow h hS k₂ u)) j
  rw [coeff_resNegOnePow, coeff_resNegOnePow, coeff_resNegOnePow, ← mul_assoc]
  congr 1
  unfold resMul
  exact pow_add _ k₁ k₂

theorem resOpPow_comm_resNegOnePow (h : ℝ) (hS : BasisFor Ω D 0 S) {z : ℂ} (hz : z.im ≠ 0)
    (k₁ k₂ : ℕ) :
    (resOpPow h hS hz k₁).comp (resNegOnePow h hS k₂) =
      (resNegOnePow h hS k₂).comp (resOpPow h hS hz k₁) := by
  refine ContinuousLinearMap.ext fun u => ?_
  apply (hilbertBasis hS).repr.injective
  ext j
  change coeff hS (resOpPow h hS hz k₁ (resNegOnePow h hS k₂ u)) j =
    coeff hS (resNegOnePow h hS k₂ (resOpPow h hS hz k₁ u)) j
  rw [coeff_resOpPow, coeff_resNegOnePow, coeff_resNegOnePow, coeff_resOpPow]
  ring

/-- Left inverse identity on smooth functions satisfying `PartitionBC Ω D f`:
`(h² A - z)⁻¹ (-h² Δ f - z f) = f` in `Space Ω`. -/
theorem resOp_apply_lap (hΩ : Domain Ω) (hD : Partition Ω D) (hS : BasisFor Ω D 0 S)
    {h : ℝ} {z : ℂ} (hz : z.im ≠ 0) {f : Func d} (hf : ContDiff ℝ ∞ f)
    (hbc : PartitionBC Ω D f) :
    let hf_mem := bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 hf.continuous
    let hlap_mem := bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 (smooth_lap hf).continuous
    let hrf_mem : MemLp (fun x => -((h : ℂ) ^ 2) * lap f x - z * f x) 2 (dx Ω) :=
      (hlap_mem.const_mul (-((h : ℂ) ^ 2))).sub (hf_mem.const_mul z)
    resOpPow h hS hz 1 (hrf_mem.toLp _) = hf_mem.toLp f := by
  intro hf_mem hlap_mem hrf_mem
  apply (hilbertBasis hS).repr.injective
  ext j
  change coeff hS (resOpPow h hS hz 1 (hrf_mem.toLp _)) j = coeff hS (hf_mem.toLp f) j
  rw [coeff_resOpPow, coeff_eq_pair, coeff_eq_pair,
    pair_congr hrf_mem.coeFn_toLp EventuallyEq.rfl,
    pair_congr hf_mem.coeFn_toLp EventuallyEq.rfl]
  have hpair_rf : pair Ω (fun x => -((h : ℂ) ^ 2) * lap f x - z * f x) (S.φ j).f =
      (((h ^ 2 * S.μ j : ℝ) : ℂ) - z) * pair Ω f (S.φ j).f := by
    have hi1 : Integrable (fun x => ((h : ℂ) ^ 2) * (-lap f x) * conj ((S.φ j).f x)) (dx Ω) :=
      ((hlap_mem.neg).const_mul ((h : ℂ) ^ 2)).integrable_mul (hS.1 j).1.1.1.star
    have hi2 : Integrable (fun x => z * f x * conj ((S.φ j).f x)) (dx Ω) :=
      (hf_mem.const_mul z).integrable_mul (hS.1 j).1.1.1.star
    have hsplit : pair Ω (fun x => -((h : ℂ) ^ 2) * lap f x - z * f x) (S.φ j).f =
        (∫ x, ((h : ℂ) ^ 2) * (-lap f x) * conj ((S.φ j).f x) ∂dx Ω) -
        (∫ x, z * f x * conj ((S.φ j).f x) ∂dx Ω) := by
      unfold pair
      rw [← integral_sub hi1 hi2]
      refine integral_congr_ae (Eventually.of_forall fun x => by ring)
    have h1 : (∫ x, ((h : ℂ) ^ 2) * (-lap f x) * conj ((S.φ j).f x) ∂dx Ω) =
        ((h : ℂ) ^ 2) * pair Ω (fun x => -lap f x) (S.φ j).f := by
      unfold pair; rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    have h2 : (∫ x, z * f x * conj ((S.φ j).f x) ∂dx Ω) = z * pair Ω f (S.φ j).f := by
      unfold pair; rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    rw [hsplit, h1, h2, green_mode_partition hΩ hD hS hf hbc j]
    push_cast
    ring
  rw [hpair_rf]
  unfold resMul
  rw [pow_one, ← mul_assoc, inv_mul_cancel₀ (real_sub_complex_ne_zero hz _), one_mul]

/-- Left inverse identity at `z = -1` on smooth functions satisfying `PartitionBC Ω D f`:
`(h² A + 1)⁻¹ (-h² Δ f + f) = f` in `Space Ω`. -/
theorem resNegOne_apply_lap (hΩ : Domain Ω) (hD : Partition Ω D) (hS : BasisFor Ω D 0 S)
    {h : ℝ} {f : Func d} (hf : ContDiff ℝ ∞ f) (hbc : PartitionBC Ω D f) :
    let hf_mem := bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 hf.continuous
    let hlap_mem := bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 (smooth_lap hf).continuous
    let hrf_mem : MemLp (fun x => -((h : ℂ) ^ 2) * lap f x + f x) 2 (dx Ω) :=
      (hlap_mem.const_mul (-((h : ℂ) ^ 2))).add hf_mem
    resNegOnePow h hS 1 (hrf_mem.toLp _) = hf_mem.toLp f := by
  intro hf_mem hlap_mem hrf_mem
  apply (hilbertBasis hS).repr.injective
  ext j
  change coeff hS (resNegOnePow h hS 1 (hrf_mem.toLp _)) j = coeff hS (hf_mem.toLp f) j
  rw [coeff_resNegOnePow, coeff_eq_pair, coeff_eq_pair,
    pair_congr hrf_mem.coeFn_toLp EventuallyEq.rfl,
    pair_congr hf_mem.coeFn_toLp EventuallyEq.rfl]
  have hpair_rf : pair Ω (fun x => -((h : ℂ) ^ 2) * lap f x + f x) (S.φ j).f =
      (((h ^ 2 * S.μ j : ℝ) : ℂ) - (-1 : ℂ)) * pair Ω f (S.φ j).f := by
    have hi1 : Integrable (fun x => ((h : ℂ) ^ 2) * (-lap f x) * conj ((S.φ j).f x)) (dx Ω) :=
      ((hlap_mem.neg).const_mul ((h : ℂ) ^ 2)).integrable_mul (hS.1 j).1.1.1.star
    have hi2 : Integrable (fun x => f x * conj ((S.φ j).f x)) (dx Ω) :=
      hf_mem.integrable_mul (hS.1 j).1.1.1.star
    have hsplit : pair Ω (fun x => -((h : ℂ) ^ 2) * lap f x + f x) (S.φ j).f =
        (∫ x, ((h : ℂ) ^ 2) * (-lap f x) * conj ((S.φ j).f x) ∂dx Ω) +
        (∫ x, f x * conj ((S.φ j).f x) ∂dx Ω) := by
      unfold pair
      rw [← integral_add hi1 hi2]
      refine integral_congr_ae (Eventually.of_forall fun x => by ring)
    have h1 : (∫ x, ((h : ℂ) ^ 2) * (-lap f x) * conj ((S.φ j).f x) ∂dx Ω) =
        ((h : ℂ) ^ 2) * pair Ω (fun x => -lap f x) (S.φ j).f := by
      unfold pair; rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    rw [hsplit, h1, green_mode_partition hΩ hD hS hf hbc j]
    unfold pair
    push_cast
    ring
  rw [hpair_rf]
  have hne : ((h ^ 2 * S.μ j : ℝ) : ℂ) - (-1 : ℂ) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    rw [sub_neg_eq_add, Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.zero_re] at hre
    have hnn : 0 ≤ h ^ 2 * S.μ j := mul_nonneg (sq_nonneg h) (eigenvalue_nonneg_partition hS j)
    linarith
  unfold resMul
  rw [pow_one, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-! ## Section 3: Hilbert-Schmidt norm, trace Cauchy-Schwarz, and resolvent HS growth bound -/

/-- Squared Hilbert-Schmidt norm `∑' j, ‖T (modeVec hS j)‖²` on `Space Ω`. -/
def hsNormSq (hS : BasisFor Ω D σ S) (T : Space Ω →L[ℂ] Space Ω) : ℝ :=
  ∑' j, ‖T (modeVec hS j)‖ ^ 2

/-- Hilbert-Schmidt norm `√(∑' j, ‖T (modeVec hS j)‖²)` on `Space Ω`. -/
def hsNorm (hS : BasisFor Ω D σ S) (T : Space Ω →L[ℂ] Space Ω) : ℝ :=
  Real.sqrt (hsNormSq hS T)

def IsHS (hS : BasisFor Ω D σ S) (T : Space Ω →L[ℂ] Space Ω) : Prop :=
  Summable fun j => ‖T (modeVec hS j)‖ ^ 2

theorem hsNormSq_nonneg (hS : BasisFor Ω D σ S) (T : Space Ω →L[ℂ] Space Ω) :
    0 ≤ hsNormSq hS T :=
  tsum_nonneg fun _ => sq_nonneg _

theorem hsNorm_nonneg (hS : BasisFor Ω D σ S) (T : Space Ω →L[ℂ] Space Ω) :
    0 ≤ hsNorm hS T :=
  Real.sqrt_nonneg _

theorem isHS_comp_left (hS : BasisFor Ω D σ S) (C T : Space Ω →L[ℂ] Space Ω)
    (hT : IsHS hS T) :
    IsHS hS (C.comp T) ∧ hsNorm hS (C.comp T) ≤ ‖C‖ * hsNorm hS T := by
  have hpt : ∀ j, ‖(C.comp T) (modeVec hS j)‖ ^ 2 ≤ ‖C‖ ^ 2 * ‖T (modeVec hS j)‖ ^ 2 := fun j => by
    have h1 : ‖C (T (modeVec hS j))‖ ≤ ‖C‖ * ‖T (modeVec hS j)‖ := C.le_opNorm _
    calc ‖C (T (modeVec hS j))‖ ^ 2 ≤ (‖C‖ * ‖T (modeVec hS j)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = ‖C‖ ^ 2 * ‖T (modeVec hS j)‖ ^ 2 := mul_pow _ _ 2
  have hsumm : IsHS hS (C.comp T) :=
    (hT.mul_left (‖C‖ ^ 2)).of_nonneg_of_le (fun _ => sq_nonneg _) hpt
  refine ⟨hsumm, ?_⟩
  have hsq : hsNormSq hS (C.comp T) ≤ ‖C‖ ^ 2 * hsNormSq hS T := by
    unfold hsNormSq
    rw [← tsum_mul_left]
    exact hsumm.tsum_le_tsum hpt (hT.mul_left (‖C‖ ^ 2))
  unfold hsNorm
  calc Real.sqrt (hsNormSq hS (C.comp T))
      ≤ Real.sqrt (‖C‖ ^ 2 * hsNormSq hS T) := Real.sqrt_le_sqrt hsq
    _ = ‖C‖ * Real.sqrt (hsNormSq hS T) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- Adjoint invariance of Hilbert-Schmidt norm via Tonelli on `∑_i ∑_j |⟪e_i, T e_j⟫|²`. -/
theorem isHS_adjoint (hS : BasisFor Ω D σ S) (T : Space Ω →L[ℂ] Space Ω) (hT : IsHS hS T) :
    IsHS hS T.adjoint ∧ hsNormSq hS T.adjoint = hsNormSq hS T := by
  have hcol : ∀ j, (∑' i, ENNReal.ofReal (‖inner ℂ (modeVec hS i) (T (modeVec hS j))‖ ^ 2)) =
      ENNReal.ofReal (‖T (modeVec hS j)‖ ^ 2) := fun j => by
    have heq : ∀ i, ‖inner ℂ (modeVec hS i) (T (modeVec hS j))‖ ^ 2 =
        ‖coeff hS (T (modeVec hS j)) i‖ ^ 2 := fun i => by rw [coeff_eq_inner]
    simp_rw [heq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (summable_coeff_sq hS _),
      tsum_coeff_sq hS]
  have hrow : ∀ i, (∑' j, ENNReal.ofReal (‖inner ℂ (modeVec hS i) (T (modeVec hS j))‖ ^ 2)) =
      ENNReal.ofReal (‖T.adjoint (modeVec hS i)‖ ^ 2) := fun i => by
    have heq : ∀ j, ‖inner ℂ (modeVec hS i) (T (modeVec hS j))‖ ^ 2 =
        ‖coeff hS (T.adjoint (modeVec hS i)) j‖ ^ 2 := fun j => by
      rw [coeff_eq_inner, ← ContinuousLinearMap.adjoint_inner_left, norm_inner_symm]
    simp_rw [heq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (summable_coeff_sq hS _),
      tsum_coeff_sq hS]
  have hswap : (∑' i, ENNReal.ofReal (‖T.adjoint (modeVec hS i)‖ ^ 2)) =
      ENNReal.ofReal (hsNormSq hS T) := by
    simp_rw [← hrow]
    rw [tsum_comm]
    simp_rw [hcol]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hT).symm
  have hne : (∑' i, ENNReal.ofReal (‖T.adjoint (modeVec hS i)‖ ^ 2)) ≠ ⊤ := by
    rw [hswap]; exact ENNReal.ofReal_ne_top
  have hsumm : IsHS hS T.adjoint :=
    (ENNReal.summable_toReal hne).congr fun i => ENNReal.toReal_ofReal (sq_nonneg _)
  refine ⟨hsumm, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsumm] at hswap
  exact (ENNReal.ofReal_eq_ofReal_iff (hsNormSq_nonneg hS _) (hsNormSq_nonneg hS _)).mp hswap

theorem isHS_comp_right (hS : BasisFor Ω D σ S) (T C : Space Ω →L[ℂ] Space Ω)
    (hT : IsHS hS T) :
    IsHS hS (T.comp C) ∧ hsNorm hS (T.comp C) ≤ ‖C‖ * hsNorm hS T := by
  have hadjT := isHS_adjoint hS T hT
  have hcomp := isHS_comp_left hS C.adjoint T.adjoint hadjT.1
  have hTC_adj : (T.comp C).adjoint = C.adjoint.comp T.adjoint := ContinuousLinearMap.adjoint_comp T C
  have hadjTC := isHS_adjoint hS (T.comp C).adjoint (hTC_adj ▸ hcomp.1)
  have hinv : (T.comp C).adjoint.adjoint = T.comp C := ContinuousLinearMap.adjoint_adjoint _
  rw [hinv] at hadjTC
  refine ⟨hadjTC.1, ?_⟩
  unfold hsNorm
  rw [hadjTC.2, hTC_adj]
  have h1 : Real.sqrt (hsNormSq hS (C.adjoint.comp T.adjoint)) ≤ ‖C.adjoint‖ * Real.sqrt (hsNormSq hS T.adjoint) :=
    hcomp.2
  rw [ContinuousLinearMap.adjoint.norm_map, hadjT.2] at h1
  exact h1

/-- Trace Cauchy-Schwarz for the product of two Hilbert-Schmidt operators on `Space Ω`:
`‖∑' j, inner ℂ (modeVec hS j) ((A.comp B) (modeVec hS j))‖ ≤ hsNorm hS A * hsNorm hS B`. -/
theorem trace_comp_hs_bound (hS : BasisFor Ω D σ S) (A B : Space Ω →L[ℂ] Space Ω)
    (hA : IsHS hS A) (hB : IsHS hS B) :
    Summable (fun j => inner ℂ (modeVec hS j) ((A.comp B) (modeVec hS j))) ∧
      ‖∑' j, inner ℂ (modeVec hS j) ((A.comp B) (modeVec hS j))‖ ≤ hsNorm hS A * hsNorm hS B := by
  have hAa := isHS_adjoint hS A hA
  have hpt : ∀ j, ‖inner ℂ (modeVec hS j) ((A.comp B) (modeVec hS j))‖ ≤
      ‖A.adjoint (modeVec hS j)‖ * ‖B (modeVec hS j)‖ := fun j => by
    change ‖inner ℂ (modeVec hS j) (A (B (modeVec hS j)))‖ ≤ _
    rw [← ContinuousLinearMap.adjoint_inner_left]
    exact norm_inner_le_norm _ _
  have hnorm_summ : Summable fun j => ‖inner ℂ (modeVec hS j) ((A.comp B) (modeVec hS j))‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => (hpt j).trans ?_)
      ((hAa.1.add hB).div_const 2)
    have : 2 * (‖A.adjoint (modeVec hS j)‖ * ‖B (modeVec hS j)‖) ≤
        ‖A.adjoint (modeVec hS j)‖ ^ 2 + ‖B (modeVec hS j)‖ ^ 2 := by
      nlinarith [sq_nonneg (‖A.adjoint (modeVec hS j)‖ - ‖B (modeVec hS j)‖)]
    linarith
  refine ⟨hnorm_summ.of_norm, (norm_tsum_le_tsum_norm hnorm_summ).trans ?_⟩
  have hprod_summ : Summable fun j => ‖A.adjoint (modeVec hS j)‖ * ‖B (modeVec hS j)‖ :=
    ((hAa.1.add hB).div_const 2).of_nonneg_of_le (fun _ => by positivity) (fun j => by
      nlinarith [sq_nonneg (‖A.adjoint (modeVec hS j)‖ - ‖B (modeVec hS j)‖)])
  have hcs : (∑' j, ‖A.adjoint (modeVec hS j)‖ * ‖B (modeVec hS j)‖) ≤
      Real.sqrt (hsNormSq hS A.adjoint) * Real.sqrt (hsNormSq hS B) := by
    have hsq : (∑' j, ‖A.adjoint (modeVec hS j)‖ * ‖B (modeVec hS j)‖) ^ 2 ≤
        hsNormSq hS A.adjoint * hsNormSq hS B := by
      by_cases hB0 : hsNormSq hS B = 0
      · have hzero : ∀ j, ‖B (modeVec hS j)‖ = 0 := fun j => by
          have hle := hB.le_tsum j (fun _ _ => sq_nonneg _)
          change ‖B (modeVec hS j)‖ ^ 2 ≤ hsNormSq hS B at hle
          rw [hB0] at hle
          exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
        simp [hzero, hB0]
      · have hBp : 0 < hsNormSq hS B := lt_of_le_of_ne (hsNormSq_nonneg hS B) (Ne.symm hB0)
        let S_ab := ∑' j, ‖A.adjoint (modeVec hS j)‖ * ‖B (modeVec hS j)‖
        let t : ℝ := S_ab / hsNormSq hS B
        have hq : 0 ≤ ∑' j, (‖A.adjoint (modeVec hS j)‖ - t * ‖B (modeVec hS j)‖) ^ 2 :=
          tsum_nonneg fun _ => sq_nonneg _
        have hexp : (∑' j, (‖A.adjoint (modeVec hS j)‖ - t * ‖B (modeVec hS j)‖) ^ 2) =
            hsNormSq hS A.adjoint - 2 * t * S_ab + t ^ 2 * hsNormSq hS B := by
          have heq : (fun j => (‖A.adjoint (modeVec hS j)‖ - t * ‖B (modeVec hS j)‖) ^ 2) =
              fun j => (‖A.adjoint (modeVec hS j)‖ ^ 2 -
                2 * t * (‖A.adjoint (modeVec hS j)‖ * ‖B (modeVec hS j)‖)) +
                t ^ 2 * ‖B (modeVec hS j)‖ ^ 2 := by ext j; ring
          rw [heq, Summable.tsum_add (hAa.1.sub (hprod_summ.mul_left _)) (hB.mul_left _),
            Summable.tsum_sub hAa.1 (hprod_summ.mul_left _), tsum_mul_left, tsum_mul_left]
          rfl
        rw [hexp] at hq
        have hmul := mul_nonneg hBp.le hq
        have halg : hsNormSq hS B * (hsNormSq hS A.adjoint - 2 * t * S_ab + t ^ 2 * hsNormSq hS B) =
            hsNormSq hS A.adjoint * hsNormSq hS B - S_ab ^ 2 := by
          dsimp only [t]; field_simp [hBp.ne']; ring
        linarith
    have hnn : 0 ≤ Real.sqrt (hsNormSq hS A.adjoint) * Real.sqrt (hsNormSq hS B) := by positivity
    refine le_of_sq_le_sq ?_ hnn
    rw [mul_pow, Real.sq_sqrt (hsNormSq_nonneg hS _), Real.sq_sqrt (hsNormSq_nonneg hS _)]
    exact hsq
  have h1 := hnorm_summ.tsum_le_tsum hpt hprod_summ
  rw [hAa.2] at hcs
  exact h1.trans hcs

/-- Hilbert-Schmidt norm bound for `(h² A + 1)^{-m}` (`2 m > d`) via `count_growth_partition`:
`∑' j, ‖resMul h S (-1) m j‖² ≤ C_{d, m} * B * h^{-d}` for `0 < h ≤ 1`. -/
theorem resNegOnePow_isHS_bound (d m : ℕ) (_hd : 2 ≤ d) (hm : d < 2 * m) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω D : Set (V d)} {S : Spectrum d} (_hΩ : Domain Ω) (_hD : Partition Ω D)
        (hS : BasisFor Ω D 0 S) {B : ℝ},
        0 < B → (∀ r : ℝ, 0 ≤ r → count S.μ .closed 1 r ≤ B * (1 + r) ^ d) →
        ∀ {h : ℝ}, 0 < h → h ≤ 1 →
          IsHS hS (resNegOnePow h hS m) ∧
            hsNormSq hS (resNegOnePow h hS m) ≤ C * B * h ^ (-(d : ℝ)) := by
  let C : ℝ := 2 * (3 ^ d + 2 * 5 ^ d) + 1
  refine ⟨C, by positivity, fun {Ω D S} _hΩ _hD hS {B} hB hgrowth {h} hh hh1 => ?_⟩
  have hfin_sub : ∀ M : ℝ, ({j : ℕ | S.μ j ≤ M} : Set ℕ).Finite := fun M => by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hS.2.2.2.eventually (eventually_gt_atTop M))
    exact (Set.finite_lt_nat N).subset fun j hj => by
      by_contra hge
      have hgt := hN j (Nat.le_of_not_lt hge)
      exact not_lt_of_ge hj hgt
  have hnorm_j : ∀ j : ℕ, ‖resNegOnePow h hS m (modeVec hS j)‖ ^ 2 =
      ((h ^ 2 * S.μ j + 1) ^ (2 * m))⁻¹ := fun j => by
    rw [← tsum_coeff_sq hS]
    have hcoeff : ∀ i, ‖coeff hS (resNegOnePow h hS m (modeVec hS j)) i‖ ^ 2 =
        if i = j then ‖resMul h S (-1 : ℂ) m j‖ ^ 2 else 0 := fun i => by
      rw [coeff_resNegOnePow, coeff_eq_inner]
      have ho := (orthonormal_iff_ite.mp (modeVec_orthonormal hS)) i j
      rw [ho]
      split_ifs with hij
      · subst hij; simp
      · simp
    simp_rw [hcoeff, tsum_ite_eq]
    unfold resMul
    rw [norm_pow, norm_inv, ← pow_mul, mul_comm m 2]
    have hnn : 0 ≤ h ^ 2 * S.μ j + 1 := by
      linarith [mul_nonneg (sq_nonneg h) (eigenvalue_nonneg_partition hS j)]
    have hval : ((h ^ 2 * S.μ j : ℝ) : ℂ) - (-1 : ℂ) = ((h ^ 2 * S.μ j + 1 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hval, Complex.norm_real, Real.norm_of_nonneg hnn, inv_pow]
  have hfin_bound : ∀ F : Finset ℕ,
      (∑ j ∈ F, ((h ^ 2 * S.μ j + 1) ^ (2 * m))⁻¹) ≤ C * B * h ^ (-(d : ℝ)) := by
    intro F
    let fin0 : Finset ℕ := (hfin_sub (1 / h ^ 2)).toFinset
    let shell (k : ℕ) : Set ℕ := {j : ℕ | (4 : ℝ) ^ k < h ^ 2 * S.μ j ∧ h ^ 2 * S.μ j ≤ 4 ^ (k + 1)}
    have hshell_fin : ∀ k : ℕ, (shell k).Finite := fun k =>
      (hfin_sub (4 ^ (k + 1) / h ^ 2)).subset fun j hj =>
        (le_div_iff₀' (sq_pos_of_pos hh)).mpr hj.2
    have hex : ∀ j ∈ F, ∃ k : ℕ, h ^ 2 * S.μ j ≤ 4 ^ (k + 1) := fun j _ => by
      obtain ⟨k, hk⟩ := exists_nat_gt (h ^ 2 * S.μ j)
      refine ⟨k, hk.le.trans ?_⟩
      have h1 : k ≤ 4 ^ (k + 1) :=
        (Nat.le_of_lt Nat.lt_two_pow_self).trans
          ((Nat.pow_le_pow_left (by omega) k).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ k)))
      exact_mod_cast h1
    classical
    let K : ℕ := F.sup fun j => if hj : j ∈ F then Nat.find (hex j hj) else 0
    have hF_cov : F ⊆ fin0 ∪ (Finset.range (K + 1)).biUnion (fun k => (hshell_fin k).toFinset) := by
      intro j hj
      rw [Finset.mem_union]
      by_cases hle1 : h ^ 2 * S.μ j ≤ 1
      · left
        rw [Set.Finite.mem_toFinset]
        exact (le_div_iff₀' (sq_pos_of_pos hh)).mpr hle1
      · right
        push Not at hle1
        rw [Finset.mem_biUnion]
        let k0 : ℕ := Nat.find (hex j hj)
        have hk0_spec : h ^ 2 * S.μ j ≤ 4 ^ (k0 + 1) := Nat.find_spec (hex j hj)
        have hk0_le : k0 ≤ K := by
          have h1 := Finset.le_sup (f := fun j => if hj : j ∈ F then Nat.find (hex j hj) else 0) hj
          simpa [hj, k0] using h1
        have hk0_lo : (4 : ℝ) ^ k0 < h ^ 2 * S.μ j := by
          cases hk : k0 with
          | zero => simpa using hle1
          | succ r =>
            have hmin : ¬ (h ^ 2 * S.μ j ≤ 4 ^ (r + 1)) :=
              Nat.find_min (hex j hj) (show r < k0 by omega)
            push Not at hmin; exact hmin
        exact ⟨k0, Finset.mem_range.mpr (by omega), (Set.Finite.mem_toFinset _).mpr ⟨hk0_lo, hk0_spec⟩⟩
    have hterm_nn : ∀ j : ℕ, 0 ≤ ((h ^ 2 * S.μ j + 1) ^ (2 * m))⁻¹ := fun j => by
      have := mul_nonneg (sq_nonneg h) (eigenvalue_nonneg_partition hS j); positivity
    have hunion_le : ∀ A B : Finset ℕ,
        (∑ j ∈ A ∪ B, ((h ^ 2 * S.μ j + 1) ^ (2 * m))⁻¹) ≤
          (∑ j ∈ A, ((h ^ 2 * S.μ j + 1) ^ (2 * m))⁻¹) +
          (∑ j ∈ B, ((h ^ 2 * S.μ j + 1) ^ (2 * m))⁻¹) := fun A B => by
      have h1 := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun j => ((h ^ 2 * S.μ j + 1) ^ (2 * m))⁻¹)
      have h2 : 0 ≤ ∑ j ∈ A ∩ B, ((h ^ 2 * S.μ j + 1) ^ (2 * m))⁻¹ :=
        Finset.sum_nonneg fun j _ => hterm_nn j
      linarith
    have hbiUnion_le : ∀ (s : Finset ℕ) (t : ℕ → Finset ℕ),
        (∑ j ∈ s.biUnion t, ((h ^ 2 * S.μ j + 1) ^ (2 * m))⁻¹) ≤
          ∑ k ∈ s, ∑ j ∈ t k, ((h ^ 2 * S.μ j + 1) ^ (2 * m))⁻¹ := fun s t => by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        exact (hunion_le _ _).trans (add_le_add le_rfl ih)
    have hsum_le : (∑ j ∈ F, ((h ^ 2 * S.μ j + 1) ^ (2 * m))⁻¹) ≤
        (∑ j ∈ fin0, ((h ^ 2 * S.μ j + 1) ^ (2 * m))⁻¹) +
        ∑ k ∈ Finset.range (K + 1), ∑ j ∈ (hshell_fin k).toFinset, ((h ^ 2 * S.μ j + 1) ^ (2 * m))⁻¹ :=
      (Finset.sum_le_sum_of_subset_of_nonneg hF_cov fun j _ _ => hterm_nn j).trans
        ((hunion_le _ _).trans (add_le_add le_rfl (hbiUnion_le _ _)))
    have hfin0_card : (fin0.card : ℝ) ≤ B * (1 + 1 / h) ^ d := by
      have hsub : {j : ℕ | S.μ j ≤ 1 / h ^ 2} ⊆ {j : ℕ | S.μ j ^ 1 ≤ (1 / h) ^ (2 * 1)} := fun j hj => by
        simp only [mem_ofPred_eq, pow_one, mul_one, one_div, inv_pow] at hj ⊢
        simpa [one_div] using hj
      have hcard : (fin0.card : ℝ) ≤ count S.μ .closed 1 (1 / h) := by
        rw [← Set.ncard_eq_toFinset_card _ (hfin_sub (1 / h ^ 2))]
        unfold count Cut.test
        exact_mod_cast Set.ncard_le_ncard hsub (by
          have := hfin_sub ((1 / h) ^ 2)
          simpa [pow_one, mul_one] using this)
      exact hcard.trans (hgrowth (1 / h) (by positivity))
    have hinv_h : 1 + 1 / h ≤ 3 * h⁻¹ := by
      have h1 : 1 ≤ h⁻¹ := (one_le_inv₀ hh).mpr hh1
      rw [one_div]; linarith
    have hfin0_sum : (∑ j ∈ fin0, ((h ^ 2 * S.μ j + 1) ^ (2 * m))⁻¹) ≤ 3 ^ d * B * h ^ (-(d : ℝ)) := by
      have hpt : ∀ j ∈ fin0, ((h ^ 2 * S.μ j + 1) ^ (2 * m))⁻¹ ≤ 1 := fun j _ =>
        inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [mul_nonneg (sq_nonneg h) (eigenvalue_nonneg_partition hS j)]))
      calc (∑ j ∈ fin0, ((h ^ 2 * S.μ j + 1) ^ (2 * m))⁻¹)
          ≤ ∑ _j ∈ fin0, (1 : ℝ) := Finset.sum_le_sum hpt
        _ = (fin0.card : ℝ) := by simp
        _ ≤ B * (1 + 1 / h) ^ d := hfin0_card
        _ ≤ B * (3 * h⁻¹) ^ d := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hinv_h d) hB.le
        _ = 3 ^ d * B * h ^ (-(d : ℝ)) := by
            rw [mul_pow, inv_pow, Real.rpow_neg hh.le, Real.rpow_natCast]; ring
    have hshell_sum : ∀ k : ℕ,
        (∑ j ∈ (hshell_fin k).toFinset, ((h ^ 2 * S.μ j + 1) ^ (2 * m))⁻¹) ≤
          5 ^ d * B * h ^ (-(d : ℝ)) * (1 / 2 : ℝ) ^ k := fun k => by
      let rk : ℝ := 2 ^ (k + 1) / h
      have hrk_sq : rk ^ 2 = 4 ^ (k + 1) / h ^ 2 := by
        dsimp only [rk]
        rw [div_pow, ← pow_mul, mul_comm (k + 1) 2, pow_mul]; norm_num
      have hsub : shell k ⊆ {j : ℕ | S.μ j ^ 1 ≤ rk ^ (2 * 1)} := fun j hj => by
        simp only [mem_ofPred_eq, pow_one, mul_one, hrk_sq]
        exact (le_div_iff₀' (sq_pos_of_pos hh)).mpr hj.2
      have hcard : ((hshell_fin k).toFinset.card : ℝ) ≤ B * (1 + rk) ^ d := by
        have hc : ((hshell_fin k).toFinset.card : ℝ) ≤ count S.μ .closed 1 rk := by
          rw [← Set.ncard_eq_toFinset_card _ (hshell_fin k)]
          unfold count Cut.test
          exact_mod_cast Set.ncard_le_ncard hsub (by
            have := hfin_sub (rk ^ 2); simpa [pow_one, mul_one] using this)
        exact hc.trans (hgrowth rk (by positivity))
      have hpt : ∀ j ∈ (hshell_fin k).toFinset,
          ((h ^ 2 * S.μ j + 1) ^ (2 * m))⁻¹ ≤ (((4 : ℝ) ^ k) ^ (2 * m))⁻¹ := fun j hj => by
        have hjm : j ∈ shell k := (Set.Finite.mem_toFinset _).mp hj
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith [hjm.1]) _)
      have h1rk : 1 + rk ≤ 5 * 2 ^ k * h⁻¹ := by
        dsimp only [rk]
        have h1 : (1 : ℝ) ≤ 2 ^ k * h⁻¹ := by
          have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
          have hhinv : 1 ≤ h⁻¹ := (one_le_inv₀ hh).mpr hh1
          nlinarith
        rw [pow_succ, div_eq_mul_inv]
        linarith
      have hratio : ((2 : ℝ) ^ k) ^ d * (((4 : ℝ) ^ k) ^ (2 * m))⁻¹ ≤ (1 / 2 : ℝ) ^ k := by
        rw [show (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 by
          rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num,
          ← pow_mul, ← pow_mul, ← pow_mul]
        have hpow_le : (2 : ℝ) ^ d * ((2 : ℝ) ^ (2 * (2 * m)))⁻¹ ≤ 1 / 2 := by
          have hle : d + 1 ≤ 2 * (2 * m) := by omega
          have h1 : (2 : ℝ) ^ (d + 1) ≤ (2 : ℝ) ^ (2 * (2 * m)) :=
            pow_le_pow_right₀ (by norm_num) hle
          rw [pow_succ] at h1
          have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * (2 * m)) := by positivity
          rw [← div_eq_mul_inv, div_le_div_iff₀ hpos (by norm_num)]
          linarith
        have h1 : (2 : ℝ) ^ (k * d) * ((2 : ℝ) ^ (k * (2 * (2 * m))))⁻¹ =
            ((2 : ℝ) ^ d * ((2 : ℝ) ^ (2 * (2 * m)))⁻¹) ^ k := by
          rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm d k, mul_comm (2 * (2 * m)) k]
        rw [h1]
        exact pow_le_pow_left₀ (by positivity) hpow_le k
      calc (∑ j ∈ (hshell_fin k).toFinset, ((h ^ 2 * S.μ j + 1) ^ (2 * m))⁻¹)
          ≤ ∑ _j ∈ (hshell_fin k).toFinset, (((4 : ℝ) ^ k) ^ (2 * m))⁻¹ := Finset.sum_le_sum hpt
        _ = ((hshell_fin k).toFinset.card : ℝ) * (((4 : ℝ) ^ k) ^ (2 * m))⁻¹ := by simp
        _ ≤ (B * (1 + rk) ^ d) * (((4 : ℝ) ^ k) ^ (2 * m))⁻¹ :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ ≤ (B * (5 * 2 ^ k * h⁻¹) ^ d) * (((4 : ℝ) ^ k) ^ (2 * m))⁻¹ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1rk d) hB.le) (by positivity)
        _ = 5 ^ d * B * h ^ (-(d : ℝ)) * (((2 : ℝ) ^ k) ^ d * (((4 : ℝ) ^ k) ^ (2 * m))⁻¹) := by
            rw [mul_pow, mul_pow, inv_pow, Real.rpow_neg hh.le, Real.rpow_natCast]; ring
        _ ≤ 5 ^ d * B * h ^ (-(d : ℝ)) * (1 / 2 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_left hratio (by positivity)
    have hgeom : (∑ k ∈ Finset.range (K + 1), (1 / 2 : ℝ) ^ k) ≤ 2 := by
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (K + 1) := by positivity
      have hdiv : ((1 / 2 : ℝ) ^ (K + 1) - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ (K + 1)) := by ring
      rw [hdiv]; linarith
    have hshells_tot : (∑ k ∈ Finset.range (K + 1),
          ∑ j ∈ (hshell_fin k).toFinset, ((h ^ 2 * S.μ j + 1) ^ (2 * m))⁻¹) ≤
        2 * 5 ^ d * B * h ^ (-(d : ℝ)) := by
      calc (∑ k ∈ Finset.range (K + 1),
              ∑ j ∈ (hshell_fin k).toFinset, ((h ^ 2 * S.μ j + 1) ^ (2 * m))⁻¹)
          ≤ ∑ k ∈ Finset.range (K + 1), (5 ^ d * B * h ^ (-(d : ℝ)) * (1 / 2 : ℝ) ^ k) :=
            Finset.sum_le_sum fun k _ => hshell_sum k
        _ = (5 ^ d * B * h ^ (-(d : ℝ))) * ∑ k ∈ Finset.range (K + 1), (1 / 2 : ℝ) ^ k :=
            (Finset.mul_sum ..).symm
        _ ≤ (5 ^ d * B * h ^ (-(d : ℝ))) * 2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = 2 * 5 ^ d * B * h ^ (-(d : ℝ)) := by ring
    refine hsum_le.trans ((add_le_add hfin0_sum hshells_tot).trans ?_)
    have hBh : 0 ≤ B * h ^ (-(d : ℝ)) := by positivity
    have hCge : 3 ^ d + 2 * 5 ^ d ≤ C := by
      have hnn : (0 : ℝ) ≤ 3 ^ d + 2 * 5 ^ d := by positivity
      dsimp only [C]; linarith
    have h1 := mul_le_mul_of_nonneg_right hCge hBh
    linarith [show (3 ^ d + 2 * 5 ^ d) * (B * h ^ (-(d : ℝ))) =
        3 ^ d * B * h ^ (-(d : ℝ)) + 2 * 5 ^ d * B * h ^ (-(d : ℝ)) by ring,
      show C * (B * h ^ (-(d : ℝ))) = C * B * h ^ (-(d : ℝ)) by ring]
  have hsumm : Summable fun j => ((h ^ 2 * S.μ j + 1) ^ (2 * m))⁻¹ :=
    summable_of_sum_le (fun j => by
      have := mul_nonneg (sq_nonneg h) (eigenvalue_nonneg_partition hS j); positivity) hfin_bound
  refine ⟨hsumm.congr fun j => (hnorm_j j).symm, ?_⟩
  unfold hsNormSq
  simp_rw [hnorm_j]
  exact hsumm.tsum_le_of_sum_le hfin_bound

/-! ## Section 4: Almost-analytic extension and exact Helffer-Sjöstrand (Cauchy-Pompeiu) formula -/

/-- Even smooth cutoff `χ_HS` supported in `(-1, 1)`, equal to `1` on `[-1/2, 1/2]`. -/
def hsCutoffObj : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

def hsCutoff (s : ℝ) : ℝ := (hsCutoffObj s + hsCutoffObj (-s)) / 2

theorem hsCutoff_contDiff : ContDiff ℝ ∞ hsCutoff :=
  (hsCutoffObj.contDiff.add (hsCutoffObj.contDiff.comp contDiff_neg)).div_const 2

theorem hsCutoff_nonneg (s : ℝ) : 0 ≤ hsCutoff s :=
  div_nonneg (add_nonneg hsCutoffObj.nonneg hsCutoffObj.nonneg) zero_le_two

theorem hsCutoff_le_one (s : ℝ) : hsCutoff s ≤ 1 := by
  unfold hsCutoff; linarith [hsCutoffObj.le_one (x := s), hsCutoffObj.le_one (x := -s)]

theorem hsCutoff_eq_one_of_abs_le {s : ℝ} (hs : |s| ≤ 1 / 2) : hsCutoff s = 1 := by
  unfold hsCutoff
  have h1 : hsCutoffObj s = 1 := hsCutoffObj.one_of_mem_closedBall (by simpa [hsCutoffObj, Real.dist_eq] using hs)
  have h2 : hsCutoffObj (-s) = 1 := hsCutoffObj.one_of_mem_closedBall (by simpa [hsCutoffObj, Real.dist_eq] using hs)
  rw [h1, h2]; ring

theorem hsCutoff_eq_zero_of_abs_ge {s : ℝ} (hs : 1 ≤ |s|) : hsCutoff s = 0 := by
  unfold hsCutoff
  have h1 : hsCutoffObj s = 0 := hsCutoffObj.zero_of_le_dist (by simpa [hsCutoffObj, Real.dist_eq] using hs)
  have h2 : hsCutoffObj (-s) = 0 := hsCutoffObj.zero_of_le_dist (by simpa [hsCutoffObj, Real.dist_eq] using hs)
  rw [h1, h2]; ring

/-- Order-`N` almost-analytic extension of `g : ℝ → ℂ` at scale `δ > 0`. -/
def aaExt (N : ℕ) (δ : ℝ) (g : ℝ → ℂ) (x y : ℝ) : ℂ :=
  (∑ r ∈ Finset.range (N + 1),
    (Complex.I * (y : ℂ)) ^ r / (Nat.factorial r : ℂ) * iteratedDeriv r g x) *
    (hsCutoff (y / δ) : ℂ)

/-- Explicit `∂_{\bar{z}} = (1/2)(∂_x + i ∂_y)` of `aaExt N δ g`. -/
def aaDbar (N : ℕ) (δ : ℝ) (g : ℝ → ℂ) (x y : ℝ) : ℂ :=
  (1 / 2 : ℂ) * ((Complex.I * (y : ℂ)) ^ N / (Nat.factorial N : ℂ) * iteratedDeriv (N + 1) g x) *
      (hsCutoff (y / δ) : ℂ) +
    (Complex.I / (2 * (δ : ℂ))) *
      (∑ r ∈ Finset.range (N + 1),
        (Complex.I * (y : ℂ)) ^ r / (Nat.factorial r : ℂ) * iteratedDeriv r g x) *
      ((deriv (fun s : ℝ => hsCutoff s) (y / δ) : ℝ) : ℂ)

theorem aaExt_zero (N : ℕ) {δ : ℝ} (_hδ : 0 < δ) (g : ℝ → ℂ) (x : ℝ) :
    aaExt N δ g x 0 = g x := by
  unfold aaExt
  rw [zero_div, hsCutoff_eq_one_of_abs_le (by norm_num), Complex.ofReal_one, mul_one]
  rw [Finset.sum_range_succ']
  have hsum0 : (∑ k ∈ Finset.range N,
      (Complex.I * ((0 : ℝ) : ℂ)) ^ (k + 1) / (Nat.factorial (k + 1) : ℂ) *
        iteratedDeriv (k + 1) g x) = 0 :=
    Finset.sum_eq_zero fun k _ => by simp
  rw [hsum0, zero_add]
  simp [iteratedDeriv_zero]

theorem aaExt_hasDerivAt_x (N : ℕ) (δ : ℝ) {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (x y : ℝ) :
    HasDerivAt (fun u => aaExt N δ g u y)
      ((∑ r ∈ Finset.range (N + 1),
        (Complex.I * (y : ℂ)) ^ r / (Nat.factorial r : ℂ) * iteratedDeriv (r + 1) g x) *
        (hsCutoff (y / δ) : ℂ)) x := by
  unfold aaExt
  refine HasDerivAt.mul_const ?_ _
  have hterm : ∀ r ∈ Finset.range (N + 1),
      HasDerivAt (fun u => (Complex.I * (y : ℂ)) ^ r / (Nat.factorial r : ℂ) * iteratedDeriv r g u)
        ((Complex.I * (y : ℂ)) ^ r / (Nat.factorial r : ℂ) * iteratedDeriv (r + 1) g x) x := by
    intro r _
    have hcd : ContDiff ℝ ∞ (iteratedDeriv r g) := contDiff_iteratedDeriv_infty hg r
    have hd : HasDerivAt (iteratedDeriv r g) (iteratedDeriv (r + 1) g x) x := by
      rw [iteratedDeriv_succ]
      exact (hcd.differentiable (by simp) x).hasDerivAt
    exact hd.const_mul _
  simpa using HasDerivAt.fun_sum hterm

theorem aaExt_hasDerivAt_y (N : ℕ) {δ : ℝ} (_hδ : 0 < δ) (g : ℝ → ℂ) (x y : ℝ) :
    HasDerivAt (fun v => aaExt N δ g x v)
      ((∑ r ∈ Finset.range N,
        Complex.I * (Complex.I * (y : ℂ)) ^ r / (Nat.factorial r : ℂ) * iteratedDeriv (r + 1) g x) *
        (hsCutoff (y / δ) : ℂ) +
      (∑ r ∈ Finset.range (N + 1),
        (Complex.I * (y : ℂ)) ^ r / (Nat.factorial r : ℂ) * iteratedDeriv r g x) *
        ((deriv hsCutoff (y / δ) / δ : ℝ) : ℂ)) y := by
  unfold aaExt
  have hpoly : HasDerivAt
      (fun v : ℝ => ∑ r ∈ Finset.range (N + 1),
        (Complex.I * (v : ℂ)) ^ r / (Nat.factorial r : ℂ) * iteratedDeriv r g x)
      (∑ r ∈ Finset.range N,
        Complex.I * (Complex.I * (y : ℂ)) ^ r / (Nat.factorial r : ℂ) * iteratedDeriv (r + 1) g x) y := by
    have hsplit : (fun v : ℝ => ∑ r ∈ Finset.range (N + 1),
        (Complex.I * (v : ℂ)) ^ r / (Nat.factorial r : ℂ) * iteratedDeriv r g x) =
        fun v : ℝ => g x + ∑ r ∈ Finset.range N,
          (Complex.I * (v : ℂ)) ^ (r + 1) / (Nat.factorial (r + 1) : ℂ) * iteratedDeriv (r + 1) g x := by
      ext v; rw [Finset.sum_range_succ']; simp [iteratedDeriv_zero, add_comm]
    rw [hsplit]
    have hterm : ∀ r ∈ Finset.range N,
        HasDerivAt (fun v : ℝ => (Complex.I * (v : ℂ)) ^ (r + 1) / (Nat.factorial (r + 1) : ℂ) *
            iteratedDeriv (r + 1) g x)
          (Complex.I * (Complex.I * (y : ℂ)) ^ r / (Nat.factorial r : ℂ) *
            iteratedDeriv (r + 1) g x) y := by
      intro r _
      have hv : HasDerivAt (fun v : ℝ => Complex.I * (v : ℂ)) Complex.I y := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul Complex.I
      have hpow := hv.pow (r + 1)
      have hdiv := hpow.div_const (Nat.factorial (r + 1) : ℂ)
      have hmul := hdiv.mul_const (iteratedDeriv (r + 1) g x)
      refine hmul.congr_deriv ?_
      have hfac : (Nat.factorial (r + 1) : ℂ) = ((r + 1 : ℕ) : ℂ) * (Nat.factorial r : ℂ) := by
        exact_mod_cast Nat.factorial_succ r
      have hrne : ((r + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
      have hfne : (Nat.factorial r : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
      rw [Nat.add_sub_cancel, hfac]
      field_simp [hrne, hfne]
    have hadd := (hasDerivAt_const y (g x)).add (HasDerivAt.fun_sum hterm)
    rw [zero_add] at hadd
    exact hadd
  have hcut : HasDerivAt (fun v : ℝ => (hsCutoff (v / δ) : ℂ))
      ((deriv hsCutoff (y / δ) / δ : ℝ) : ℂ) y := by
    have h1 : HasDerivAt (fun v : ℝ => v / δ) (1 / δ) y := (hasDerivAt_id y).div_const δ
    have h2 : HasDerivAt hsCutoff (deriv hsCutoff (y / δ)) (y / δ) :=
      (hsCutoff_contDiff.differentiable (by simp) (y / δ)).hasDerivAt
    have h3 := (h2.comp y h1).congr_deriv (by ring : deriv hsCutoff (y / δ) * (1 / δ) = deriv hsCutoff (y / δ) / δ)
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y h3
  exact hpoly.mul hcut

/-- Exact algebraic cancellation identity `(1/2)(∂_x (aaExt) + i ∂_y (aaExt)) = aaDbar`. -/
theorem aaExt_dbar_eq (N : ℕ) {δ : ℝ} (hδ : 0 < δ) (g : ℝ → ℂ) (x y : ℝ) :
    let dx := (∑ r ∈ Finset.range (N + 1),
      (Complex.I * (y : ℂ)) ^ r / (Nat.factorial r : ℂ) * iteratedDeriv (r + 1) g x) *
      (hsCutoff (y / δ) : ℂ)
    let dy := (∑ r ∈ Finset.range N,
      Complex.I * (Complex.I * (y : ℂ)) ^ r / (Nat.factorial r : ℂ) * iteratedDeriv (r + 1) g x) *
      (hsCutoff (y / δ) : ℂ) +
      (∑ r ∈ Finset.range (N + 1),
        (Complex.I * (y : ℂ)) ^ r / (Nat.factorial r : ℂ) * iteratedDeriv r g x) *
        ((deriv hsCutoff (y / δ) / δ : ℝ) : ℂ)
    (1 / 2 : ℂ) * (dx + Complex.I * dy) = aaDbar N δ g x y := by
  intro dx dy
  set S1 : ℂ := ∑ r ∈ Finset.range (N + 1),
    (Complex.I * (y : ℂ)) ^ r / (Nat.factorial r : ℂ) * iteratedDeriv (r + 1) g x
  set S2 : ℂ := ∑ r ∈ Finset.range N,
    Complex.I * (Complex.I * (y : ℂ)) ^ r / (Nat.factorial r : ℂ) * iteratedDeriv (r + 1) g x
  set S3 : ℂ := ∑ r ∈ Finset.range (N + 1),
    (Complex.I * (y : ℂ)) ^ r / (Nat.factorial r : ℂ) * iteratedDeriv r g x
  set T_N : ℂ := (Complex.I * (y : ℂ)) ^ N / (Nat.factorial N : ℂ) * iteratedDeriv (N + 1) g x
  set c0 : ℂ := (hsCutoff (y / δ) : ℂ)
  set c1 : ℂ := ((deriv (fun s : ℝ => hsCutoff s) (y / δ) : ℝ) : ℂ)
  have hcancel : S1 + Complex.I * S2 = T_N := by
    dsimp only [S1, S2, T_N]
    rw [Finset.sum_range_succ, Finset.mul_sum]
    have hneg : ∀ r ∈ Finset.range N,
        Complex.I * (Complex.I * (Complex.I * (y : ℂ)) ^ r / (Nat.factorial r : ℂ) *
          iteratedDeriv (r + 1) g x) =
        -((Complex.I * (y : ℂ)) ^ r / (Nat.factorial r : ℂ) * iteratedDeriv (r + 1) g x) := by
      intro r _
      have hI : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
      calc Complex.I * (Complex.I * (Complex.I * (y : ℂ)) ^ r / (Nat.factorial r : ℂ) *
              iteratedDeriv (r + 1) g x)
          = (Complex.I * Complex.I) * ((Complex.I * (y : ℂ)) ^ r / (Nat.factorial r : ℂ) *
              iteratedDeriv (r + 1) g x) := by ring
        _ = -((Complex.I * (y : ℂ)) ^ r / (Nat.factorial r : ℂ) * iteratedDeriv (r + 1) g x) := by
            rw [hI]; ring
    rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib]
    ring
  have hδne : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
  change (1 / 2 : ℂ) * (S1 * c0 + Complex.I * (S2 * c0 + S3 * ((deriv hsCutoff (y / δ) / δ : ℝ) : ℂ))) =
    (1 / 2 : ℂ) * T_N * c0 + Complex.I / (2 * (δ : ℂ)) * S3 * c1
  rw [Complex.ofReal_div]
  change (1 / 2 : ℂ) * (S1 * c0 + Complex.I * (S2 * c0 + S3 * (c1 / (δ : ℂ)))) =
    (1 / 2 : ℂ) * T_N * c0 + Complex.I / (2 * (δ : ℂ)) * S3 * c1
  rw [← hcancel]
  field_simp [hδne]
  ring

theorem aaDbar_eq_zero_of_abs_ge (N : ℕ) {δ : ℝ} (hδ : 0 < δ) (g : ℝ → ℂ) {x y : ℝ}
    (hy : δ ≤ |y|) :
    aaDbar N δ g x y = 0 := by
  have hy1 : 1 ≤ |y / δ| := by
    rw [abs_div, abs_of_pos hδ, one_le_div hδ]; exact hy
  have hc0 : hsCutoff (y / δ) = 0 := hsCutoff_eq_zero_of_abs_ge hy1
  have hd0 : deriv hsCutoff (y / δ) = 0 := by
    have hmin : IsLocalMin hsCutoff (y / δ) :=
      Filter.Eventually.of_forall fun s => by rw [hc0]; exact hsCutoff_nonneg s
    exact hmin.deriv_eq_zero
  simp [aaDbar, hc0, hd0]

theorem aaDbar_eq_first_of_abs_le (N : ℕ) {δ : ℝ} (hδ : 0 < δ) (g : ℝ → ℂ) {x y : ℝ}
    (hy : |y| ≤ δ / 2) :
    aaDbar N δ g x y =
      (1 / 2 : ℂ) * ((Complex.I * (y : ℂ)) ^ N / (Nat.factorial N : ℂ) * iteratedDeriv (N + 1) g x) := by
  have hy_half : |y / δ| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hδ, div_le_iff₀ hδ]; linarith
  have hc1 : hsCutoff (y / δ) = 1 := hsCutoff_eq_one_of_abs_le hy_half
  have hd0 : deriv hsCutoff (y / δ) = 0 := by
    have hmax : IsLocalMax hsCutoff (y / δ) :=
      Filter.Eventually.of_forall fun s => by rw [hc1]; exact hsCutoff_le_one s
    exact hmax.deriv_eq_zero
  simp [aaDbar, hc1, hd0]

private theorem iteratedDeriv_eq_zero_of_abs_ge {M : ℝ} {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    (hsupp : ∀ x : ℝ, M ≤ |x| → g x = 0) :
    ∀ r : ℕ, ∀ x : ℝ, M ≤ |x| → iteratedDeriv r g x = 0 := by
  intro r
  induction r with
  | zero => intro x hx; simpa [iteratedDeriv_zero] using hsupp x hx
  | succ r ih =>
    intro x hx
    rw [iteratedDeriv_succ]
    by_cases hgt : M < |x|
    · have hopen : IsOpen {u : ℝ | M < |u|} := isOpen_lt continuous_const continuous_abs
      have hev : iteratedDeriv r g =ᶠ[𝓝 x] fun _ => 0 :=
        Filter.Eventually.mono (hopen.mem_nhds hgt) fun u hu => ih u hu.le
      rw [hev.deriv_eq, deriv_const]
    · have heq : |x| = M := le_antisymm (not_lt.mp hgt) hx
      have hcont : Continuous (deriv (iteratedDeriv r g)) :=
        (contDiff_deriv_infty (contDiff_iteratedDeriv_infty hg r)).continuous
      let dir : ℝ := if 0 ≤ x then 1 else -1
      have hpath : Tendsto (fun t : ℝ => x + dir * t) (𝓝[>] 0) (𝓝 x) := by
        have h1 : Tendsto (fun t : ℝ => x + dir * t) (𝓝 0) (𝓝 (x + dir * 0)) :=
          (continuous_const.add (continuous_const.mul continuous_id)).continuousAt.tendsto
        simpa using h1.mono_left nhdsWithin_le_nhds
      have hdir := hcont.continuousAt.tendsto.comp hpath
      have hev0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), deriv (iteratedDeriv r g) (x + dir * t) = 0 := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht0 : 0 < t := ht
        have habs : M < |x + dir * t| := by
          dsimp only [dir]
          split_ifs with hx0
          · rw [one_mul, abs_of_nonneg (by linarith), ← abs_of_nonneg hx0, heq]; linarith
          · have hxneg : x < 0 := not_le.mp hx0
            have hneg_x : -x = M := by rwa [abs_of_neg hxneg] at heq
            rw [neg_one_mul, abs_of_neg (by linarith)]; linarith
        have hopen : IsOpen {u : ℝ | M < |u|} := isOpen_lt continuous_const continuous_abs
        have hev : iteratedDeriv r g =ᶠ[𝓝 (x + dir * t)] fun _ => 0 :=
          Filter.Eventually.mono (hopen.mem_nhds habs) fun u hu => ih u hu.le
        rw [hev.deriv_eq, deriv_const]
      exact tendsto_nhds_unique hdir (tendsto_const_nhds.congr' (hev0.mono fun _ h => h.symm))

/-- Helper 1 for Helffer-Sjöstrand: exact 2D FTC identity on a rectangle `[-M, M] × [a, b]`
avoiding the real axis `y = 0`. -/
private theorem helffer_sjostrand_rect {N : ℕ} {δ M a b : ℝ} (hδ : 0 < δ) (hM : 0 < M)
    (hab : a ≤ b) (hnz : ∀ y ∈ Icc a b, y ≠ 0)
    {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hsupp : ∀ x : ℝ, M ≤ |x| → g x = 0) (lam : ℝ) :
    2 * (∫ y in Icc a b, ∫ x in Icc (-M) M,
        aaDbar N δ g x y / ((x : ℂ) + Complex.I * (y : ℂ) - (lam : ℂ))) =
      Complex.I * ∫ x in Icc (-M) M,
        (aaExt N δ g x b / ((x : ℂ) + Complex.I * (b : ℂ) - (lam : ℂ)) -
         aaExt N δ g x a / ((x : ℂ) + Complex.I * (a : ℂ) - (lam : ℂ))) := by
  have hg_zero := iteratedDeriv_eq_zero_of_abs_ge hg hsupp
  have haa_zero_x : ∀ x y : ℝ, M ≤ |x| → aaExt N δ g x y = 0 := fun x y hx => by
    unfold aaExt
    rw [Finset.sum_eq_zero fun r _ => by rw [hg_zero r x hx, mul_zero], zero_mul]
  let Q : ℝ → ℝ → ℂ := fun x y => aaExt N δ g x y / ((x : ℂ) + Complex.I * (y : ℂ) - (lam : ℂ))
  have hdenom_ne : ∀ x y : ℝ, y ≠ 0 → (x : ℂ) + Complex.I * (y : ℂ) - (lam : ℂ) ≠ 0 := by
    intro x y hy0 h0; have him := congrArg Complex.im h0; simp at him; exact hy0 him
  let fx : ℝ → ℝ → ℂ := fun x y =>
    ((∑ r ∈ Finset.range (N + 1),
        (Complex.I * (y : ℂ)) ^ r / (Nat.factorial r : ℂ) * iteratedDeriv (r + 1) g x) *
        (hsCutoff (y / δ) : ℂ)) / ((x : ℂ) + Complex.I * (y : ℂ) - (lam : ℂ)) -
      aaExt N δ g x y / ((x : ℂ) + Complex.I * (y : ℂ) - (lam : ℂ)) ^ 2
  let fy : ℝ → ℝ → ℂ := fun x y =>
    ((∑ r ∈ Finset.range N,
        Complex.I * (Complex.I * (y : ℂ)) ^ r / (Nat.factorial r : ℂ) * iteratedDeriv (r + 1) g x) *
        (hsCutoff (y / δ) : ℂ) +
      (∑ r ∈ Finset.range (N + 1),
        (Complex.I * (y : ℂ)) ^ r / (Nat.factorial r : ℂ) * iteratedDeriv r g x) *
        ((deriv hsCutoff (y / δ) / δ : ℝ) : ℂ)) / ((x : ℂ) + Complex.I * (y : ℂ) - (lam : ℂ)) -
      Complex.I * aaExt N δ g x y / ((x : ℂ) + Complex.I * (y : ℂ) - (lam : ℂ)) ^ 2
  have hQx : ∀ x y : ℝ, y ≠ 0 → HasDerivAt (fun u => Q u y) (fx x y) x := fun x y hy0 => by
    have hd1 := aaExt_hasDerivAt_x N δ hg x y
    have hd2 : HasDerivAt (fun u : ℝ => (u : ℂ) + Complex.I * (y : ℂ) - (lam : ℂ)) 1 x := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).add_const (Complex.I * (y : ℂ))).sub_const (lam : ℂ)
    refine (hd1.div hd2 (hdenom_ne x y hy0)).congr_deriv ?_
    have hne := hdenom_ne x y hy0
    dsimp only [fx]
    field_simp [hne]
  have hQy : ∀ x y : ℝ, y ≠ 0 → HasDerivAt (fun v => Q x v) (fy x y) y := fun x y hy0 => by
    have hd1 := aaExt_hasDerivAt_y N hδ g x y
    have hd2 : HasDerivAt (fun v : ℝ => (x : ℂ) + Complex.I * (v : ℂ) - (lam : ℂ)) Complex.I y := by
      simpa using (((Complex.ofRealCLM.hasDerivAt (x := y)).const_mul Complex.I).const_add (x : ℂ)).sub_const (lam : ℂ)
    refine (hd1.div hd2 (hdenom_ne x y hy0)).congr_deriv ?_
    have hne := hdenom_ne x y hy0
    dsimp only [fy]
    field_simp [hne]
  have hpt_eq : ∀ x y : ℝ, y ≠ 0 →
      2 * (aaDbar N δ g x y / ((x : ℂ) + Complex.I * (y : ℂ) - (lam : ℂ))) =
        fx x y + Complex.I * fy x y := fun x y hy0 => by
    have hdbar := aaExt_dbar_eq N hδ g x y
    have hne := hdenom_ne x y hy0
    set D0 : ℂ := (x : ℂ) + Complex.I * (y : ℂ) - (lam : ℂ)
    set dx0 : ℂ := (∑ r ∈ Finset.range (N + 1),
      (Complex.I * (y : ℂ)) ^ r / (Nat.factorial r : ℂ) * iteratedDeriv (r + 1) g x) *
      (hsCutoff (y / δ) : ℂ)
    set dy0 : ℂ := (∑ r ∈ Finset.range N,
      Complex.I * (Complex.I * (y : ℂ)) ^ r / (Nat.factorial r : ℂ) * iteratedDeriv (r + 1) g x) *
      (hsCutoff (y / δ) : ℂ) +
      (∑ r ∈ Finset.range (N + 1),
        (Complex.I * (y : ℂ)) ^ r / (Nat.factorial r : ℂ) * iteratedDeriv r g x) *
        ((deriv hsCutoff (y / δ) / δ : ℝ) : ℂ)
    set A0 : ℂ := aaExt N δ g x y
    have hdbar' : (1 / 2 : ℂ) * (dx0 + Complex.I * dy0) = aaDbar N δ g x y := hdbar
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    change 2 * (aaDbar N δ g x y / D0) = (dx0 / D0 - A0 / D0 ^ 2) + Complex.I * (dy0 / D0 - Complex.I * A0 / D0 ^ 2)
    rw [← hdbar']
    field_simp [hne]
    linear_combination A0 * hI2
  have hcont_aa : Continuous (fun p : ℝ × ℝ => aaExt N δ g p.1 p.2) := by
    unfold aaExt
    exact (continuous_finset_sum' _ _ fun r _ =>
      ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).pow r |>.div_const _).mul
        ((contDiff_iteratedDeriv_infty hg r).continuous.comp continuous_fst)).mul
      (Complex.continuous_ofReal.comp (hsCutoff_contDiff.continuous.comp (continuous_snd.div_const δ)))
  have hcont_den : ContinuousOn (fun p : ℝ × ℝ => ((p.1 : ℂ) + Complex.I * (p.2 : ℂ) - (lam : ℂ))⁻¹)
      (Icc (-M) M ×ˢ Icc a b) :=
    ContinuousOn.inv₀
      (((Complex.continuous_ofReal.comp continuous_fst).add
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).sub continuous_const).continuousOn
      fun p hp => hdenom_ne p.1 p.2 (hnz p.2 hp.2)
  have hfx_cont : ContinuousOn (fun p : ℝ × ℝ => fx p.1 p.2) (Icc (-M) M ×ˢ Icc a b) := by
    have hnum : Continuous (fun p : ℝ × ℝ =>
        (∑ r ∈ Finset.range (N + 1),
          (Complex.I * (p.2 : ℂ)) ^ r / (Nat.factorial r : ℂ) * iteratedDeriv (r + 1) g p.1) *
          (hsCutoff (p.2 / δ) : ℂ)) :=
      (continuous_finset_sum' _ _ fun r _ =>
        ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).pow r |>.div_const _).mul
          ((contDiff_iteratedDeriv_infty hg (r + 1)).continuous.comp continuous_fst)).mul
        (Complex.continuous_ofReal.comp (hsCutoff_contDiff.continuous.comp (continuous_snd.div_const δ)))
    exact ((hnum.continuousOn.mul hcont_den).sub (hcont_aa.continuousOn.mul (hcont_den.pow 2))).congr
      fun p _ => by simp [fx, div_eq_mul_inv, inv_pow]
  have hfy_cont : ContinuousOn (fun p : ℝ × ℝ => fy p.1 p.2) (Icc (-M) M ×ˢ Icc a b) := by
    have hnum : Continuous (fun p : ℝ × ℝ =>
        (∑ r ∈ Finset.range N,
          Complex.I * (Complex.I * (p.2 : ℂ)) ^ r / (Nat.factorial r : ℂ) * iteratedDeriv (r + 1) g p.1) *
          (hsCutoff (p.2 / δ) : ℂ) +
        (∑ r ∈ Finset.range (N + 1),
          (Complex.I * (p.2 : ℂ)) ^ r / (Nat.factorial r : ℂ) * iteratedDeriv r g p.1) *
          ((deriv hsCutoff (p.2 / δ) / δ : ℝ) : ℂ)) :=
      ((continuous_finset_sum' _ _ fun r _ =>
        ((continuous_const.mul ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).pow r))
          |>.div_const _).mul ((contDiff_iteratedDeriv_infty hg (r + 1)).continuous.comp continuous_fst)).mul
        (Complex.continuous_ofReal.comp (hsCutoff_contDiff.continuous.comp (continuous_snd.div_const δ)))).add
        ((continuous_finset_sum' _ _ fun r _ =>
          ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).pow r |>.div_const _).mul
            ((contDiff_iteratedDeriv_infty hg r).continuous.comp continuous_fst)).mul
          (Complex.continuous_ofReal.comp
            (((contDiff_deriv_infty hsCutoff_contDiff).continuous.comp
              (continuous_snd.div_const δ)).div_const δ)))
    exact ((hnum.continuousOn.mul hcont_den).sub
      (((continuousOn_const (c := Complex.I)).mul hcont_aa.continuousOn).mul (hcont_den.pow 2))).congr
      fun p _ => by simp only [fy, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, div_eq_mul_inv, inv_pow, mul_assoc]
  have hfx_zero : ∀ y ∈ Icc a b, (∫ x in Icc (-M) M, fx x y) = 0 := fun y hy => by
    rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le (by linarith : -M ≤ M)]
    have hcont_x : ContinuousOn (fun x => fx x y) (Icc (-M) M) :=
      ContinuousOn.comp (f := fun x : ℝ => (x, y)) (g := fun p : ℝ × ℝ => fx p.1 p.2)
        hfx_cont (continuous_id.prodMk continuous_const).continuousOn (fun x hx => ⟨hx, hy⟩)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith : -M ≤ M)
      (fun x _ => (hQx x y (hnz y hy)).continuousAt.continuousWithinAt)
      (fun x _ => hQx x y (hnz y hy))
      (hcont_x.intervalIntegrable_of_Icc (by linarith))
    rw [hftc]
    have hQ1 : Q M y = 0 := by simp [Q, haa_zero_x M y (by rw [abs_of_pos hM])]
    have hQ2 : Q (-M) y = 0 := by simp [Q, haa_zero_x (-M) y (by rw [abs_neg, abs_of_pos hM])]
    rw [hQ1, hQ2, sub_self]
  have hfy_int : ∀ x ∈ Icc (-M) M, (∫ y in Icc a b, fy x y) = Q x b - Q x a := fun x hx => by
    rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le hab]
    have hcont_y : ContinuousOn (fun y => fy x y) (Icc a b) :=
      ContinuousOn.comp (f := fun y : ℝ => (x, y)) (g := fun p : ℝ × ℝ => fy p.1 p.2)
        hfy_cont (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨hx, hy⟩)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (fun y hy => (hQy x y (hnz y hy)).continuousAt.continuousWithinAt)
      (fun y hy => hQy x y (hnz y (Ioo_subset_Icc_self hy)))
      (hcont_y.intervalIntegrable_of_Icc hab)
  have hfy_prod_int : Integrable (Function.uncurry (fun y x => fy x y))
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc (-M) M))) := by
    have h1 : IntegrableOn (fun p : ℝ × ℝ => fy p.2 p.1) (Icc a b ×ˢ Icc (-M) M) (volume.prod volume) :=
      (ContinuousOn.comp (s := Icc a b ×ˢ Icc (-M) M) (f := Prod.swap) (g := fun p : ℝ × ℝ => fy p.1 p.2)
        hfy_cont continuous_swap.continuousOn fun p hp => ⟨hp.2, hp.1⟩).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    rw [Measure.prod_restrict]
    exact h1
  have hfx_int_y : ∀ y ∈ Icc a b, IntegrableOn (fun x => fx x y) (Icc (-M) M) := fun y hy =>
    (hfx_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx => ⟨hx, hy⟩).integrableOn_compact isCompact_Icc
  have hfy_int_y : ∀ y ∈ Icc a b, IntegrableOn (fun x => fy x y) (Icc (-M) M) := fun y hy =>
    (hfy_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx => ⟨hx, hy⟩).integrableOn_compact isCompact_Icc
  have hrew : 2 * (∫ y in Icc a b, ∫ x in Icc (-M) M,
        aaDbar N δ g x y / ((x : ℂ) + Complex.I * (y : ℂ) - (lam : ℂ))) =
      ∫ y in Icc a b, ∫ x in Icc (-M) M, (fx x y + Complex.I * fy x y) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun x _ => hpt_eq x y (hnz y hy)
  rw [hrew]
  have hdrop_fx : (∫ y in Icc a b, ∫ x in Icc (-M) M, (fx x y + Complex.I * fy x y)) =
      Complex.I * ∫ y in Icc a b, ∫ x in Icc (-M) M, fy x y := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
    rw [integral_add (hfx_int_y y hy) ((hfy_int_y y hy).const_mul _),
      hfx_zero y hy, zero_add, integral_const_mul]
  rw [hdrop_fx, integral_integral_swap hfy_prod_int]
  congr 1
  exact setIntegral_congr_fun measurableSet_Icc hfy_int

/-- Helper 2 for Helffer-Sjöstrand: Poisson kernel limit `∫_{-M}^M g(x) * (-2 ε)/((x - lam)² + ε²) → -2 π g(lam)`. -/
private theorem helffer_sjostrand_poisson {M : ℝ} (hM : 0 < M) {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    (hsupp : ∀ x : ℝ, M ≤ |x| → g x = 0) (lam : ℝ) :
    Tendsto (fun ε : ℝ =>
        ∫ x in Icc (-M) M, g x * (((-2 * ε) / ((x - lam) ^ 2 + ε ^ 2) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (-2 * (Real.pi : ℂ) * g lam)) := by
  have hsub_eq : ∀ ε : ℝ, 0 < ε →
      (∫ x in Icc (-M) M, g x * (((-2 * ε) / ((x - lam) ^ 2 + ε ^ 2) : ℝ) : ℂ)) =
      ((-2 : ℝ) : ℂ) * ∫ u : ℝ, g (lam + ε * u) * (((1 + u ^ 2)⁻¹ : ℝ) : ℂ) := by
    intro ε hε
    have hfull : (∫ x in Icc (-M) M, g x * (((-2 * ε) / ((x - lam) ^ 2 + ε ^ 2) : ℝ) : ℂ)) =
        ∫ x : ℝ, g x * (((-2 * ε) / ((x - lam) ^ 2 + ε ^ 2) : ℝ) : ℂ) := by
      rw [← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ Icc (-M) M
      · simp [hx]
      · simp only [Set.indicator_of_notMem hx]
        have hxM : M ≤ |x| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hx
          rcases hx with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        rw [hsupp x hxM, zero_mul]
    rw [hfull]
    have htr := (integral_add_left_eq_self (μ := volume)
      (fun x : ℝ => g x * (((-2 * ε) / ((x - lam) ^ 2 + ε ^ 2) : ℝ) : ℂ)) lam).symm
    rw [htr]
    have hsc := (Measure.integral_comp_mul_left
      (fun y : ℝ => g (lam + y) * (((-2 * ε) / ((lam + y - lam) ^ 2 + ε ^ 2) : ℝ) : ℂ)) ε).symm
    rw [abs_of_pos (inv_pos.mpr hε), inv_smul_eq_iff₀ hε.ne'] at hsc
    rw [hsc, Complex.real_smul, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    have hden : (0 : ℝ) < 1 + u ^ 2 := by positivity
    have halg : ε * ((-2 * ε) / ((lam + ε * u - lam) ^ 2 + ε ^ 2)) = (-2) * (1 + u ^ 2)⁻¹ := by
      field_simp [hε.ne', hden.ne']; ring
    have halgC : (ε : ℂ) * (((-2 * ε) / ((lam + ε * u - lam) ^ 2 + ε ^ 2) : ℝ) : ℂ) =
        ((-2 : ℝ) : ℂ) * (((1 + u ^ 2)⁻¹ : ℝ) : ℂ) := by
      exact_mod_cast halg
    calc (ε : ℂ) * (g (lam + ε * u) * (((-2 * ε) / ((lam + ε * u - lam) ^ 2 + ε ^ 2) : ℝ) : ℂ))
        = g (lam + ε * u) * ((ε : ℂ) * (((-2 * ε) / ((lam + ε * u - lam) ^ 2 + ε ^ 2) : ℝ) : ℂ)) := by ring
      _ = ((-2 : ℝ) : ℂ) * (g (lam + ε * u) * (((1 + u ^ 2)⁻¹ : ℝ) : ℂ)) := by rw [halgC]; ring
  obtain ⟨Cg, hCg⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn hg.continuous.continuousOn
  have hg_bdd : ∀ x : ℝ, ‖g x‖ ≤ max Cg 0 := fun x => by
    by_cases hx : M ≤ |x|
    · rw [hsupp x hx, norm_zero]; exact le_max_right _ _
    · exact (hCg x (abs_le.mp (le_of_not_ge hx))).trans (le_max_left _ _)
  have hdom_u : Tendsto (fun ε : ℝ => ∫ u : ℝ, g (lam + ε * u) * (((1 + u ^ 2)⁻¹ : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (∫ u : ℝ, g lam * (((1 + u ^ 2)⁻¹ : ℝ) : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u => max Cg 0 * (1 + u ^ 2)⁻¹) ?_ ?_ (integrable_inv_one_add_sq.const_mul _) ?_
    · exact Eventually.of_forall fun ε =>
        ((hg.continuous.comp (continuous_const.add (continuous_const.mul continuous_id))).mul
          (Complex.continuous_ofReal.comp ((continuous_const.add (continuous_id.pow 2)).inv₀
            fun u => (by positivity : (0 : ℝ) < 1 + u ^ 2).ne'))).aestronglyMeasurable
    · exact Eventually.of_forall fun ε => Eventually.of_forall fun u => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right (hg_bdd _) (by positivity)
    · refine Eventually.of_forall fun u => ?_
      have ht : Tendsto (fun ε : ℝ => lam + ε * u) (𝓝[>] 0) (𝓝 lam) := by
        have h1 : Tendsto (fun ε : ℝ => lam + ε * u) (𝓝 0) (𝓝 (lam + 0 * u)) :=
          (continuous_const.add (continuous_id.mul continuous_const)).continuousAt.tendsto
        simpa using h1.mono_left nhdsWithin_le_nhds
      exact (hg.continuous.continuousAt.tendsto.comp ht).mul tendsto_const_nhds
  have hlim_val : ((-2 : ℝ) : ℂ) * (∫ u : ℝ, g lam * (((1 + u ^ 2)⁻¹ : ℝ) : ℂ)) =
      -2 * (Real.pi : ℂ) * g lam := by
    rw [integral_const_mul]
    have hpi_int : (∫ u : ℝ, (1 + u ^ 2)⁻¹) = Real.pi := by
      have h1 := integral_of_hasDerivAt_of_tendsto
        (fun u => by simpa [one_div] using Real.hasDerivAt_arctan u)
        integrable_inv_one_add_sq
        (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds)
        (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds)
      linarith
    have hof := Complex.ofRealCLM.integral_comp_comm integrable_inv_one_add_sq
    rw [hpi_int] at hof
    change ((-2 : ℝ) : ℂ) * (g lam * ∫ u : ℝ, Complex.ofRealCLM ((1 + u ^ 2)⁻¹)) = _
    rw [hof]
    change ((-2 : ℝ) : ℂ) * (g lam * (Real.pi : ℂ)) = -2 * (Real.pi : ℂ) * g lam
    push_cast; ring
  rw [← hlim_val]
  refine (hdom_u.const_mul ((-2 : ℝ) : ℂ)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (hsub_eq ε hε).symm

/-- Helper 3 for Helffer-Sjöstrand: `|x - lam|^{-1/2}` is integrable on `[-M, M]`. -/
private theorem integrableOn_abs_sub_neg_half (M lam : ℝ) :
    IntegrableOn (fun x : ℝ => |x - lam| ^ (-(1 / 2 : ℝ))) (Icc (-M) M) := by
  let R : ℝ := |M| + |lam| + 1
  have hR : 0 < R := by dsimp only [R]; linarith [abs_nonneg M, abs_nonneg lam]
  have hpos_int : IntegrableOn (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) (Icc 0 R) := by
    have h1 : IntegrableOn (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) (Ioc 0 R) :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : -(1 : ℝ) < -(1 / 2 : ℝ))).1
    exact h1.congr_set_ae Ioc_ae_eq_Icc.symm
  have hneg_int : IntegrableOn (fun u : ℝ => (-u) ^ (-(1 / 2 : ℝ))) (Icc (-R) 0) := by
    have h1 : Integrable (Set.indicator (Icc 0 R) (fun u : ℝ => u ^ (-(1 / 2 : ℝ)))) :=
      hpos_int.integrable_indicator measurableSet_Icc
    have h2 := h1.comp_neg
    rw [← integrable_indicator_iff measurableSet_Icc]
    refine h2.congr (Eventually.of_forall fun u => ?_)
    by_cases hu : u ∈ Icc (-R) 0
    · have hu' : -u ∈ Icc 0 R := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      simp [hu, hu']
    · have hu' : -u ∉ Icc 0 R := fun h => hu ⟨by linarith [h.2], by linarith [h.1]⟩
      simp [hu, hu']
  have habs_int : Integrable (Set.indicator (Icc (-R) R) (fun u : ℝ => |u| ^ (-(1 / 2 : ℝ)))) := by
    rw [integrable_indicator_iff measurableSet_Icc]
    have hunion : Icc (-R) R = Icc (-R) 0 ∪ Icc 0 R := (Icc_union_Icc_eq_Icc (by linarith) hR.le).symm
    rw [hunion]
    refine IntegrableOn.union ?_ ?_
    · exact hneg_int.congr_fun (fun u hu => by rw [abs_of_nonpos hu.2]) measurableSet_Icc
    · exact hpos_int.congr_fun (fun u hu => by rw [abs_of_nonneg hu.1]) measurableSet_Icc
  have hshift := habs_int.comp_sub_right lam
  have hsub : Icc (-M) M ⊆ {x : ℝ | x - lam ∈ Icc (-R) R} := fun x hx => by
    dsimp only [mem_ofPred_eq, mem_Icc, R]
    constructor <;> linarith [hx.1, hx.2, neg_abs_le M, le_abs_self M, neg_abs_le lam, le_abs_self lam]
  refine (hshift.integrableOn (s := Icc (-M) M)).congr_fun (fun x hx => ?_) measurableSet_Icc
  have hmem : x - lam ∈ Icc (-R) R := hsub hx
  exact Set.indicator_of_mem hmem (fun u : ℝ => |u| ^ (-(1 / 2 : ℝ)))

/-- Exact Cauchy-Pompeiu / Helffer-Sjöstrand representation on `ℝ` for ANY compactly supported
`C^∞` function `g : ℝ → ℂ` and any `N ≥ 1`, `δ > 0`:
`g lam = -(1 / π) ∫ y : ℝ, ∫ x : ℝ, aaDbar N δ g x y / ((x : ℂ) + I * y - lam)`. -/
theorem helffer_sjostrand_real {N : ℕ} (hN : 1 ≤ N) {δ M : ℝ} (hδ : 0 < δ) (hM : 0 < M)
    {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hsupp : ∀ x : ℝ, M ≤ |x| → g x = 0) (lam : ℝ) :
    g lam = -(Real.pi : ℂ)⁻¹ *
      ∫ y : ℝ, ∫ x : ℝ, aaDbar N δ g x y / ((x : ℂ) + Complex.I * (y : ℂ) - (lam : ℂ)) := by
  have hg_zero := iteratedDeriv_eq_zero_of_abs_ge hg hsupp
  have hdbar_zero_x : ∀ x y : ℝ, M ≤ |x| → aaDbar N δ g x y = 0 := fun x y hx => by
    unfold aaDbar
    rw [hg_zero (N + 1) x hx, mul_zero, mul_zero, zero_mul, zero_add,
      Finset.sum_eq_zero fun r _ => by rw [hg_zero r x hx, mul_zero], mul_zero, zero_mul]
  have hcont_dbar : Continuous (fun p : ℝ × ℝ => aaDbar N δ g p.1 p.2) := by
    unfold aaDbar
    have h1 : Continuous (fun p : ℝ × ℝ => iteratedDeriv (N + 1) g p.1) :=
      (contDiff_iteratedDeriv_infty hg (N + 1)).continuous.comp continuous_fst
    have h2 : Continuous (fun p : ℝ × ℝ => ∑ r ∈ Finset.range (N + 1),
        (Complex.I * (p.2 : ℂ)) ^ r / (Nat.factorial r : ℂ) * iteratedDeriv r g p.1) :=
      continuous_finset_sum' _ _ fun r _ =>
        ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).pow r |>.div_const _).mul
          ((contDiff_iteratedDeriv_infty hg r).continuous.comp continuous_fst)
    have h3 : Continuous (fun p : ℝ × ℝ => (hsCutoff (p.2 / δ) : ℂ)) :=
      Complex.continuous_ofReal.comp (hsCutoff_contDiff.continuous.comp (continuous_snd.div_const δ))
    have h4 : Continuous (fun p : ℝ × ℝ => ((deriv (fun s : ℝ => hsCutoff s) (p.2 / δ) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((contDiff_deriv_infty hsCutoff_contDiff).continuous.comp (continuous_snd.div_const δ))
    exact ((continuous_const.mul (((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).pow N
      |>.div_const _).mul h1)).mul h3).add ((continuous_const.mul h2).mul h4)
  have hcont_aa : Continuous (fun p : ℝ × ℝ => aaExt N δ g p.1 p.2) := by
    unfold aaExt
    exact (continuous_finset_sum' _ _ fun r _ =>
      ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).pow r |>.div_const _).mul
        ((contDiff_iteratedDeriv_infty hg r).continuous.comp continuous_fst)).mul
      (Complex.continuous_ofReal.comp (hsCutoff_contDiff.continuous.comp (continuous_snd.div_const δ)))
  -- Uniform bound ‖aaDbar N δ g x y‖ ≤ C_dbar * |y|
  obtain ⟨K_top, hK_top⟩ := ((isCompact_Icc (a := -M) (b := M)).prod
    (isCompact_Icc (a := -δ) (b := δ))).exists_bound_of_continuousOn hcont_dbar.continuousOn
  obtain ⟨K_gN1, hK_gN1⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn
    (contDiff_iteratedDeriv_infty hg (N + 1)).continuous.continuousOn
  let C_dbar : ℝ := max (max K_top 0 / (δ / 2)) (max K_gN1 0 * (δ / 2) ^ (N - 1) + 1)
  have hCdbar_nn : 0 ≤ C_dbar := le_trans (by positivity) (le_max_right _ _)
  have hdbar_lip : ∀ x y : ℝ, ‖aaDbar N δ g x y‖ ≤ C_dbar * |y| := by
    intro x y
    by_cases hxM : M ≤ |x|
    · rw [hdbar_zero_x x y hxM, norm_zero]; positivity
    · by_cases hyδ : δ ≤ |y|
      · rw [aaDbar_eq_zero_of_abs_ge N hδ g hyδ, norm_zero]; positivity
      · have hxI : x ∈ Icc (-M) M := abs_le.mp (le_of_not_ge hxM)
        have hyI : y ∈ Icc (-δ) δ := abs_le.mp (le_of_not_ge hyδ)
        by_cases hyh : |y| ≤ δ / 2
        · rw [aaDbar_eq_first_of_abs_le N hδ g hyh, norm_mul, norm_mul,
            norm_div ((Complex.I * (y : ℂ)) ^ N) (Nat.factorial N : ℂ), norm_pow,
            norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          have h12 : ‖(1 / 2 : ℂ)‖ ≤ 1 := by norm_num
          have hfac : (1 : ℝ) ≤ ‖(Nat.factorial N : ℂ)‖ := by
            rw [Complex.norm_natCast]; exact_mod_cast Nat.factorial_pos N
          have hpow : |y| ^ N = |y| ^ (N - 1) * |y| := by
            cases N with
            | zero => omega
            | succ n => simp [pow_succ]
          have hpow_le : |y| ^ (N - 1) ≤ (δ / 2) ^ (N - 1) :=
            pow_le_pow_left₀ (abs_nonneg y) hyh (N - 1)
          have hgn : ‖iteratedDeriv (N + 1) g x‖ ≤ max K_gN1 0 := (hK_gN1 x hxI).trans (le_max_left _ _)
          have hdiv : |y| ^ N / ‖(Nat.factorial N : ℂ)‖ ≤ |y| ^ N := div_le_self (by positivity) hfac
          have hC2 : max K_gN1 0 * (δ / 2) ^ (N - 1) ≤ C_dbar :=
            (by linarith : max K_gN1 0 * (δ / 2) ^ (N - 1) ≤ max K_gN1 0 * (δ / 2) ^ (N - 1) + 1).trans
              (le_max_right _ _)
          calc ‖(1 / 2 : ℂ)‖ * (|y| ^ N / ‖(Nat.factorial N : ℂ)‖ * ‖iteratedDeriv (N + 1) g x‖)
              ≤ 1 * (|y| ^ N * max K_gN1 0) :=
                mul_le_mul h12 (mul_le_mul hdiv hgn (norm_nonneg _) (by positivity)) (by positivity) zero_le_one
            _ = max K_gN1 0 * |y| ^ (N - 1) * |y| := by rw [one_mul, hpow]; ring
            _ ≤ max K_gN1 0 * (δ / 2) ^ (N - 1) * |y| :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (le_max_right _ _)) (abs_nonneg y)
            _ ≤ C_dbar * |y| := mul_le_mul_of_nonneg_right hC2 (abs_nonneg y)
        · have hygt : δ / 2 < |y| := not_le.mp hyh
          have htop : ‖aaDbar N δ g x y‖ ≤ max K_top 0 :=
            (hK_top (x, y) ⟨hxI, hyI⟩).trans (le_max_left K_top 0)
          have hC1 : max K_top 0 / (δ / 2) ≤ C_dbar := le_max_left _ _
          have h1 : max K_top 0 ≤ (max K_top 0 / (δ / 2)) * |y| := by
            rw [div_mul_eq_mul_div, le_div_iff₀ (half_pos hδ)]
            exact mul_le_mul_of_nonneg_left hygt.le (le_max_right _ _)
          exact htop.trans (h1.trans (mul_le_mul_of_nonneg_right hC1 (abs_nonneg y)))
  -- Strip identity for 0 < ε < δ from two applications of helffer_sjostrand_rect
  have hstrip : ∀ ε : ℝ, 0 < ε → ε < δ →
      2 * ((∫ y in Icc ε δ, ∫ x in Icc (-M) M,
            aaDbar N δ g x y / ((x : ℂ) + Complex.I * (y : ℂ) - (lam : ℂ))) +
          (∫ y in Icc (-δ) (-ε), ∫ x in Icc (-M) M,
            aaDbar N δ g x y / ((x : ℂ) + Complex.I * (y : ℂ) - (lam : ℂ)))) =
      Complex.I * ∫ x in Icc (-M) M,
        (aaExt N δ g x (-ε) / ((x : ℂ) - Complex.I * (ε : ℂ) - (lam : ℂ)) -
         aaExt N δ g x ε / ((x : ℂ) + Complex.I * (ε : ℂ) - (lam : ℂ))) := by
    intro ε hε hεδ
    have hpos_r := helffer_sjostrand_rect (N := N) hδ hM hεδ.le (fun y hy => by linarith [hy.1]) hg hsupp lam
    have hneg_r := helffer_sjostrand_rect (N := N) hδ hM (by linarith : -δ ≤ -ε)
      (fun y hy => by linarith [hy.2]) hg hsupp lam
    have htop0 : ∀ x, aaExt N δ g x δ = 0 := fun x => by
      simp only [aaExt]
      rw [div_self hδ.ne', hsCutoff_eq_zero_of_abs_ge (by norm_num)]
      simp
    have hbot0 : ∀ x, aaExt N δ g x (-δ) = 0 := fun x => by
      simp only [aaExt]
      rw [neg_div, div_self hδ.ne', hsCutoff_eq_zero_of_abs_ge (by norm_num)]
      simp
    have hden_ne : ∀ y : ℝ, y ≠ 0 → ∀ x : ℝ, (x : ℂ) + Complex.I * (y : ℂ) - (lam : ℂ) ≠ 0 :=
      fun y hy x h0 => by have := congrArg Complex.im h0; simp at this; exact hy this
    have hQ_int : ∀ y : ℝ, y ≠ 0 →
        IntegrableOn (fun x => aaExt N δ g x y / ((x : ℂ) + Complex.I * (y : ℂ) - (lam : ℂ))) (Icc (-M) M) :=
      fun y hy =>
        ((hcont_aa.comp (continuous_id.prodMk continuous_const)).div
          (((Complex.continuous_ofReal).add continuous_const).sub continuous_const)
          (hden_ne y hy)).continuousOn.integrableOn_compact isCompact_Icc
    rw [mul_add, hpos_r, hneg_r, ← mul_add]
    congr 1
    have hi1 : IntegrableOn (fun x =>
        aaExt N δ g x δ / ((x : ℂ) + Complex.I * (δ : ℂ) - (lam : ℂ)) -
        aaExt N δ g x ε / ((x : ℂ) + Complex.I * (ε : ℂ) - (lam : ℂ))) (Icc (-M) M) :=
      (hQ_int δ hδ.ne').sub (hQ_int ε hε.ne')
    have hi2 : IntegrableOn (fun x =>
        aaExt N δ g x (-ε) / ((x : ℂ) + Complex.I * ((-ε : ℝ) : ℂ) - (lam : ℂ)) -
        aaExt N δ g x (-δ) / ((x : ℂ) + Complex.I * ((-δ : ℝ) : ℂ) - (lam : ℂ))) (Icc (-M) M) :=
      (hQ_int (-ε) (neg_ne_zero.mpr hε.ne')).sub (hQ_int (-δ) (neg_ne_zero.mpr hδ.ne'))
    rw [← integral_add hi1 hi2]
    refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
    rw [htop0 x, hbot0 x]
    simp only [zero_div, zero_sub, sub_zero, Complex.ofReal_neg, mul_neg]
    ring
  -- Full 2D integrability
  have hint_full : Integrable (fun p : ℝ × ℝ =>
      aaDbar N δ g p.1 p.2 / ((p.1 : ℂ) + Complex.I * (p.2 : ℂ) - (lam : ℂ))) := by
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ =>
        aaDbar N δ g p.1 p.2 / ((p.1 : ℂ) + Complex.I * (p.2 : ℂ) - (lam : ℂ))) volume :=
      (hcont_dbar.measurable.div (((Complex.continuous_ofReal.comp continuous_fst).add
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).sub continuous_const).measurable).aestronglyMeasurable
    have hbox_int : Integrable (Set.indicator (Icc (-M) M ×ˢ Icc (-δ) δ) (fun _ : ℝ × ℝ => C_dbar)) :=
      (integrableOn_const (by
        rw [Measure.volume_eq_prod, Measure.prod_prod]
        exact ENNReal.mul_ne_top (by simp) (by simp))).integrable_indicator
        (measurableSet_Icc.prod measurableSet_Icc)
    refine hbox_int.mono' hmeas (Eventually.of_forall fun p => ?_)
    by_cases hp : p ∈ Icc (-M) M ×ˢ Icc (-δ) δ
    · rw [Set.indicator_of_mem hp]
      by_cases hy0 : p.2 = 0
      · rw [hy0]
        have h0 : aaDbar N δ g p.1 0 = 0 := by
          have := hdbar_lip p.1 0; simp at this; exact this
        rw [h0, zero_div, norm_zero]; exact hCdbar_nn
      · rw [norm_div]
        have hden : |p.2| ≤ ‖(p.1 : ℂ) + Complex.I * (p.2 : ℂ) - (lam : ℂ)‖ := by
          have h1 := Complex.abs_im_le_norm ((p.1 : ℂ) + Complex.I * (p.2 : ℂ) - (lam : ℂ))
          simpa using h1
        exact (div_le_div₀ (by positivity) (hdbar_lip p.1 p.2) (abs_pos.mpr hy0) hden).trans
          (by rw [mul_div_cancel_right₀ _ (abs_ne_zero.mpr hy0)])
    · rw [Set.indicator_of_notMem hp]
      have h0 : aaDbar N δ g p.1 p.2 = 0 := by
        simp only [mem_prod, mem_Icc, not_and_or, not_le] at hp
        rcases hp with (h1 | h2) | (h3 | h4)
        · exact hdbar_zero_x p.1 p.2 (by rw [abs_of_neg (by linarith)]; linarith)
        · exact hdbar_zero_x p.1 p.2 (by rw [abs_of_pos (by linarith)]; linarith)
        · exact aaDbar_eq_zero_of_abs_ge N hδ g (by rw [abs_of_neg (by linarith)]; linarith)
        · exact aaDbar_eq_zero_of_abs_ge N hδ g (by rw [abs_of_pos (by linarith)]; linarith)
      rw [h0, zero_div, norm_zero]
  -- LHS limit as ε → 0⁺
  have hLHS_lim : Tendsto (fun ε : ℝ =>
      2 * ((∫ y in Icc ε δ, ∫ x in Icc (-M) M,
            aaDbar N δ g x y / ((x : ℂ) + Complex.I * (y : ℂ) - (lam : ℂ))) +
          (∫ y in Icc (-δ) (-ε), ∫ x in Icc (-M) M,
            aaDbar N δ g x y / ((x : ℂ) + Complex.I * (y : ℂ) - (lam : ℂ)))))
      (𝓝[>] 0)
      (𝓝 (2 * ∫ y : ℝ, ∫ x : ℝ, aaDbar N δ g x y / ((x : ℂ) + Complex.I * (y : ℂ) - (lam : ℂ)))) := by
    let F_y : ℝ → ℂ := fun y => ∫ x : ℝ, aaDbar N δ g x y / ((x : ℂ) + Complex.I * (y : ℂ) - (lam : ℂ))
    have hFy_int : Integrable F_y := hint_full.swap.integral_prod_left
    have hFy_eq : ∀ y : ℝ, (∫ x in Icc (-M) M, aaDbar N δ g x y / ((x : ℂ) + Complex.I * (y : ℂ) - (lam : ℂ))) = F_y y := by
      intro y
      rw [← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ Icc (-M) M
      · simp [hx]
      · simp only [Set.indicator_of_notMem hx]
        have hxM : M ≤ |x| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hx
          rcases hx with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        rw [hdbar_zero_x x y hxM, zero_div]
    have hFy_zero_out : ∀ y : ℝ, δ ≤ |y| → F_y y = 0 := fun y hy => by
      dsimp only [F_y]
      exact integral_eq_zero_of_ae (Eventually.of_forall fun x => by
        simp [aaDbar_eq_zero_of_abs_ge N hδ g hy])
    simp_rw [hFy_eq]
    refine Tendsto.const_mul 2 ?_
    have h_eq_ind : ∀ ε : ℝ, 0 < ε → ε < δ →
        (∫ y in Icc ε δ, F_y y) + (∫ y in Icc (-δ) (-ε), F_y y) =
          ∫ y : ℝ, (Icc (-δ) (-ε) ∪ Icc ε δ).indicator F_y y := fun ε hε hεδ => by
      rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc,
        ← integral_add (hFy_int.indicator measurableSet_Icc) (hFy_int.indicator measurableSet_Icc)]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases h1 : y ∈ Icc ε δ
      · have h2 : y ∉ Icc (-δ) (-ε) := fun h => by linarith [h.2, h1.1]
        simp [h1, h2]
      · by_cases h2 : y ∈ Icc (-δ) (-ε)
        · simp [h1, h2]
        · simp [h1, h2]
    have hdom : Tendsto (fun ε : ℝ => ∫ y : ℝ, (Icc (-δ) (-ε) ∪ Icc ε δ).indicator F_y y)
        (𝓝[>] 0) (𝓝 (∫ y : ℝ, F_y y)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖F_y y‖) ?_ ?_ hFy_int.norm ?_
      · exact Eventually.of_forall fun ε =>
          (hFy_int.indicator (measurableSet_Icc.union measurableSet_Icc)).aestronglyMeasurable
      · exact Eventually.of_forall fun ε => Eventually.of_forall fun y => by
          by_cases hy : y ∈ Icc (-δ) (-ε) ∪ Icc ε δ <;> simp [hy]
      · have hne0 : ∀ᵐ y : ℝ, y ≠ 0 := by rw [ae_iff]; simp
        filter_upwards [hne0] with y hy0
        by_cases hyδ : δ ≤ |y|
        · rw [hFy_zero_out y hyδ]
          exact tendsto_const_nhds.congr' (Eventually.of_forall fun ε => by
            by_cases hm : y ∈ Icc (-δ) (-ε) ∪ Icc ε δ <;> simp [hm, hFy_zero_out y hyδ])
        · have hy_lt : |y| < δ := not_le.mp hyδ
          have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), y ∈ Icc (-δ) (-ε) ∪ Icc ε δ := by
            filter_upwards [Ioo_mem_nhdsGT (abs_pos.mpr hy0)] with ε hε
            rcases lt_or_gt_of_ne hy0 with hneg | hpos
            · left; exact ⟨by linarith [(abs_lt.mp hy_lt).1], by rw [abs_of_neg hneg] at hε; linarith [hε.2]⟩
            · right; exact ⟨by rw [abs_of_pos hpos] at hε; linarith [hε.2], by linarith [(abs_lt.mp hy_lt).2]⟩
          exact tendsto_const_nhds.congr' (hev.mono fun ε hε => by simp [hε])
    refine hdom.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    exact (h_eq_ind ε hε.1 hε.2).symm
  -- RHS limit as ε → 0⁺
  have hRHS_lim : Tendsto (fun ε : ℝ =>
      Complex.I * ∫ x in Icc (-M) M,
        (aaExt N δ g x (-ε) / ((x : ℂ) - Complex.I * (ε : ℂ) - (lam : ℂ)) -
         aaExt N δ g x ε / ((x : ℂ) + Complex.I * (ε : ℂ) - (lam : ℂ))))
      (𝓝[>] 0) (𝓝 (-2 * (Real.pi : ℂ) * g lam)) := by
    obtain ⟨L_aa, hL_aa_nn, hL_aa⟩ : ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ Icc (-M) M, ∀ y : ℝ, |y| ≤ δ / 2 →
        ‖aaExt N δ g x y - g x‖ ≤ L * |y| := by
      choose B_r hB_r using fun r : Fin N =>
        (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn
          (contDiff_iteratedDeriv_infty hg (r.1 + 1)).continuous.continuousOn
      let L : ℝ := ∑ r : Fin N, max (B_r r) 0 * (δ / 2) ^ r.1
      refine ⟨L, Finset.sum_nonneg fun r _ => by positivity, fun x hx y hy => ?_⟩
      unfold aaExt
      rw [hsCutoff_eq_one_of_abs_le (by rw [abs_div, abs_of_pos hδ, div_le_iff₀ hδ]; linarith),
        Complex.ofReal_one, mul_one, Finset.sum_range_succ']
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, iteratedDeriv_zero,
        add_sub_cancel_right]
      calc ‖∑ r ∈ Finset.range N, (Complex.I * (y : ℂ)) ^ (r + 1) / (Nat.factorial (r + 1) : ℂ) *
              iteratedDeriv (r + 1) g x‖
          ≤ ∑ r ∈ Finset.range N, ‖(Complex.I * (y : ℂ)) ^ (r + 1) / (Nat.factorial (r + 1) : ℂ) *
              iteratedDeriv (r + 1) g x‖ := norm_sum_le _ _
        _ = ∑ r : Fin N, ‖(Complex.I * (y : ℂ)) ^ (r.1 + 1) / (Nat.factorial (r.1 + 1) : ℂ) *
              iteratedDeriv (r.1 + 1) g x‖ := (Fin.sum_univ_eq_sum_range _ N).symm
        _ ≤ ∑ r : Fin N, (max (B_r r) 0 * (δ / 2) ^ r.1) * |y| := by
            refine Finset.sum_le_sum fun r _ => ?_
            rw [norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul,
              Complex.norm_real, Real.norm_eq_abs, pow_succ]
            have hfac : (1 : ℝ) ≤ ‖(Nat.factorial (r.1 + 1) : ℂ)‖ := by
              rw [Complex.norm_natCast]; exact_mod_cast Nat.factorial_pos (r.1 + 1)
            have hdiv : |y| ^ r.1 * |y| / ‖(Nat.factorial (r.1 + 1) : ℂ)‖ ≤ |y| ^ r.1 * |y| :=
              div_le_self (by positivity) hfac
            have hb : ‖iteratedDeriv (r.1 + 1) g x‖ ≤ max (B_r r) 0 :=
              (hB_r r x hx).trans (le_max_left _ _)
            have hp : |y| ^ r.1 ≤ (δ / 2) ^ r.1 := pow_le_pow_left₀ (abs_nonneg y) hy r.1
            calc |y| ^ r.1 * |y| / ‖(Nat.factorial (r.1 + 1) : ℂ)‖ * ‖iteratedDeriv (r.1 + 1) g x‖
                ≤ (|y| ^ r.1 * |y|) * max (B_r r) 0 :=
                  mul_le_mul hdiv hb (norm_nonneg _) (by positivity)
              _ = max (B_r r) 0 * |y| ^ r.1 * |y| := by ring
              _ ≤ max (B_r r) 0 * (δ / 2) ^ r.1 * |y| :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (le_max_right _ _)) (abs_nonneg y)
        _ = L * |y| := (Finset.sum_mul ..).symm
    have hpoisson := helffer_sjostrand_poisson hM hg hsupp lam
    have hhalf_int := integrableOn_abs_sub_neg_half M lam
    have hrem : Tendsto (fun ε : ℝ =>
        Complex.I * ∫ x in Icc (-M) M,
          ((aaExt N δ g x (-ε) - g x) / ((x : ℂ) - Complex.I * (ε : ℂ) - (lam : ℂ)) -
           (aaExt N δ g x ε - g x) / ((x : ℂ) + Complex.I * (ε : ℂ) - (lam : ℂ))))
        (𝓝[>] 0) (𝓝 0) := by
      let C_half : ℝ := 2 * L_aa * ∫ x in Icc (-M) M, |x - lam| ^ (-(1 / 2 : ℝ))
      have hsqrt_lim : Tendsto (fun ε : ℝ => C_half * Real.sqrt ε) (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun ε : ℝ => C_half * Real.sqrt ε) (𝓝 0) (𝓝 (C_half * Real.sqrt 0)) :=
          (continuous_const.mul Real.continuous_sqrt).continuousAt.tendsto
        simpa using h1.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ hsqrt_lim
      filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with ε hε
      have hε_pos : 0 < ε := hε.1
      rw [norm_mul, Complex.norm_I, one_mul]
      have hae_pt : ∀ᵐ x ∂(volume.restrict (Icc (-M) M)),
          ‖(aaExt N δ g x (-ε) - g x) / ((x : ℂ) - Complex.I * (ε : ℂ) - (lam : ℂ)) -
           (aaExt N δ g x ε - g x) / ((x : ℂ) + Complex.I * (ε : ℂ) - (lam : ℂ))‖ ≤
          2 * L_aa * Real.sqrt ε * |x - lam| ^ (-(1 / 2 : ℝ)) := by
        have hne_lam : ∀ᵐ x : ℝ, x ≠ lam := by rw [ae_iff]; simp
        filter_upwards [ae_restrict_mem measurableSet_Icc,
          ae_restrict_of_ae hne_lam] with x hx hxl
        have hxl_pos : 0 < |x - lam| := abs_pos.mpr (sub_ne_zero.mpr hxl)
        have hden_ge : ∀ s : ℝ, |s| = ε →
            Real.sqrt ε * |x - lam| ^ (1 / 2 : ℝ) ≤
              ‖(x : ℂ) + Complex.I * (s : ℂ) - (lam : ℂ)‖ := fun s hs => by
          have hsq : (Real.sqrt ε * |x - lam| ^ (1 / 2 : ℝ)) ^ 2 ≤
              ‖(x : ℂ) + Complex.I * (s : ℂ) - (lam : ℂ)‖ ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hε_pos.le, ← Real.rpow_natCast (|x - lam| ^ _),
              ← Real.rpow_mul (abs_nonneg _), show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num,
              Real.rpow_one, Complex.sq_norm, Complex.normSq_apply]
            simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
              Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self,
              add_zero, Complex.sub_im, Complex.add_im, Complex.mul_im, one_mul, zero_add,
              sub_zero]
            have h1 : ε * |x - lam| = |s| * |x - lam| := by rw [hs]
            rw [h1]
            nlinarith [sq_nonneg (|x - lam| - |s|), sq_abs (x - lam), sq_abs s]
          exact le_of_sq_le_sq hsq (norm_nonneg _)
        have hterm_le : ∀ s : ℝ, |s| = ε →
            ‖(aaExt N δ g x s - g x) / ((x : ℂ) + Complex.I * (s : ℂ) - (lam : ℂ))‖ ≤
              L_aa * Real.sqrt ε * |x - lam| ^ (-(1 / 2 : ℝ)) := fun s hs => by
          rw [norm_div]
          have hnum : ‖aaExt N δ g x s - g x‖ ≤ L_aa * ε := by
            simpa [hs] using hL_aa x hx s (by rw [hs]; exact hε.2.le)
          have hdpos : 0 < Real.sqrt ε * |x - lam| ^ (1 / 2 : ℝ) := by positivity
          refine (div_le_div₀ (by positivity) hnum hdpos (hden_ge s hs)).trans_eq ?_
          rw [Real.rpow_neg hxl_pos.le, ← div_eq_mul_inv]
          have hεs : ε = Real.sqrt ε * Real.sqrt ε := (Real.mul_self_sqrt hε_pos.le).symm
          have hsr : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε_pos).ne'
          have hxr : |x - lam| ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hxl_pos _).ne'
          calc L_aa * ε / (Real.sqrt ε * |x - lam| ^ (1 / 2 : ℝ))
              = L_aa * (Real.sqrt ε * Real.sqrt ε) / (Real.sqrt ε * |x - lam| ^ (1 / 2 : ℝ)) := by rw [← hεs]
            _ = L_aa * Real.sqrt ε / |x - lam| ^ (1 / 2 : ℝ) := by field_simp [hsr, hxr]
        have h1 := hterm_le (-ε) (by rw [abs_neg, abs_of_pos hε_pos])
        have h2 := hterm_le ε (abs_of_pos hε_pos)
        have hrew : (x : ℂ) - Complex.I * (ε : ℂ) - (lam : ℂ) =
            (x : ℂ) + Complex.I * ((-ε : ℝ) : ℂ) - (lam : ℂ) := by push_cast; ring
        rw [hrew]
        exact (norm_sub_le _ _).trans (by linarith)
      have hint_lhs : IntegrableOn (fun x =>
          (aaExt N δ g x (-ε) - g x) / ((x : ℂ) - Complex.I * (ε : ℂ) - (lam : ℂ)) -
          (aaExt N δ g x ε - g x) / ((x : ℂ) + Complex.I * (ε : ℂ) - (lam : ℂ))) (Icc (-M) M) := by
        have hden1 : ∀ x : ℝ, (x : ℂ) - Complex.I * (ε : ℂ) - (lam : ℂ) ≠ 0 := fun x h0 => by
          have := congrArg Complex.im h0; simp at this; linarith
        have hden2 : ∀ x : ℝ, (x : ℂ) + Complex.I * (ε : ℂ) - (lam : ℂ) ≠ 0 := fun x h0 => by
          have := congrArg Complex.im h0; simp at this; linarith
        have hc : Continuous (fun x : ℝ =>
            (aaExt N δ g x (-ε) - g x) / ((x : ℂ) - Complex.I * (ε : ℂ) - (lam : ℂ)) -
            (aaExt N δ g x ε - g x) / ((x : ℂ) + Complex.I * (ε : ℂ) - (lam : ℂ))) :=
          (((hcont_aa.comp (continuous_id.prodMk continuous_const)).sub hg.continuous).div
            (((Complex.continuous_ofReal).sub continuous_const).sub continuous_const) hden1).sub
          (((hcont_aa.comp (continuous_id.prodMk continuous_const)).sub hg.continuous).div
            (((Complex.continuous_ofReal).add continuous_const).sub continuous_const) hden2)
        exact hc.continuousOn.integrableOn_compact isCompact_Icc
      calc ‖∫ x in Icc (-M) M,
              ((aaExt N δ g x (-ε) - g x) / ((x : ℂ) - Complex.I * (ε : ℂ) - (lam : ℂ)) -
               (aaExt N δ g x ε - g x) / ((x : ℂ) + Complex.I * (ε : ℂ) - (lam : ℂ)))‖
          ≤ ∫ x in Icc (-M) M, ‖(aaExt N δ g x (-ε) - g x) / ((x : ℂ) - Complex.I * (ε : ℂ) - (lam : ℂ)) -
               (aaExt N δ g x ε - g x) / ((x : ℂ) + Complex.I * (ε : ℂ) - (lam : ℂ))‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ x in Icc (-M) M, 2 * L_aa * Real.sqrt ε * |x - lam| ^ (-(1 / 2 : ℝ)) :=
            integral_mono_ae hint_lhs.norm (hhalf_int.const_mul _) hae_pt
        _ = C_half * Real.sqrt ε := by
            rw [integral_const_mul]; dsimp only [C_half]; ring
    have hcomb := hpoisson.add hrem
    rw [add_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε_pos : 0 < ε := hε
    have hden1 : ∀ x : ℝ, (x : ℂ) - Complex.I * (ε : ℂ) - (lam : ℂ) ≠ 0 := fun x h0 => by
      have := congrArg Complex.im h0; simp at this; linarith
    have hden2 : ∀ x : ℝ, (x : ℂ) + Complex.I * (ε : ℂ) - (lam : ℂ) ≠ 0 := fun x h0 => by
      have := congrArg Complex.im h0; simp at this; linarith
    have hint_p : IntegrableOn (fun x : ℝ => g x * (((-2 * ε) / ((x - lam) ^ 2 + ε ^ 2) : ℝ) : ℂ)) (Icc (-M) M) :=
      (hg.continuous.mul (Complex.continuous_ofReal.comp
        (continuous_const.div (((continuous_id.sub continuous_const).pow 2).add continuous_const)
          fun x => (by positivity : (0 : ℝ) < (x - lam) ^ 2 + ε ^ 2).ne'))).continuousOn.integrableOn_compact isCompact_Icc
    have hint_r : IntegrableOn (fun x : ℝ =>
        (aaExt N δ g x (-ε) - g x) / ((x : ℂ) - Complex.I * (ε : ℂ) - (lam : ℂ)) -
        (aaExt N δ g x ε - g x) / ((x : ℂ) + Complex.I * (ε : ℂ) - (lam : ℂ))) (Icc (-M) M) :=
      ((((hcont_aa.comp (continuous_id.prodMk continuous_const)).sub hg.continuous).div
        (((Complex.continuous_ofReal).sub continuous_const).sub continuous_const) hden1).sub
       (((hcont_aa.comp (continuous_id.prodMk continuous_const)).sub hg.continuous).div
        (((Complex.continuous_ofReal).add continuous_const).sub continuous_const) hden2)).continuousOn.integrableOn_compact isCompact_Icc
    rw [← integral_const_mul, ← integral_add hint_p (hint_r.const_mul Complex.I), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
    have h1 := hden1 x
    have h2 := hden2 x
    have hsq_pos : (0 : ℝ) < (x - lam) ^ 2 + ε ^ 2 := by positivity
    have hsq_C : ((x : ℂ) - (lam : ℂ)) ^ 2 + (ε : ℂ) ^ 2 ≠ 0 := by
      have : (((x - lam) ^ 2 + ε ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq_pos.ne'
      simpa using this
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hkey : Complex.I * (1 / ((x : ℂ) - Complex.I * (ε : ℂ) - (lam : ℂ)) -
          1 / ((x : ℂ) + Complex.I * (ε : ℂ) - (lam : ℂ))) =
        (((-2 * ε) / ((x - lam) ^ 2 + ε ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_pow,
        Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
      field_simp [h1, h2, hsq_C]
      linear_combination (2 * (ε : ℂ) * ((x : ℂ) - (lam : ℂ)) ^ 2) * hI2
    calc g x * (((-2 * ε) / ((x - lam) ^ 2 + ε ^ 2) : ℝ) : ℂ) +
          Complex.I * ((aaExt N δ g x (-ε) - g x) / ((x : ℂ) - Complex.I * (ε : ℂ) - (lam : ℂ)) -
            (aaExt N δ g x ε - g x) / ((x : ℂ) + Complex.I * (ε : ℂ) - (lam : ℂ)))
        = g x * (Complex.I * (1 / ((x : ℂ) - Complex.I * (ε : ℂ) - (lam : ℂ)) -
            1 / ((x : ℂ) + Complex.I * (ε : ℂ) - (lam : ℂ)))) +
          Complex.I * ((aaExt N δ g x (-ε) - g x) / ((x : ℂ) - Complex.I * (ε : ℂ) - (lam : ℂ)) -
            (aaExt N δ g x ε - g x) / ((x : ℂ) + Complex.I * (ε : ℂ) - (lam : ℂ))) := by rw [hkey]
      _ = Complex.I * (aaExt N δ g x (-ε) / ((x : ℂ) - Complex.I * (ε : ℂ) - (lam : ℂ)) -
            aaExt N δ g x ε / ((x : ℂ) + Complex.I * (ε : ℂ) - (lam : ℂ))) := by
          field_simp [h1, h2]; ring
  have hEq : 2 * ∫ y : ℝ, ∫ x : ℝ, aaDbar N δ g x y / ((x : ℂ) + Complex.I * (y : ℂ) - (lam : ℂ)) =
      -2 * (Real.pi : ℂ) * g lam :=
    tendsto_nhds_unique hLHS_lim (hRHS_lim.congr' (by
      filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
      exact (hstrip ε hε.1 hε.2).symm))
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]
  linear_combination (1 / 2 : ℂ) * hEq

end Weyl.Dyn
