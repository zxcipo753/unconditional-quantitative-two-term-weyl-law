module

public import TwoTermWeylLawLean.ShortTimeWiring.DensityToPrimitive
public import TwoTermWeylLawLean.ShortTimeWiring.WeightedFreeConv
public import TwoTermWeylLawLean.R10DynPacket

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate BigOperators

namespace Weyl.ShortTime
open Weyl.Dyn Dirichlet Boundary

variable {n d : ℕ} {Ω D : Set (V d)} {S : Spectrum d}

private lemma integrable_finset_sum' {α E ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {s : Finset ι} {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Finset ι} {f : ι → α → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hrew, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-- Explicit integral formula for `weightedCoeff` from `HeatToDensity`. -/
theorem weightedCoeff_eq_integral {Ω D : Set (V (n + 1))} (hΩ : Domain Ω)
    {S : Spectrum (n + 1)} (hS : BasisFor Ω D 0 S)
    {ψ : Func (n + 1)} (hψ : ContDiff ℝ ∞ ψ) (j : ℕ) :
    weightedCoeff hΩ hS hψ j = ∫ x, ψ x * ((‖(S.φ j).f x‖ ^ 2 : ℝ) : ℂ) ∂dx Ω := by
  unfold weightedCoeff
  rw [inner_pair]
  have h1 := pair_congr (mulOp_ae hΩ ψ hψ.continuous (modeVec hS j)) (modeVec_ae hS j)
  rw [h1]
  unfold pair
  refine integral_congr_ae ?_
  filter_upwards [modeVec_ae hS j] with x hx
  rw [hx, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-!
# Weighted Positive Trace Subtraction & Full Weighted Theorem C (`main.tex §§13.1–13.3`)

Implements:
1. Smooth amplitude Gaussian packets `weightedPacketLp hΩ h hφ x p` and exact weighted
   resolution of the identity (`eq:positive`, `main.tex:2099–2110`) directly from
   `R10DynGaussian.resolution_identity`.
2. Weighted packet-vs-free Fourier comparison (`eq:freeconv` + `eq:corr`).
3. Unconditional `WeightedPacketComparison` for pure walls and `φ ≡ 1` from
   `R10DynPacket.packetComparison_all` + `freeDensityCorr_one_sub_corr0`.
4. Full weighted `Theorem C` (`InfimumBound d (fun t => ‖weightedRemainder Ω D S c ψ t‖) (dynamicCost Ω β)`)
   for EVERY `Partition Ω D`, `BasisFor Ω D 0 S`, smooth complex weight `ψ : Func d`,
   `0 < β < 1 / 2`, and BOTH cutoffs `c : Cut` (first for `ψ = |φ|²`, then for all
   complex smooth `ψ` by real/imaginary decomposition and `4 f = (f + 1)² - (f - 1)²`).
-/

/-! ## Section 1: Exact Weighted Remainder & Smooth Bounded Multiplication on `Space Ω` -/

/-- Exact complex weighted spectral remainder matching `SpecGate.WeightedLaw` (`main.tex:284`). -/
def weightedRemainder (Ω D : Set (V d)) (S : Spectrum d) (c : Cut) (ψ : Func d) (t : ℝ) : ℂ :=
  (∫ x, ψ x * (diagonal S c t x : ℂ) ∂dx Ω) -
    (a d : ℂ) * (t : ℂ) ^ d * (∫ x, ψ x ∂dx Ω) -
    (b d : ℂ) * (t : ℂ) ^ (d - 1) *
      ((∫ y in frontier Ω \ D, ψ y ∂area Ω) - ∫ y in D, ψ y ∂area Ω)

theorem weightedRemainder_add (Ω D : Set (V d)) (S : Spectrum d) (c : Cut)
    (hΩ : Domain Ω) {σ : V d → ℝ} (hS : BasisFor Ω D σ S)
    {ψ₁ ψ₂ : Func d} (hψ₁ : ContDiff ℝ ∞ ψ₁) (hψ₂ : ContDiff ℝ ∞ ψ₂) (t : ℝ) :
    weightedRemainder Ω D S c (fun x => ψ₁ x + ψ₂ x) t =
      weightedRemainder Ω D S c ψ₁ t + weightedRemainder Ω D S c ψ₂ t := by
  have hfin : ({j : ℕ | c.test (S.μ j) (t ^ 2)} : Set ℕ).Finite := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hS.2.2.2 (t ^ 2 + 1))
    refine (Set.finite_lt_nat N).subset fun j hj => ?_
    by_contra hge
    have hge' : N ≤ j := Nat.not_lt.mp hge
    have h1 := hN j hge'
    cases c <;> simp only [Set.mem_ofPred_eq, Cut.test] at hj <;> linarith
  have hdiag_int : ∀ {ψ : Func d}, ContDiff ℝ ∞ ψ →
      Integrable (fun x => ψ x * (diagonal S c t x : ℂ)) (dx Ω) := fun {ψ} hψ => by
    obtain ⟨M, hM⟩ := hΩ.2.2.2.1.isCompact_closure.exists_bound_of_continuousOn hψ.continuous.continuousOn
    have hdiag_eq : ∀ x, diagonal S c t x = ∑ j ∈ hfin.toFinset, ‖(S.φ j).f x‖ ^ 2 := fun x => by
      unfold diagonal
      rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset)]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hmem := hfin.mem_toFinset.mp hj
        cases c with
        | closed => simp only [Set.mem_ofPred_eq, Cut.test] at hmem; simp [hmem]
        | strict => simp only [Set.mem_ofPred_eq, Cut.test] at hmem; simp [hmem]
      · intro j hj
        by_contra hnot
        have hnot' : ¬ c.test (S.μ j) (t ^ 2) := fun hm => hnot (hfin.mem_toFinset.mpr hm)
        cases c with
        | closed => simp only [Cut.test] at hnot'; simp [hnot'] at hj
        | strict => simp only [Cut.test] at hnot'; simp [hnot'] at hj
    have hsum_int : Integrable (fun x => ∑ j ∈ hfin.toFinset, ψ x * ((‖(S.φ j).f x‖ ^ 2 : ℝ) : ℂ)) (dx Ω) :=
      integrable_finset_sum' fun j _ => by
        have hmode := (hS.1 j).1.1.1
        have hsq : Integrable (fun x => ‖(S.φ j).f x‖ ^ 2) (dx Ω) := hmode.norm.integrable_sq
        refine (hsq.const_mul (max M 0)).mono'
          (hψ.continuous.aestronglyMeasurable.mul
            ((Complex.continuous_ofReal.comp (continuous_pow 2)).comp_aestronglyMeasurable hmode.norm.aestronglyMeasurable)) ?_
        filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with x hx
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_right ((hM x (subset_closure hx)).trans (le_max_left M 0)) (sq_nonneg _)
    refine hsum_int.congr (Eventually.of_forall fun x => ?_)
    dsimp only; rw [hdiag_eq x, Complex.ofReal_sum, Finset.mul_sum]
  have hvol_int : ∀ {ψ : Func d}, ContDiff ℝ ∞ ψ → Integrable ψ (dx Ω) := fun {ψ} hψ =>
    (hψ.continuous.continuousOn.integrableOn_compact hΩ.2.2.2.1.isCompact_closure).mono_set subset_closure
  have hae_fr : ∀ᵐ y ∂(area Ω), y ∈ frontier Ω := by
    unfold area
    have h1 : ∀ᵐ y ∂(Measure.hausdorffMeasure ((d - 1 : ℕ) : ℝ)).restrict (frontier Ω), y ∈ frontier Ω :=
      ae_restrict_mem isClosed_frontier.measurableSet
    exact Measure.ae_smul_measure h1 _
  have harea_int : ∀ {ψ : Func d} (E : Set (V d)), ContDiff ℝ ∞ ψ →
      IntegrableOn ψ E (area Ω) := fun {ψ} E hψ => by
    have : IsFiniteMeasure (area Ω) := area_finite hΩ
    obtain ⟨M, hM⟩ := hΩ.2.2.2.1.isCompact_closure.exists_bound_of_continuousOn hψ.continuous.continuousOn
    refine (integrable_const (max M 0)).mono' hψ.continuous.aestronglyMeasurable ?_
    exact (ae_restrict_of_ae hae_fr).mono fun y hy => (hM y (frontier_subset_closure hy)).trans (le_max_left M 0)
  unfold weightedRemainder
  have h1 : (∫ x, (ψ₁ x + ψ₂ x) * (diagonal S c t x : ℂ) ∂dx Ω) =
      (∫ x, ψ₁ x * (diagonal S c t x : ℂ) ∂dx Ω) + ∫ x, ψ₂ x * (diagonal S c t x : ℂ) ∂dx Ω := by
    simp_rw [add_mul]; exact integral_add (hdiag_int hψ₁) (hdiag_int hψ₂)
  have h2 : (∫ x, (ψ₁ x + ψ₂ x) ∂dx Ω) = (∫ x, ψ₁ x ∂dx Ω) + ∫ x, ψ₂ x ∂dx Ω :=
    integral_add (hvol_int hψ₁) (hvol_int hψ₂)
  have h3 : (∫ y in frontier Ω \ D, (ψ₁ y + ψ₂ y) ∂area Ω) =
      (∫ y in frontier Ω \ D, ψ₁ y ∂area Ω) + ∫ y in frontier Ω \ D, ψ₂ y ∂area Ω :=
    integral_add (harea_int (frontier Ω \ D) hψ₁) (harea_int (frontier Ω \ D) hψ₂)
  have h4 : (∫ y in D, (ψ₁ y + ψ₂ y) ∂area Ω) =
      (∫ y in D, ψ₁ y ∂area Ω) + ∫ y in D, ψ₂ y ∂area Ω :=
    integral_add (harea_int D hψ₁) (harea_int D hψ₂)
  rw [h1, h2, h3, h4]; ring

theorem weightedRemainder_const_mul (Ω D : Set (V d)) (S : Spectrum d) (c : Cut)
    (α : ℂ) (ψ : Func d) (t : ℝ) :
    weightedRemainder Ω D S c (fun x => α * ψ x) t = α * weightedRemainder Ω D S c ψ t := by
  unfold weightedRemainder
  have h1 : (∫ x, α * ψ x * (diagonal S c t x : ℂ) ∂dx Ω) =
      α * ∫ x, ψ x * (diagonal S c t x : ℂ) ∂dx Ω := by
    simp_rw [mul_assoc]; exact integral_const_mul α _
  rw [h1, integral_const_mul, integral_const_mul, integral_const_mul]; ring

/-- For positive frequency `t = 1/h`, the weighted spectral diagonal integral equals the
`stepFn`-weighted tsum `∑' j, stepFn c (1/h - h μ_j) * ∫ ψ |φ_j|²`. -/
theorem weighted_diagonal_eq_tsum (hΩ : Domain Ω) {σ : V d → ℝ} (hS : BasisFor Ω D σ S)
    {ψ : Func d} (hψ : ContDiff ℝ ∞ ψ) (c : Cut) {h : ℝ} (hh : 0 < h) :
    (∫ x, ψ x * (diagonal S c (1 / h) x : ℂ) ∂dx Ω) =
      ∑' j : ℕ, (stepFn c (1 / h - h * S.μ j) : ℂ) *
        (∫ x, ψ x * ((‖(S.φ j).f x‖ ^ 2 : ℝ) : ℂ) ∂dx Ω) := by
  have hfin : ({j : ℕ | c.test (S.μ j) ((1 / h) ^ 2)} : Set ℕ).Finite := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hS.2.2.2 ((1 / h) ^ 2 + 1))
    refine (Set.finite_lt_nat N).subset fun j hj => ?_
    by_contra hge
    have h1 := hN j (Nat.not_lt.mp hge)
    cases c <;> simp only [Set.mem_ofPred_eq, Cut.test] at hj <;> linarith
  have hstep_iff : ∀ j : ℕ, stepFn c (1 / h - h * S.μ j) =
      if j ∈ hfin.toFinset then 1 else 0 := fun j => by
    have heq : (0 ≤ 1 / h - h * S.μ j ↔ S.μ j ≤ (1 / h) ^ 2) ∧
        (0 < 1 / h - h * S.μ j ↔ S.μ j < (1 / h) ^ 2) := by
      have hsq : h * (1 / h) ^ 2 = 1 / h := by field_simp [hh.ne']
      constructor
      · rw [sub_nonneg]
        constructor
        · intro h1; nlinarith [hsq, hh]
        · intro h1; have := mul_le_mul_of_nonneg_left h1 hh.le; linarith
      · rw [sub_pos]
        constructor
        · intro h1; nlinarith [hsq, hh]
        · intro h1; have := mul_lt_mul_of_pos_left h1 hh; linarith
    cases c <;> simp only [stepFn, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Cut.test]
    · simp only [heq.1]
    · simp only [heq.2]
  have hrhs : (∑' j : ℕ, (stepFn c (1 / h - h * S.μ j) : ℂ) *
        (∫ x, ψ x * ((‖(S.φ j).f x‖ ^ 2 : ℝ) : ℂ) ∂dx Ω)) =
      ∑ j ∈ hfin.toFinset, ∫ x, ψ x * ((‖(S.φ j).f x‖ ^ 2 : ℝ) : ℂ) ∂dx Ω := by
    rw [tsum_eq_sum (s := hfin.toFinset) fun j hj => by
      rw [hstep_iff j, ite_eq_right_iff.mpr (fun hm => absurd hm hj)]; simp]
    refine Finset.sum_congr rfl fun j hj => by
      rw [hstep_iff j, ite_eq_left_iff.mpr (fun hm => absurd hj hm)]; simp
  rw [hrhs]
  have hdiag_eq : ∀ x, ψ x * (diagonal S c (1 / h) x : ℂ) =
      ∑ j ∈ hfin.toFinset, ψ x * ((‖(S.φ j).f x‖ ^ 2 : ℝ) : ℂ) := fun x => by
    unfold diagonal
    rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset)]
    · rw [Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hmem := hfin.mem_toFinset.mp hj
      cases c with
      | closed =>
        have h1 : S.μ j ≤ (1 / h) ^ 2 := hmem
        simp only [↓reduceIte, h1]
      | strict =>
        have h1 : S.μ j < (1 / h) ^ 2 := hmem
        simp only [reduceCtorEq, ↓reduceIte, h1]
    · intro j hj
      by_contra hnot
      have hnot' : ¬ c.test (S.μ j) ((1 / h) ^ 2) := fun hm => hnot (hfin.mem_toFinset.mpr hm)
      cases c with
      | closed =>
        have h1 : ¬ S.μ j ≤ (1 / h) ^ 2 := hnot'
        simp only [Function.mem_support, ne_eq, ↓reduceIte,
          ite_eq_right_iff.mpr (fun hm => absurd hm h1)] at hj
        exact hj trivial
      | strict =>
        have h1 : ¬ S.μ j < (1 / h) ^ 2 := hnot'
        simp only [Function.mem_support, ne_eq, reduceCtorEq, ↓reduceIte,
          ite_eq_right_iff.mpr (fun hm => absurd hm h1)] at hj
        exact hj trivial
  simp_rw [hdiag_eq]
  obtain ⟨M, hM⟩ := hΩ.2.2.2.1.isCompact_closure.exists_bound_of_continuousOn hψ.continuous.continuousOn
  exact integral_finset_sum' fun j _ => by
    have hmode := (hS.1 j).1.1.1
    refine (hmode.norm.integrable_sq.const_mul (max M 0)).mono'
      (hψ.continuous.aestronglyMeasurable.mul
        ((Complex.continuous_ofReal.comp (continuous_pow 2)).comp_aestronglyMeasurable hmode.norm.aestronglyMeasurable)) ?_
    filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with x hx
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right ((hM x (subset_closure hx)).trans (le_max_left M 0)) (sq_nonneg _)

/-! ## Section 2: Weighted Packets & Exact Positive Trace Subtraction (`eq:positive`) -/

/-- Smoothly weighted Gaussian packet `y ↦ φ y * packet h x p y`. -/
def weightedPacket (h : ℝ) (φ : Func d) (x p : V d) : Func d :=
  fun y => φ y * packet h x p y

theorem weightedPacket_memLp (hΩ : Domain Ω) (h : ℝ) {φ : Func d} (hφ : ContDiff ℝ ∞ φ)
    (x p : V d) : MemLp (weightedPacket h φ x p) 2 (dx Ω) := by
  obtain ⟨M, hM⟩ := hΩ.2.2.2.1.isCompact_closure.exists_bound_of_continuousOn hφ.continuous.continuousOn
  refine ((packet_memLp hΩ h x p).const_mul ((max M 0 : ℝ) : ℂ)).mono
    (hφ.continuous.aestronglyMeasurable.mul (packet_contDiff h x p).continuous.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with y hy
  unfold weightedPacket
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_max_right M 0)]
  exact mul_le_mul_of_nonneg_right ((hM y (subset_closure hy)).trans (le_max_left M 0)) (norm_nonneg _)

/-- `L²(Ω)` class of `weightedPacket h φ x p`. -/
def weightedPacketLp (hΩ : Domain Ω) (h : ℝ) {φ : Func d} (hφ : ContDiff ℝ ∞ φ)
    (x p : V d) : Space Ω :=
  (weightedPacket_memLp hΩ h hφ x p).toLp (weightedPacket h φ x p)

theorem weightedPacketLp_ae (hΩ : Domain Ω) (h : ℝ) {φ : Func d} (hφ : ContDiff ℝ ∞ φ)
    (x p : V d) : (weightedPacketLp hΩ h hφ x p : Func d) =ᵐ[dx Ω] weightedPacket h φ x p :=
  (weightedPacket_memLp hΩ h hφ x p).coeFn_toLp

theorem inner_weightedPacketLp (hΩ : Domain Ω) (h : ℝ) {φ : Func d} (hφ : ContDiff ℝ ∞ φ)
    (x p : V d) (u : Space Ω) :
    ⟪weightedPacketLp hΩ h hφ x p, u⟫ = pair Ω u (weightedPacket h φ x p) := by
  rw [inner_pair]; exact pair_congr EventuallyEq.rfl (weightedPacketLp_ae hΩ h hφ x p)

/-- Multiplication by `conj ∘ φ` as an element of `Space Ω`. -/
def mulConjLp (hΩ : Domain Ω) {φ : Func d} (hφ : ContDiff ℝ ∞ φ) (u : Space Ω) : Space Ω :=
  (by
    obtain ⟨M, hM⟩ := hΩ.2.2.2.1.isCompact_closure.exists_bound_of_continuousOn hφ.continuous.continuousOn
    refine ((Lp.memLp u).const_mul ((max M 0 : ℝ) : ℂ)).mono
      ((Complex.continuous_conj.comp hφ.continuous).aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)) ?_
    filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with y hy
    rw [norm_mul, RCLike.norm_conj, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_max_right M 0)]
    exact mul_le_mul_of_nonneg_right ((hM y (subset_closure hy)).trans (le_max_left M 0)) (norm_nonneg _)
    : MemLp (fun y => conj (φ y) * u y) 2 (dx Ω)).toLp (fun y => conj (φ y) * u y)

theorem mulConjLp_ae (hΩ : Domain Ω) {φ : Func d} (hφ : ContDiff ℝ ∞ φ) (u : Space Ω) :
    (mulConjLp hΩ hφ u : Func d) =ᵐ[dx Ω] fun y => conj (φ y) * u y :=
  MemLp.coeFn_toLp _

theorem inner_weightedPacketLp_eq_mulConj (hΩ : Domain Ω) (h : ℝ) {φ : Func d} (hφ : ContDiff ℝ ∞ φ)
    (x p : V d) (u : Space Ω) :
    ⟪weightedPacketLp hΩ h hφ x p, u⟫ = ⟪packetLp hΩ h x p, mulConjLp hΩ hφ u⟫ := by
  rw [inner_weightedPacketLp, inner_packetLp]
  have h1 := pair_congr (mulConjLp_ae hΩ hφ u) (EventuallyEq.refl (ae (dx Ω)) (packet h x p))
  rw [h1]
  unfold pair weightedPacket
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only; rw [map_mul]; ring

/-- Real nonnegative modal weight `w_j = ∫_Ω |φ|² |φ_j|² dx`. -/
def modalSqWeight (Ω : Set (V d)) (S : Spectrum d) (φ : Func d) (j : ℕ) : ℝ :=
  ∫ y, ‖φ y‖ ^ 2 * ‖(S.φ j).f y‖ ^ 2 ∂dx Ω

theorem norm_sq_mulConjLp_mode (hΩ : Domain Ω) {σ : V d → ℝ} (hS : BasisFor Ω D σ S)
    {φ : Func d} (hφ : ContDiff ℝ ∞ φ) (j : ℕ) :
    ‖mulConjLp hΩ hφ (modeVec hS j)‖ ^ 2 = modalSqWeight Ω S φ j := by
  have hnn : ‖mulConjLp hΩ hφ (modeVec hS j)‖ ^ 2 =
      ∫ y, ‖conj (φ y) * (modeVec hS j : Func d) y‖ ^ 2 ∂dx Ω := by
    rw [← L2_sq]
    exact integral_congr_ae ((mulConjLp_ae hΩ hφ (modeVec hS j)).mono fun y hy => by dsimp only; rw [hy])
  rw [hnn]
  unfold modalSqWeight
  refine integral_congr_ae ((modeVec_ae hS j).mono fun y hy => ?_)
  dsimp only; rw [hy, norm_mul, RCLike.norm_conj, mul_pow]

/-- **Exact Weighted Resolution of the Identity (`main.tex:2099–2103`)**:
`(2π h)^{-d} ∫_x ∫_p ‖⟨φ g_{h,x,p}^Ω, φ_j⟩‖² dp dx = ∫_Ω |φ|² |φ_j|² dx`. -/
theorem weighted_resolution_identity (hΩ : Domain Ω) {σ : V d → ℝ} (hS : BasisFor Ω D σ S)
    {φ : Func d} (hφ : ContDiff ℝ ∞ φ) {h : ℝ} (hh : 0 < h) (j : ℕ) :
    (2 * Real.pi * h) ^ (-(d : ℝ)) *
      (∫ x : V d, ∫ p : V d, ‖⟪weightedPacketLp hΩ h hφ x p, modeVec hS j⟫‖ ^ 2) =
      modalSqWeight Ω S φ j := by
  simp_rw [inner_weightedPacketLp_eq_mulConj]
  rw [resolution_identity hΩ hh (mulConjLp hΩ hφ (modeVec hS j)), norm_sq_mulConjLp_mode hΩ hS hφ j]

/-- Weighted coherent-state spectral weight at phase point `z = (x, v)` and mode `j`. -/
def weightedPacketWeight (Ω : Set (V d)) (h : ℝ) (φ : Func d) (S : Spectrum d)
    (θ : ℝ → ℝ) (z : State d) (j : ℕ) : ℝ :=
  ∫ ρ in Ioi (0 : ℝ), θ ρ * ρ ^ (d - 1) * ‖pair Ω (S.φ j).f (weightedPacket h φ z.1 (ρ • z.2.val))‖ ^ 2

theorem modalSqWeight_eq_weightedCoeff {Ω D : Set (V (n + 1))} (hΩ : Domain Ω)
    {S : Spectrum (n + 1)} (hS : BasisFor Ω D 0 S)
    {φ : Func (n + 1)} (hφ : ContDiff ℝ ∞ φ) (j : ℕ) :
    ((modalSqWeight Ω S φ j : ℝ) : ℂ) =
      weightedCoeff hΩ hS (by
        have h1 : (fun y : V (n + 1) => ‖φ y‖ ^ 2) = fun y => (φ y).re ^ 2 + (φ y).im ^ 2 := by
          ext y; rw [Complex.sq_norm, Complex.normSq_apply]; ring
        exact Complex.ofRealCLM.contDiff.comp (h1 ▸
          ((Complex.reCLM.contDiff.comp hφ).pow 2).add ((Complex.imCLM.contDiff.comp hφ).pow 2))
        : ContDiff ℝ ∞ (fun y => ((‖φ y‖ ^ 2 : ℝ) : ℂ))) j := by
  rw [weightedCoeff_eq_integral hΩ hS]
  unfold modalSqWeight
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun y => by push_cast; ring)

theorem modalSqWeight_nonneg (Ω : Set (V d)) (S : Spectrum d) (φ : Func d) (j : ℕ) :
    0 ≤ modalSqWeight Ω S φ j :=
  integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Weighted remainder weight `w_j - (2π h)^{-d} ∫_G weightedPacketWeight dL` (`eq:positive`). -/
def weightedRestWeight (Ω : Set (V d)) (h : ℝ) (φ : Func d) (S : Spectrum d)
    (θ : ℝ → ℝ) (G : Set (State d)) (j : ℕ) : ℝ :=
  modalSqWeight Ω S φ j -
    (2 * Real.pi * h) ^ (-(d : ℝ)) * ∫ z in G, weightedPacketWeight Ω h φ S θ z j ∂liouville Ω

theorem weightedPacketWeight_nonneg (Ω : Set (V d)) (h : ℝ) (φ : Func d) (S : Spectrum d)
    {θ : ℝ → ℝ} (hθ0 : ∀ ρ, 0 ≤ θ ρ) (z : State d) (j : ℕ) :
    0 ≤ weightedPacketWeight Ω h φ S θ z j :=
  setIntegral_nonneg measurableSet_Ioi fun ρ hρ =>
    mul_nonneg (mul_nonneg (hθ0 ρ) (pow_nonneg hρ.le _)) (sq_nonneg _)

set_option maxHeartbeats 800000 in
/-- Measurability and uniform bound of `weightedPacketWeight` with `thetaCut`. -/
theorem weightedPacketWeight_measurable_and_le (hΩ : Domain Ω) {σ : V d → ℝ} (hS : BasisFor Ω D σ S)
    {φ : Func d} (hφ : ContDiff ℝ ∞ φ) {h : ℝ} (hh : 0 < h) :
    ∃ M_φ : ℝ, 0 ≤ M_φ ∧
      (∀ y ∈ closure Ω, ‖φ y‖ ^ 2 ≤ M_φ) ∧
      (∀ j, modalSqWeight Ω S φ j ≤ M_φ) ∧
      (∀ j, Measurable (fun z : State d => weightedPacketWeight Ω h φ S thetaCut z j)) ∧
      (∀ z j, 0 ≤ weightedPacketWeight Ω h φ S thetaCut z j ∧
        weightedPacketWeight Ω h φ S thetaCut z j ≤ 2 ^ (d - 1) * M_φ) := by
  obtain ⟨M, hM⟩ := hΩ.2.2.2.1.isCompact_closure.exists_bound_of_continuousOn hφ.continuous.continuousOn
  let M₀ : ℝ := max M 0
  have hM₀ : 0 ≤ M₀ := le_max_right M 0
  have hbd_φ : ∀ y ∈ closure Ω, ‖φ y‖ ^ 2 ≤ M₀ ^ 2 := fun y hy =>
    pow_le_pow_left₀ (norm_nonneg _) ((hM y hy).trans (le_max_left M 0)) 2
  refine ⟨M₀ ^ 2, sq_nonneg _, hbd_φ, ?_, ?_, ?_⟩
  · intro j
    unfold modalSqWeight
    have hnorm1 : (∫ y, ‖(S.φ j).f y‖ ^ 2 ∂dx Ω) = 1 := by
      have h1 := hS.2.1 j j; simp only [↓reduceIte] at h1
      have h2 := congrArg Complex.re h1
      unfold pair at h2
      have heq : (fun y => (S.φ j).f y * conj ((S.φ j).f y)) = fun y => ((‖(S.φ j).f y‖ ^ 2 : ℝ) : ℂ) := by
        ext y; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [heq, integral_complex_ofReal, Complex.ofReal_re, Complex.one_re] at h2
      exact h2
    have hmode := (hS.1 j).1.1.1.norm.integrable_sq
    calc (∫ y, ‖φ y‖ ^ 2 * ‖(S.φ j).f y‖ ^ 2 ∂dx Ω)
        ≤ ∫ y, M₀ ^ 2 * ‖(S.φ j).f y‖ ^ 2 ∂dx Ω := by
          refine integral_mono_ae ?_ (hmode.const_mul (M₀ ^ 2)) ?_
          · refine (hmode.const_mul (M₀ ^ 2)).mono'
              ((hφ.continuous.norm.pow 2).aestronglyMeasurable.mul hmode.aestronglyMeasurable) ?_
            filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with y hy
            rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
            exact mul_le_mul_of_nonneg_right (hbd_φ y (subset_closure hy)) (sq_nonneg _)
          · filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with y hy
            exact mul_le_mul_of_nonneg_right (hbd_φ y (subset_closure hy)) (sq_nonneg _)
      _ = M₀ ^ 2 * 1 := by rw [integral_const_mul, hnorm1]
      _ = M₀ ^ 2 := mul_one _
  · intro j
    have hcont_p : Continuous (fun q : State d × ℝ =>
        ‖pair Ω (S.φ j).f (weightedPacket h φ q.1.1 (q.2 • q.1.2.val))‖ ^ 2) := by
      have hpair_eq : ∀ q : State d × ℝ,
          pair Ω (S.φ j).f (weightedPacket h φ q.1.1 (q.2 • q.1.2.val)) =
          pair Ω (mulConjLp hΩ hφ (modeVec hS j)) (packet h q.1.1 (q.2 • q.1.2.val)) := fun q => by
        rw [← inner_packetLp hΩ, ← inner_weightedPacketLp_eq_mulConj, inner_weightedPacketLp]
        exact pair_congr (modeVec_ae hS j).symm EventuallyEq.rfl
      simp_rw [hpair_eq]
      let u := mulConjLp hΩ hφ (modeVec hS j)
      have hcont_pair : Continuous (fun q : State d × ℝ => pair Ω u (packet h q.1.1 (q.2 • q.1.2.val))) := by
        have hδ : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
        have hC_g : ∃ Cg : ℝ, ∀ y : V d, gauss y ≤ Cg :=
          ⟨Real.pi ^ (-(d : ℝ) / 4), fun y => by
            unfold gauss
            exact mul_le_of_le_one_right (by positivity)
              (Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ‖y‖]))⟩
        obtain ⟨Cg, hCg⟩ := hC_g
        have hCg0 : 0 ≤ Cg := (gauss_pos 0).le.trans (hCg 0)
        refine continuous_of_dominated
          (bound := fun y => ‖(u : Func d) y‖ * (Real.sqrt h ^ (-(d : ℝ) / 2) * Cg)) ?_ ?_ ?_ ?_
        · intro q
          exact ((Lp.aestronglyMeasurable u).mul
            (Complex.continuous_conj.comp (packet_contDiff h q.1.1 (q.2 • q.1.2.val)).continuous).aestronglyMeasurable)
        · intro q
          refine Eventually.of_forall fun y => ?_
          rw [norm_mul, RCLike.norm_conj]; unfold packet
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hδ.le _),
            show Complex.I * ((inner ℝ (q.2 • q.1.2.val) (y - q.1.1) / h : ℝ) : ℂ) =
              ((inner ℝ (q.2 • q.1.2.val) (y - q.1.1) / h : ℝ) : ℂ) * Complex.I by ring,
            Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (gauss_pos _).le]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hCg _) (by positivity)) (norm_nonneg _)
        · have : IsFiniteMeasure (dx Ω) := finite_dx hΩ.2.2.2.1
          exact ((Lp.memLp u).integrable one_le_two).norm.mul_const _
        · refine Eventually.of_forall fun y => ?_
          unfold packet
          have hin : Continuous (fun q : State d × ℝ => inner ℝ (q.2 • q.1.2.val) (y - q.1.1) / h) := by
            have h1 : Continuous (fun q : State d × ℝ => q.2 • q.1.2.val) :=
              continuous_snd.smul (continuous_subtypeVal.comp (continuous_snd.comp continuous_fst))
            have h2 : Continuous (fun q : State d × ℝ => y - q.1.1) :=
              continuous_const.sub (continuous_fst.comp continuous_fst)
            exact (h1.inner h2).div_const h
          have hg : Continuous (fun q : State d × ℝ => gauss ((Real.sqrt h)⁻¹ • (y - q.1.1))) :=
            gauss_contDiff.continuous.comp ((continuous_const_smul (Real.sqrt h)⁻¹).comp
              (continuous_const.sub (continuous_fst.comp continuous_fst)))
          exact continuous_const.mul (Complex.continuous_conj.comp
            ((continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hin)))).mul
              (Complex.continuous_ofReal.comp hg)))
      exact hcont_pair.norm.pow 2
    have hcont_w : Continuous (fun z : State d => weightedPacketWeight Ω h φ S thetaCut z j) := by
      unfold weightedPacketWeight
      refine continuous_of_dominated
        (bound := fun ρ => (Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => (2 ^ (d - 1) * M₀ ^ 2 : ℝ)) ρ) ?_ ?_ ?_ ?_
      · intro z
        exact ((thetaCut_contDiff.continuous.mul (continuous_id.pow _)).mul
          (hcont_p.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
      · intro z
        refine (ae_restrict_mem measurableSet_Ioi).mono fun ρ hρ => ?_
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (thetaCut_nonneg ρ) (pow_nonneg hρ.le _)) (sq_nonneg _))]
        by_cases hmem : ρ ∈ Icc (1 / 2 : ℝ) (3 / 2)
        · rw [indicator_of_mem hmem]
          have h1 : thetaCut ρ * ρ ^ (d - 1) ≤ 2 ^ (d - 1) := by
            have := mul_le_mul (thetaCut_le_one ρ)
              (pow_le_pow_left₀ (by linarith [hmem.1]) (by linarith [hmem.2] : ρ ≤ 2) (d - 1))
              (pow_nonneg (by linarith [hmem.1]) _) zero_le_one
            linarith
          have h2 : ‖pair Ω (S.φ j).f (weightedPacket h φ z.1 (ρ • z.2.val))‖ ^ 2 ≤ M₀ ^ 2 := by
            have hpeq : pair Ω (S.φ j).f (weightedPacket h φ z.1 (ρ • z.2.val)) =
                ⟪packetLp hΩ h z.1 (ρ • z.2.val), mulConjLp hΩ hφ (modeVec hS j)⟫ := by
              rw [← inner_weightedPacketLp_eq_mulConj, inner_weightedPacketLp]
              exact pair_congr (modeVec_ae hS j).symm EventuallyEq.rfl
            rw [hpeq]
            have hcs := norm_inner_le_norm (𝕜 := ℂ) (packetLp hΩ h z.1 (ρ • z.2.val)) (mulConjLp hΩ hφ (modeVec hS j))
            have hp1 : ‖packetLp hΩ h z.1 (ρ • z.2.val)‖ ≤ 1 := packetLp_norm_le_one hΩ hh z.1 (ρ • z.2.val)
            have hu_le : ‖mulConjLp hΩ hφ (modeVec hS j)‖ ^ 2 ≤ M₀ ^ 2 := by
              rw [norm_sq_mulConjLp_mode hΩ hS hφ j]
              unfold modalSqWeight
              have hnorm1 : (∫ y, ‖(S.φ j).f y‖ ^ 2 ∂dx Ω) = 1 := by
                have h1' := hS.2.1 j j; simp only [↓reduceIte] at h1'
                have h2' := congrArg Complex.re h1'; unfold pair at h2'
                have heq : (fun y => (S.φ j).f y * conj ((S.φ j).f y)) = fun y => ((‖(S.φ j).f y‖ ^ 2 : ℝ) : ℂ) := by
                  ext y; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
                rw [heq, integral_complex_ofReal, Complex.ofReal_re, Complex.one_re] at h2'; exact h2'
              have hmode := (hS.1 j).1.1.1.norm.integrable_sq
              calc (∫ y, ‖φ y‖ ^ 2 * ‖(S.φ j).f y‖ ^ 2 ∂dx Ω)
                  ≤ ∫ y, M₀ ^ 2 * ‖(S.φ j).f y‖ ^ 2 ∂dx Ω := by
                    refine integral_mono_ae ?_ (hmode.const_mul (M₀ ^ 2)) ?_
                    · refine (hmode.const_mul (M₀ ^ 2)).mono'
                        ((hφ.continuous.norm.pow 2).aestronglyMeasurable.mul hmode.aestronglyMeasurable) ?_
                      filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with y hy
                      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
                      exact mul_le_mul_of_nonneg_right
                        (pow_le_pow_left₀ (norm_nonneg _) ((hM y (subset_closure hy)).trans (le_max_left M 0)) 2) (sq_nonneg _)
                    · filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with y hy
                      exact mul_le_mul_of_nonneg_right
                        (pow_le_pow_left₀ (norm_nonneg _) ((hM y (subset_closure hy)).trans (le_max_left M 0)) 2) (sq_nonneg _)
                _ = M₀ ^ 2 := by rw [integral_const_mul, hnorm1, mul_one]
            calc ‖⟪packetLp hΩ h z.1 (ρ • z.2.val), mulConjLp hΩ hφ (modeVec hS j)⟫‖ ^ 2
                ≤ (‖packetLp hΩ h z.1 (ρ • z.2.val)‖ * ‖mulConjLp hΩ hφ (modeVec hS j)‖) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) hcs 2
              _ ≤ (1 * ‖mulConjLp hΩ hφ (modeVec hS j)‖) ^ 2 :=
                  pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hp1 (norm_nonneg _)) 2
              _ = ‖mulConjLp hΩ hφ (modeVec hS j)‖ ^ 2 := by rw [one_mul]
              _ ≤ M₀ ^ 2 := hu_le
          exact mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
        · rw [indicator_of_notMem hmem, thetaCut_eq_zero_of_notMem_Ioo (fun hm => hmem ⟨hm.1.le, hm.2.le⟩), zero_mul, zero_mul]
      · exact ((integrableOn_const (by simp : volume (Icc (1 / 2 : ℝ) (3 / 2)) ≠ ⊤)).integrable_indicator measurableSet_Icc).integrableOn
      · refine Eventually.of_forall fun ρ => ?_
        have hpair_map : Continuous (fun z : State d => (z, ρ)) :=
          Continuous.prodMk continuous_id continuous_const
        have hcomp : Continuous (fun z : State d => ‖pair Ω (S.φ j).f (weightedPacket h φ z.1 (ρ • z.2.val))‖ ^ 2) :=
          by simpa only [Function.comp_def] using hcont_p.comp hpair_map
        exact continuous_const.mul hcomp
    exact hcont_w.measurable
  · intro z j
    refine ⟨weightedPacketWeight_nonneg Ω h φ S thetaCut_nonneg z j, ?_⟩
    have hpt : ∀ ρ ∈ Ioi (0 : ℝ),
        thetaCut ρ * ρ ^ (d - 1) * ‖pair Ω (S.φ j).f (weightedPacket h φ z.1 (ρ • z.2.val))‖ ^ 2 ≤
          (Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => (2 ^ (d - 1) * M₀ ^ 2 : ℝ)) ρ := fun ρ hρ => by
      by_cases hmem : ρ ∈ Icc (1 / 2 : ℝ) (3 / 2)
      · rw [indicator_of_mem hmem]
        have h1 : thetaCut ρ * ρ ^ (d - 1) ≤ 2 ^ (d - 1) := by
          have := mul_le_mul (thetaCut_le_one ρ)
            (pow_le_pow_left₀ (by linarith [hmem.1]) (by linarith [hmem.2] : ρ ≤ 2) (d - 1))
            (pow_nonneg (by linarith [hmem.1]) _) zero_le_one
          linarith
        have h2 : ‖pair Ω (S.φ j).f (weightedPacket h φ z.1 (ρ • z.2.val))‖ ^ 2 ≤ M₀ ^ 2 := by
          have hpeq : pair Ω (S.φ j).f (weightedPacket h φ z.1 (ρ • z.2.val)) =
              ⟪packetLp hΩ h z.1 (ρ • z.2.val), mulConjLp hΩ hφ (modeVec hS j)⟫ := by
            rw [← inner_weightedPacketLp_eq_mulConj, inner_weightedPacketLp]
            exact pair_congr (modeVec_ae hS j).symm EventuallyEq.rfl
          rw [hpeq]
          have hcs := norm_inner_le_norm (𝕜 := ℂ) (packetLp hΩ h z.1 (ρ • z.2.val)) (mulConjLp hΩ hφ (modeVec hS j))
          have hp1 : ‖packetLp hΩ h z.1 (ρ • z.2.val)‖ ≤ 1 := packetLp_norm_le_one hΩ hh z.1 (ρ • z.2.val)
          have hu_le : ‖mulConjLp hΩ hφ (modeVec hS j)‖ ^ 2 ≤ M₀ ^ 2 := by
            rw [norm_sq_mulConjLp_mode hΩ hS hφ j]
            unfold modalSqWeight
            have hnorm1 : (∫ y, ‖(S.φ j).f y‖ ^ 2 ∂dx Ω) = 1 := by
              have h1' := hS.2.1 j j; simp only [↓reduceIte] at h1'
              have h2' := congrArg Complex.re h1'; unfold pair at h2'
              have heq : (fun y => (S.φ j).f y * conj ((S.φ j).f y)) = fun y => ((‖(S.φ j).f y‖ ^ 2 : ℝ) : ℂ) := by
                ext y; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
              rw [heq, integral_complex_ofReal, Complex.ofReal_re, Complex.one_re] at h2'; exact h2'
            have hmode := (hS.1 j).1.1.1.norm.integrable_sq
            calc (∫ y, ‖φ y‖ ^ 2 * ‖(S.φ j).f y‖ ^ 2 ∂dx Ω)
                ≤ ∫ y, M₀ ^ 2 * ‖(S.φ j).f y‖ ^ 2 ∂dx Ω := by
                  refine integral_mono_ae ?_ (hmode.const_mul (M₀ ^ 2)) ?_
                  · refine (hmode.const_mul (M₀ ^ 2)).mono'
                      ((hφ.continuous.norm.pow 2).aestronglyMeasurable.mul hmode.aestronglyMeasurable) ?_
                    filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with y hy
                    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
                    exact mul_le_mul_of_nonneg_right
                      (pow_le_pow_left₀ (norm_nonneg _) ((hM y (subset_closure hy)).trans (le_max_left M 0)) 2) (sq_nonneg _)
                  · filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with y hy
                    exact mul_le_mul_of_nonneg_right
                      (pow_le_pow_left₀ (norm_nonneg _) ((hM y (subset_closure hy)).trans (le_max_left M 0)) 2) (sq_nonneg _)
              _ = M₀ ^ 2 := by rw [integral_const_mul, hnorm1, mul_one]
          calc _ ≤ (1 * ‖mulConjLp hΩ hφ (modeVec hS j)‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (hcs.trans (mul_le_mul_of_nonneg_right hp1 (norm_nonneg _))) 2
            _ ≤ M₀ ^ 2 := by rwa [one_mul]
        exact mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
      · rw [indicator_of_notMem hmem, thetaCut_eq_zero_of_notMem_Ioo (fun hm => hmem ⟨hm.1.le, hm.2.le⟩), zero_mul, zero_mul]
    have hintR : IntegrableOn ((Icc (1 / 2 : ℝ) (3 / 2)).indicator fun _ => (2 ^ (d - 1) * M₀ ^ 2 : ℝ)) (Ioi 0) volume :=
      ((integrableOn_const (by simp : volume (Icc (1 / 2 : ℝ) (3 / 2)) ≠ ⊤)).integrable_indicator measurableSet_Icc).integrableOn
    have hintL : IntegrableOn (fun ρ => thetaCut ρ * ρ ^ (d - 1) * ‖pair Ω (S.φ j).f (weightedPacket h φ z.1 (ρ • z.2.val))‖ ^ 2) (Ioi 0) volume := by
      have hc : Continuous (fun ρ : ℝ => ‖pair Ω (S.φ j).f (weightedPacket h φ z.1 (ρ • z.2.val))‖ ^ 2) := by
        let u := mulConjLp hΩ hφ (modeVec hS j)
        have hpeq : ∀ ρ : ℝ, pair Ω (S.φ j).f (weightedPacket h φ z.1 (ρ • z.2.val)) = pair Ω u (packet h z.1 (ρ • z.2.val)) := fun ρ => by
          rw [← inner_packetLp hΩ, ← inner_weightedPacketLp_eq_mulConj, inner_weightedPacketLp]
          exact pair_congr (modeVec_ae hS j).symm EventuallyEq.rfl
        simp_rw [hpeq]
        have hδ : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
        have hCg : ∀ y : V d, gauss y ≤ Real.pi ^ (-(d : ℝ) / 4) := fun y => by
          unfold gauss; exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ‖y‖]))
        refine (continuous_of_dominated
          (bound := fun y => ‖(u : Func d) y‖ * (Real.sqrt h ^ (-(d : ℝ) / 2) * Real.pi ^ (-(d : ℝ) / 4))) ?_ ?_ ?_ ?_).norm.pow 2
        · intro ρ
          exact ((Lp.aestronglyMeasurable u).mul
            (Complex.continuous_conj.comp (packet_contDiff h z.1 (ρ • z.2.val)).continuous).aestronglyMeasurable)
        · intro ρ; refine Eventually.of_forall fun y => ?_
          rw [norm_mul, RCLike.norm_conj]; unfold packet
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hδ.le _),
            show Complex.I * ((inner ℝ (ρ • z.2.val) (y - z.1) / h : ℝ) : ℂ) =
              ((inner ℝ (ρ • z.2.val) (y - z.1) / h : ℝ) : ℂ) * Complex.I by ring,
            Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (gauss_pos _).le]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hCg _) (by positivity)) (norm_nonneg _)
        · have : IsFiniteMeasure (dx Ω) := finite_dx hΩ.2.2.2.1
          exact ((Lp.memLp u).integrable one_le_two).norm.mul_const _
        · refine Eventually.of_forall fun y => ?_
          unfold packet
          have hin : Continuous (fun ρ : ℝ => inner ℝ (ρ • z.2.val) (y - z.1) / h) :=
            ((continuous_id.smul continuous_const).inner continuous_const).div_const h
          exact continuous_const.mul (Complex.continuous_conj.comp
            ((continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hin)))).mul continuous_const))
      exact (((thetaCut_contDiff.continuous.mul (continuous_id.pow _)).mul hc).integrable_of_hasCompactSupport
        ((thetaCut_hasCompactSupport.mul_right).mul_right)).integrableOn
    calc weightedPacketWeight Ω h φ S thetaCut z j
        ≤ ∫ ρ in Ioi (0 : ℝ), (Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => (2 ^ (d - 1) * M₀ ^ 2 : ℝ)) ρ :=
          setIntegral_mono_on hintL hintR measurableSet_Ioi hpt
      _ ≤ ∫ ρ : ℝ, (Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => (2 ^ (d - 1) * M₀ ^ 2 : ℝ)) ρ :=
          setIntegral_le_integral
            ((integrableOn_const (by simp : volume (Icc (1 / 2 : ℝ) (3 / 2)) ≠ ⊤)).integrable_indicator measurableSet_Icc)
            (Eventually.of_forall fun ρ => indicator_nonneg (fun _ _ => by positivity) ρ)
      _ = 2 ^ (d - 1) * M₀ ^ 2 := by
          rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
            Real.volume_real_Icc_of_le (by norm_num)]; norm_num

/-- **Exact Positivity (`eq:positive`, `main.tex:2107–2110`)**:
`0 ≤ weightedRestWeight ≤ modalSqWeight` for every mode `j` and measurable `G`. -/
theorem weightedRestWeight_bounds (hΩ : Domain Ω) {σ : V d → ℝ} (hS : BasisFor Ω D σ S)
    {φ : Func d} (hφ : ContDiff ℝ ∞ φ) {h : ℝ} (hh : 0 < h)
    {G : Set (State d)} (hG : MeasurableSet G) (j : ℕ) :
    0 ≤ weightedRestWeight Ω h φ S thetaCut G j ∧
      weightedRestWeight Ω h φ S thetaCut G j ≤ modalSqWeight Ω S φ j := by
  have hd : 1 ≤ d := le_trans (by decide) hΩ.1
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  have : Nontrivial (V d) := inferInstance
  let u : Space Ω := mulConjLp hΩ hφ (modeVec hS j)
  have hu_norm : ‖u‖ ^ 2 = modalSqWeight Ω S φ j := norm_sq_mulConjLp_mode hΩ hS hφ j
  have hpw_nn : ∀ z, 0 ≤ weightedPacketWeight Ω h φ S thetaCut z j :=
    fun z => weightedPacketWeight_nonneg Ω h φ S thetaCut_nonneg z j
  have hle_top : weightedRestWeight Ω h φ S thetaCut G j ≤ modalSqWeight Ω S φ j := by
    unfold weightedRestWeight
    have h1 : 0 ≤ (2 * Real.pi * h) ^ (-(d : ℝ)) * ∫ z in G, weightedPacketWeight Ω h φ S thetaCut z j ∂liouville Ω :=
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (setIntegral_nonneg hG fun z _ => hpw_nn z)
    linarith
  refine ⟨?_, hle_top⟩
  -- Polar-coordinate upper bound via `resolution_identity hΩ hh u`
  have hpair_eq : ∀ (x p : V d),
      ‖pair Ω (S.φ j).f (weightedPacket h φ x p)‖ ^ 2 = ‖⟪packetLp hΩ h x p, u⟫‖ ^ 2 := fun x p => by
    rw [← inner_weightedPacketLp_eq_mulConj, inner_weightedPacketLp]
    exact congrArg (fun z => ‖z‖ ^ 2) (pair_congr (modeVec_ae hS j).symm EventuallyEq.rfl)
  have hpolar : ∀ x : V d,
      (∫⁻ v : Dir d, ENNReal.ofReal (weightedPacketWeight Ω h φ S thetaCut (x, v) j) ∂directions d) ≤
        ∫⁻ p : V d, ENNReal.ofReal (‖⟪packetLp hΩ h x p, u⟫‖ ^ 2) := fun x => by
    have hmp := (volume : Measure (V d)).measurePreserving_homeomorphUnitSphereProd
    have hmeas_p : Measurable (fun p : V d => ENNReal.ofReal (‖⟪packetLp hΩ h x p, u⟫‖ ^ 2)) := by
      have hδ : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
      have hCg : ∀ y : V d, gauss y ≤ Real.pi ^ (-(d : ℝ) / 4) := fun y => by
        unfold gauss; exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ‖y‖]))
      have hcont_pair : Continuous (fun p : V d => pair Ω u (packet h x p)) := by
        refine continuous_of_dominated
          (bound := fun y => ‖(u : Func d) y‖ * (Real.sqrt h ^ (-(d : ℝ) / 2) * Real.pi ^ (-(d : ℝ) / 4))) ?_ ?_ ?_ ?_
        · intro p
          exact ((Lp.aestronglyMeasurable u).mul
            (Complex.continuous_conj.comp (packet_contDiff h x p).continuous).aestronglyMeasurable)
        · intro p; refine Eventually.of_forall fun y => ?_
          rw [norm_mul, RCLike.norm_conj]; unfold packet
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hδ.le _),
            show Complex.I * ((inner ℝ p (y - x) / h : ℝ) : ℂ) = ((inner ℝ p (y - x) / h : ℝ) : ℂ) * Complex.I by ring,
            Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (gauss_pos _).le]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hCg _) (by positivity)) (norm_nonneg _)
        · have : IsFiniteMeasure (dx Ω) := finite_dx hΩ.2.2.2.1
          exact ((Lp.memLp u).integrable one_le_two).norm.mul_const _
        · refine Eventually.of_forall fun y => ?_
          unfold packet
          have hin : Continuous (fun p : V d => inner ℝ p (y - x) / h) := (continuous_id.inner continuous_const).div_const h
          exact continuous_const.mul (Complex.continuous_conj.comp
            ((continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hin)))).mul continuous_const))
      have hc : Continuous (fun p : V d => ‖⟪packetLp hΩ h x p, u⟫‖ ^ 2) := by
        simp_rw [inner_packetLp]; exact hcont_pair.norm.pow 2
      exact hc.measurable.ennreal_ofReal
    have heq_pol : (∫⁻ p : V d, ENNReal.ofReal (‖⟪packetLp hΩ h x p, u⟫‖ ^ 2)) =
        ∫⁻ v : Dir d, ∫⁻ ρ in Ioi (0 : ℝ),
          ENNReal.ofReal (ρ ^ (d - 1) * ‖⟪packetLp hΩ h x (ρ • v.val), u⟫‖ ^ 2) ∂volume ∂directions d := by
      have h0 : (∫⁻ p : ({(0 : V d)}ᶜ : Set (V d)),
            ENNReal.ofReal (‖⟪packetLp hΩ h x p.val, u⟫‖ ^ 2) ∂(volume.comap Subtype.val)) =
          ∫⁻ p : V d, ENNReal.ofReal (‖⟪packetLp hΩ h x p, u⟫‖ ^ 2) := by
        have hrc : (volume : Measure (V d)).restrict ({(0 : V d)}ᶜ : Set (V d)) = volume :=
          Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (by simp))
        rw [lintegral_subtype_comap (f := fun p : V d => ENNReal.ofReal (‖⟪packetLp hΩ h x p, u⟫‖ ^ 2))
          (measurableSet_singleton _).compl, hrc]
      rw [← h0]
      have h1 := hmp.lintegral_comp_emb (Homeomorph.measurableEmbedding _)
        (f := fun q : Dir d × Ioi (0 : ℝ) => ENNReal.ofReal (‖⟪packetLp hΩ h x (q.2.1 • q.1.1), u⟫‖ ^ 2))
      have hpt : (∫⁻ p : ({(0 : V d)}ᶜ : Set (V d)),
            ENNReal.ofReal (‖⟪packetLp hΩ h x p.val, u⟫‖ ^ 2) ∂(volume.comap Subtype.val)) =
          ∫⁻ p : ({(0 : V d)}ᶜ : Set (V d)),
            ENNReal.ofReal (‖⟪packetLp hΩ h x ((homeomorphUnitSphereProd (V d) p).2.1 •
              (homeomorphUnitSphereProd (V d) p).1.1), u⟫‖ ^ 2) ∂(volume.comap Subtype.val) :=
        lintegral_congr fun p => by simp [homeomorphUnitSphereProd, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr p.2)]
      rw [hpt, h1, lintegral_prod]
      · refine lintegral_congr fun v => ?_
        have hvol_ioi : Measure.volumeIoiPow (Module.finrank ℝ (V d) - 1) =
            (volume.comap Subtype.val).withDensity fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ (d - 1)) := by
          simp [Measure.volumeIoiPow]
        rw [hvol_ioi]; dsimp only
        rw [lintegral_withDensity_eq_lintegral_mul _
          (f := fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ (d - 1)))
          (g := fun r : Ioi (0 : ℝ) => ENNReal.ofReal (‖⟪packetLp hΩ h x (r.1 • v.val), u⟫‖ ^ 2))
          (ENNReal.continuous_ofReal.measurable.comp (continuous_subtypeVal.pow (d - 1)).measurable)
          (hmeas_p.comp (continuous_subtypeVal.smul continuous_const).measurable)]
        simp only [Pi.mul_apply]
        rw [lintegral_subtype_comap
          (f := fun ρ : ℝ => ENNReal.ofReal (ρ ^ (d - 1)) * ENNReal.ofReal (‖⟪packetLp hΩ h x (ρ • v.val), u⟫‖ ^ 2))
          measurableSet_Ioi]
        exact setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ => (ENNReal.ofReal_mul (pow_nonneg hρ.le _)).symm
      · exact (hmeas_p.comp ((continuous_subtypeVal.comp continuous_snd).smul
          (continuous_subtypeVal.comp continuous_fst) |>.measurable)).aemeasurable
    rw [heq_pol]
    refine lintegral_mono fun v => ?_
    have hof_le : ENNReal.ofReal (weightedPacketWeight Ω h φ S thetaCut (x, v) j) ≤
        ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (thetaCut ρ * ρ ^ (d - 1) * ‖pair Ω (S.φ j).f (weightedPacket h φ x (ρ • v.val))‖ ^ 2) := by
      unfold weightedPacketWeight
      by_cases hi : IntegrableOn (fun ρ => thetaCut ρ * ρ ^ (d - 1) * ‖pair Ω (S.φ j).f (weightedPacket h φ x (ρ • v.val))‖ ^ 2) (Ioi 0) volume
      · exact (ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_mem measurableSet_Ioi).mono fun ρ hρ =>
          mul_nonneg (mul_nonneg (thetaCut_nonneg ρ) (pow_nonneg hρ.le _)) (sq_nonneg _))).le
      · rw [integral_undef hi, ENNReal.ofReal_zero]; exact zero_le
    refine hof_le.trans (setLIntegral_mono' measurableSet_Ioi fun ρ hρ => ?_)
    rw [hpair_eq]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    exact (mul_le_mul_of_nonneg_right (thetaCut_le_one ρ) (pow_nonneg hρ.le _)).trans_eq (one_mul _)
  have hcpos : 0 < 2 * Real.pi * h := by positivity
  have hres := resolution_identity hΩ hh u
  rw [hu_norm] at hres
  have hfull : (∫ x : V d, ∫ p : V d, ‖⟪packetLp hΩ h x p, u⟫‖ ^ 2) =
      (2 * Real.pi * h) ^ d * modalSqWeight Ω S φ j := by
    have h1 := congrArg (fun r => (2 * Real.pi * h) ^ (d : ℝ) * r) hres
    rw [← mul_assoc, ← Real.rpow_add hcpos, add_neg_cancel, Real.rpow_zero, one_mul, Real.rpow_natCast] at h1
    exact h1
  have hres_l : (∫⁻ x : V d, ∫⁻ p : V d, ENNReal.ofReal (‖⟪packetLp hΩ h x p, u⟫‖ ^ 2)) =
      ENNReal.ofReal ((2 * Real.pi * h) ^ d * modalSqWeight Ω S φ j) := by
    have hint_p : ∀ x : V d, Integrable (fun p : V d => ‖⟪packetLp hΩ h x p, u⟫‖ ^ 2) volume := fun x => by
      by_cases hu0 : ‖u‖ = 0
      · have hu_eq : u = 0 := norm_eq_zero.mp hu0
        simp [hu_eq]
      · by_contra hnot
        have hrm := resolution_momentum hΩ hh x u
        rw [integral_undef hnot] at hrm
        have hc : 0 < (2 * Real.pi * h) ^ d * (Real.sqrt h) ^ (-(d : ℝ)) := by positivity
        have hiz : (∫ y, ‖u y‖ ^ 2 * gauss ((Real.sqrt h)⁻¹ • (y - x)) ^ 2 ∂dx Ω) = 0 :=
          (mul_eq_zero.mp hrm.symm).resolve_left hc.ne'
        have hgi : Integrable (fun y => ‖u y‖ ^ 2 * gauss ((Real.sqrt h)⁻¹ • (y - x)) ^ 2) (dx Ω) := by
          have hg_bd : ∀ y : V d, gauss ((Real.sqrt h)⁻¹ • (y - x)) ^ 2 ≤ Real.pi ^ (-(d : ℝ) / 2) := fun y => by
            unfold gauss
            rw [mul_pow, ← Real.rpow_natCast (Real.pi ^ _), ← Real.rpow_mul Real.pi_pos.le,
              show -(d : ℝ) / 4 * ((2 : ℕ) : ℝ) = -(d : ℝ) / 2 by push_cast; ring]
            exact mul_le_of_le_one_right (by positivity)
              (pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ‖(Real.sqrt h)⁻¹ • (y - x)‖])))
          refine ((Lp.memLp u).norm.integrable_sq.mul_const (Real.pi ^ (-(d : ℝ) / 2))).mono'
            (((continuous_pow 2).comp_stronglyMeasurable (Lp.stronglyMeasurable u).norm).aestronglyMeasurable.mul
              ((gauss_contDiff.continuous.comp ((continuous_const_smul (Real.sqrt h)⁻¹).comp
                (continuous_id.sub continuous_const))).pow 2).aestronglyMeasurable)
            (Eventually.of_forall fun y => by
              rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
              exact mul_le_mul_of_nonneg_left (hg_bd y) (sq_nonneg _))
        have hae0 := (integral_eq_zero_iff_of_nonneg (fun y => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hgi).mp hiz
        have haeu : (fun y => ‖u y‖ ^ 2) =ᵐ[dx Ω] 0 := hae0.mono fun y hy =>
          (mul_eq_zero.mp hy).resolve_right (pow_ne_zero 2 (gauss_pos _).ne')
        have hnsq : ‖u‖ ^ 2 = 0 := by rw [← L2_sq, integral_congr_ae haeu]; simp
        exact hu0 (sq_eq_zero_iff.mp hnsq)
    have houter_int : Integrable (fun x : V d => ∫ p : V d, ‖⟪packetLp hΩ h x p, u⟫‖ ^ 2) volume := by
      by_cases hu0 : ‖u‖ = 0
      · have hu_eq : u = 0 := norm_eq_zero.mp hu0
        simp [hu_eq]
      · by_contra hnot
        rw [integral_undef hnot] at hfull
        have hpos : 0 < (2 * Real.pi * h) ^ d * modalSqWeight Ω S φ j := by
          rw [← hu_norm]
          exact mul_pos (by positivity) (pow_pos (lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)) 2)
        linarith
    rw [← hfull, ofReal_integral_eq_lintegral_ofReal houter_int
      (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)]
    exact lintegral_congr fun x =>
      (ofReal_integral_eq_lintegral_ofReal (hint_p x) (Eventually.of_forall fun _ => sq_nonneg _)).symm
  obtain ⟨_, _, _, _, hm_w, _⟩ := weightedPacketWeight_measurable_and_le hΩ hS hφ hh
  have : IsFiniteMeasure (directions d) := by unfold directions; infer_instance
  have hliou_le : liouville Ω ≤ (volume : Measure (V d)).prod (directions d) := by
    unfold liouville dx; exact Measure.prod_mono Measure.restrict_le_self le_rfl
  have hG_le : ENNReal.ofReal (∫ z in G, weightedPacketWeight Ω h φ S thetaCut z j ∂liouville Ω) ≤
      ENNReal.ofReal ((2 * Real.pi * h) ^ d * modalSqWeight Ω S φ j) := by
    calc ENNReal.ofReal (∫ z in G, weightedPacketWeight Ω h φ S thetaCut z j ∂liouville Ω)
        ≤ ∫⁻ z in G, ENNReal.ofReal (weightedPacketWeight Ω h φ S thetaCut z j) ∂liouville Ω := by
          by_cases hi : IntegrableOn (fun z => weightedPacketWeight Ω h φ S thetaCut z j) G (liouville Ω)
          · exact (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hpw_nn)).le
          · rw [integral_undef hi, ENNReal.ofReal_zero]; exact zero_le
      _ ≤ ∫⁻ z, ENNReal.ofReal (weightedPacketWeight Ω h φ S thetaCut z j) ∂((volume : Measure (V d)).prod (directions d)) :=
          (setLIntegral_le_lintegral G _).trans (lintegral_mono' hliou_le le_rfl)
      _ = ∫⁻ x : V d, ∫⁻ v : Dir d, ENNReal.ofReal (weightedPacketWeight Ω h φ S thetaCut (x, v) j) ∂directions d :=
          lintegral_prod _ (hm_w j).ennreal_ofReal.aemeasurable
      _ ≤ ∫⁻ x : V d, ∫⁻ p : V d, ENNReal.ofReal (‖⟪packetLp hΩ h x p, u⟫‖ ^ 2) := lintegral_mono hpolar
      _ = ENNReal.ofReal ((2 * Real.pi * h) ^ d * modalSqWeight Ω S φ j) := hres_l
  have hG_real : (∫ z in G, weightedPacketWeight Ω h φ S thetaCut z j ∂liouville Ω) ≤
      (2 * Real.pi * h) ^ d * modalSqWeight Ω S φ j :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (pow_nonneg hcpos.le _) (modalSqWeight_nonneg Ω S φ j))).mp hG_le
  have hmul := mul_le_mul_of_nonneg_left hG_real (Real.rpow_nonneg hcpos.le (-(d : ℝ)))
  rw [← mul_assoc, ← Real.rpow_natCast (2 * Real.pi * h) d, ← Real.rpow_add hcpos,
    neg_add_cancel, Real.rpow_zero, one_mul] at hmul
  unfold weightedRestWeight; linarith

/-- Summability and uniform `L²`-Parseval bound for `j ↦ weightedPacketWeight Ω h φ S thetaCut z j`. -/
theorem summable_weightedPacketWeight_thetaCut (hΩ : Domain Ω) {σ : V d → ℝ} (hS : BasisFor Ω D σ S)
    {φ : Func d} (hφ : ContDiff ℝ ∞ φ) {h : ℝ} (hh : 0 < h) (z : State d) :
    ∃ M_φ : ℝ, 0 ≤ M_φ ∧
      (∀ y ∈ closure Ω, ‖φ y‖ ^ 2 ≤ M_φ) ∧
      Summable (fun j : ℕ => weightedPacketWeight Ω h φ S thetaCut z j) ∧
      (∑' j : ℕ, weightedPacketWeight Ω h φ S thetaCut z j) ≤ 2 ^ (d - 1) * M_φ := by
  obtain ⟨M, hM⟩ := hΩ.2.2.2.1.isCompact_closure.exists_bound_of_continuousOn hφ.continuous.continuousOn
  let M₀ : ℝ := max M 0
  have hM₀ : 0 ≤ M₀ := le_max_right M 0
  have hbd_φ : ∀ y ∈ closure Ω, ‖φ y‖ ^ 2 ≤ M₀ ^ 2 := fun y hy =>
    pow_le_pow_left₀ (norm_nonneg _) ((hM y hy).trans (le_max_left M 0)) 2
  have hnorm_wp : ∀ ρ : ℝ, ‖weightedPacketLp hΩ h hφ z.1 (ρ • z.2.val)‖ ^ 2 ≤ M₀ ^ 2 := fun ρ => by
    have h1 : ‖weightedPacketLp hΩ h hφ z.1 (ρ • z.2.val)‖ ^ 2 =
        ∫ y, ‖weightedPacket h φ z.1 (ρ • z.2.val) y‖ ^ 2 ∂dx Ω := by
      rw [← L2_sq]
      exact integral_congr_ae ((weightedPacketLp_ae hΩ h hφ z.1 (ρ • z.2.val)).mono fun y hy => by dsimp only; rw [hy])
    have hp1 : (∫ y, ‖packet h z.1 (ρ • z.2.val) y‖ ^ 2 ∂dx Ω) ≤ 1 := by
      have hsq : ‖packetLp hΩ h z.1 (ρ • z.2.val)‖ ^ 2 ≤ 1 := by
        have := packetLp_norm_le_one hΩ hh z.1 (ρ • z.2.val)
        nlinarith [norm_nonneg (packetLp hΩ h z.1 (ρ • z.2.val))]
      have hp_eq : (∫ y, ‖(packetLp hΩ h z.1 (ρ • z.2.val) : Func d) y‖ ^ 2 ∂dx Ω) =
          ∫ y, ‖packet h z.1 (ρ • z.2.val) y‖ ^ 2 ∂dx Ω :=
        integral_congr_ae ((packetLp_ae hΩ h z.1 (ρ • z.2.val)).mono fun y hy => by dsimp only; rw [hy])
      rw [← L2_sq, hp_eq] at hsq
      exact hsq
    rw [h1]
    have hpi : Integrable (fun y => ‖packet h z.1 (ρ • z.2.val) y‖ ^ 2) (dx Ω) :=
      (packet_memLp hΩ h z.1 (ρ • z.2.val)).norm.integrable_sq
    calc (∫ y, ‖weightedPacket h φ z.1 (ρ • z.2.val) y‖ ^ 2 ∂dx Ω)
        ≤ ∫ y, M₀ ^ 2 * ‖packet h z.1 (ρ • z.2.val) y‖ ^ 2 ∂dx Ω := by
          refine integral_mono_ae ((weightedPacket_memLp hΩ h hφ z.1 (ρ • z.2.val)).norm.integrable_sq)
            (hpi.const_mul (M₀ ^ 2)) ?_
          filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with y hy
          unfold weightedPacket; rw [norm_mul, mul_pow]
          exact mul_le_mul_of_nonneg_right (hbd_φ y (subset_closure hy)) (sq_nonneg _)
      _ = M₀ ^ 2 * ∫ y, ‖packet h z.1 (ρ • z.2.val) y‖ ^ 2 ∂dx Ω := integral_const_mul _ _
      _ ≤ M₀ ^ 2 * 1 := mul_le_mul_of_nonneg_left hp1 (sq_nonneg _)
      _ = M₀ ^ 2 := mul_one _
  have hparseval : ∀ ρ : ℝ,
      (∑' j : ℕ, ENNReal.ofReal (‖pair Ω (S.φ j).f (weightedPacket h φ z.1 (ρ • z.2.val))‖ ^ 2)) ≤
        ENNReal.ofReal (M₀ ^ 2) := fun ρ => by
    let w := weightedPacketLp hΩ h hφ z.1 (ρ • z.2.val)
    have hcoeff_eq : ∀ j : ℕ, ‖pair Ω (S.φ j).f (weightedPacket h φ z.1 (ρ • z.2.val))‖ ^ 2 =
        ‖Dyn.coeff hS w j‖ ^ 2 := fun j => by
      rw [coeff_eq_pair hS w j]
      have hsymm : ‖pair Ω (S.φ j).f (weightedPacket h φ z.1 (ρ • z.2.val))‖ =
          ‖pair Ω (weightedPacket h φ z.1 (ρ • z.2.val)) (S.φ j).f‖ := norm_pair_symm Ω _ _
      rw [hsymm]
      exact congrArg (fun c => ‖c‖ ^ 2)
        ((pair_congr (weightedPacketLp_ae hΩ h hφ z.1 (ρ • z.2.val)) (EventuallyEq.refl _ _)).symm)
    simp_rw [hcoeff_eq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (summable_coeff_sq hS w), tsum_coeff_sq hS w]
    exact ENNReal.ofReal_le_ofReal (hnorm_wp ρ)
  have hcont_j : ∀ j : ℕ, Continuous (fun ρ : ℝ =>
      thetaCut ρ * ρ ^ (d - 1) * ‖pair Ω (S.φ j).f (weightedPacket h φ z.1 (ρ • z.2.val))‖ ^ 2) := fun j => by
    let u := mulConjLp hΩ hφ (modeVec hS j)
    have hpeq : ∀ ρ : ℝ, pair Ω (S.φ j).f (weightedPacket h φ z.1 (ρ • z.2.val)) = pair Ω u (packet h z.1 (ρ • z.2.val)) := fun ρ => by
      rw [← inner_packetLp hΩ, ← inner_weightedPacketLp_eq_mulConj, inner_weightedPacketLp]
      exact pair_congr (modeVec_ae hS j).symm EventuallyEq.rfl
    have hc : Continuous (fun ρ : ℝ => ‖pair Ω (S.φ j).f (weightedPacket h φ z.1 (ρ • z.2.val))‖ ^ 2) := by
      simp_rw [hpeq]
      have hδ : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
      have hCg : ∀ y : V d, gauss y ≤ Real.pi ^ (-(d : ℝ) / 4) := fun y => by
        unfold gauss; exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ‖y‖]))
      refine (continuous_of_dominated
        (bound := fun y => ‖(u : Func d) y‖ * (Real.sqrt h ^ (-(d : ℝ) / 2) * Real.pi ^ (-(d : ℝ) / 4))) ?_ ?_ ?_ ?_).norm.pow 2
      · intro ρ
        exact ((Lp.aestronglyMeasurable u).mul
          (Complex.continuous_conj.comp (packet_contDiff h z.1 (ρ • z.2.val)).continuous).aestronglyMeasurable)
      · intro ρ; refine Eventually.of_forall fun y => ?_
        rw [norm_mul, RCLike.norm_conj]; unfold packet
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hδ.le _),
          show Complex.I * ((inner ℝ (ρ • z.2.val) (y - z.1) / h : ℝ) : ℂ) =
            ((inner ℝ (ρ • z.2.val) (y - z.1) / h : ℝ) : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (gauss_pos _).le]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hCg _) (by positivity)) (norm_nonneg _)
      · have : IsFiniteMeasure (dx Ω) := finite_dx hΩ.2.2.2.1
        exact ((Lp.memLp u).integrable one_le_two).norm.mul_const _
      · refine Eventually.of_forall fun y => ?_
        unfold packet
        have hin : Continuous (fun ρ : ℝ => inner ℝ (ρ • z.2.val) (y - z.1) / h) :=
          ((continuous_id.smul continuous_const).inner continuous_const).div_const h
        exact continuous_const.mul (Complex.continuous_conj.comp
          ((continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hin)))).mul continuous_const))
    exact (thetaCut_contDiff.continuous.mul (continuous_id.pow _)).mul hc
  have hint_j : ∀ j : ℕ, IntegrableOn (fun ρ : ℝ =>
      thetaCut ρ * ρ ^ (d - 1) * ‖pair Ω (S.φ j).f (weightedPacket h φ z.1 (ρ • z.2.val))‖ ^ 2) (Ioi 0) volume := fun j =>
    ((hcont_j j).integrable_of_hasCompactSupport ((thetaCut_hasCompactSupport.mul_right).mul_right)).integrableOn
  have htsum_l : (∑' j : ℕ, ENNReal.ofReal (weightedPacketWeight Ω h φ S thetaCut z j)) ≤
      ENNReal.ofReal (2 ^ (d - 1) * M₀ ^ 2) := by
    have h1 : ∀ j : ℕ, ENNReal.ofReal (weightedPacketWeight Ω h φ S thetaCut z j) =
        ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (thetaCut ρ * ρ ^ (d - 1) *
          ‖pair Ω (S.φ j).f (weightedPacket h φ z.1 (ρ • z.2.val))‖ ^ 2) := fun j =>
      ofReal_integral_eq_lintegral_ofReal (hint_j j) ((ae_restrict_mem measurableSet_Ioi).mono fun ρ hρ =>
        mul_nonneg (mul_nonneg (thetaCut_nonneg ρ) (pow_nonneg hρ.le _)) (sq_nonneg _))
    simp_rw [h1]
    rw [← lintegral_tsum fun j => (hcont_j j).measurable.ennreal_ofReal.aemeasurable]
    calc (∫⁻ ρ in Ioi (0 : ℝ), ∑' j : ℕ, ENNReal.ofReal (thetaCut ρ * ρ ^ (d - 1) *
            ‖pair Ω (S.φ j).f (weightedPacket h φ z.1 (ρ • z.2.val))‖ ^ 2))
        ≤ ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ((Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => (2 ^ (d - 1) * M₀ ^ 2 : ℝ)) ρ) := by
          refine setLIntegral_mono' measurableSet_Ioi fun ρ hρ => ?_
          have hpull : (∑' j : ℕ, ENNReal.ofReal (thetaCut ρ * ρ ^ (d - 1) *
                ‖pair Ω (S.φ j).f (weightedPacket h φ z.1 (ρ • z.2.val))‖ ^ 2)) =
              ENNReal.ofReal (thetaCut ρ * ρ ^ (d - 1)) *
                ∑' j : ℕ, ENNReal.ofReal (‖pair Ω (S.φ j).f (weightedPacket h φ z.1 (ρ • z.2.val))‖ ^ 2) := by
            rw [← ENNReal.tsum_mul_left]
            exact tsum_congr fun j => ENNReal.ofReal_mul (mul_nonneg (thetaCut_nonneg ρ) (pow_nonneg hρ.le _))
          rw [hpull]
          by_cases hmem : ρ ∈ Icc (1 / 2 : ℝ) (3 / 2)
          · rw [indicator_of_mem hmem, ENNReal.ofReal_mul (pow_nonneg (by norm_num) (d - 1))]
            have hth : thetaCut ρ * ρ ^ (d - 1) ≤ 2 ^ (d - 1) := by
              have := mul_le_mul (thetaCut_le_one ρ)
                (pow_le_pow_left₀ (by linarith [hmem.1]) (by linarith [hmem.2] : ρ ≤ 2) (d - 1))
                (pow_nonneg (by linarith [hmem.1]) _) zero_le_one
              linarith
            exact mul_le_mul' (ENNReal.ofReal_le_ofReal hth) (hparseval ρ)
          · rw [indicator_of_notMem hmem, thetaCut_eq_zero_of_notMem_Ioo (fun hm => hmem ⟨hm.1.le, hm.2.le⟩),
              zero_mul, ENNReal.ofReal_zero, zero_mul]
      _ ≤ ∫⁻ ρ : ℝ, ENNReal.ofReal ((Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => (2 ^ (d - 1) * M₀ ^ 2 : ℝ)) ρ) :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (2 ^ (d - 1) * M₀ ^ 2) := by
          have hi : Integrable ((Icc (1 / 2 : ℝ) (3 / 2)).indicator fun _ => (2 ^ (d - 1) * M₀ ^ 2 : ℝ)) volume :=
            (integrableOn_const (by simp : volume (Icc (1 / 2 : ℝ) (3 / 2)) ≠ ⊤)).integrable_indicator measurableSet_Icc
          rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => indicator_nonneg (fun _ _ => by positivity) _),
            integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
            Real.volume_real_Icc_of_le (by norm_num)]; norm_num
  have hpw_nn : ∀ j, 0 ≤ weightedPacketWeight Ω h φ S thetaCut z j :=
    fun j => weightedPacketWeight_nonneg Ω h φ S thetaCut_nonneg z j
  have hne_top : (∑' j : ℕ, ENNReal.ofReal (weightedPacketWeight Ω h φ S thetaCut z j)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top htsum_l
  have hsumm : Summable (fun j : ℕ => weightedPacketWeight Ω h φ S thetaCut z j) :=
    (ENNReal.summable_toReal hne_top).congr fun j => ENNReal.toReal_ofReal (hpw_nn j)
  have hle : (∑' j : ℕ, weightedPacketWeight Ω h φ S thetaCut z j) ≤ 2 ^ (d - 1) * M₀ ^ 2 := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ENNReal.ofReal_tsum_of_nonneg hpw_nn hsumm]
    exact htsum_l
  exact ⟨M₀ ^ 2, sq_nonneg _, hbd_φ, hsumm, hle⟩

/-- Global polynomial eigenvalue growth for ANY `Partition Ω D` and `BasisFor Ω D 0 S`. -/
theorem count_growth_global_partition (hΩ : Domain Ω) {D : Set (V d)} (hD : Partition Ω D)
    {S : Spectrum d} (hS : BasisFor Ω D 0 S) :
    ∃ B : ℝ, 0 < B ∧ ∀ r : ℝ, 0 ≤ r → count S.μ .closed 1 r ≤ B * (1 + r) ^ d := by
  have hD_meas : MeasurableSet D := hD.2.1.measurableSet
  have hreal : Upgrade58.NonlocalRobinTraceNorm.Realization Ω D (Upgrade58.NonlocalRobinTraceNorm.constantOp Ω 0) S :=
    (Upgrade58.NonlocalRobinTraceNorm.constantOp_iff hD_meas 0).mpr hS
  obtain ⟨B₀, hB₀, hgrowth_ev⟩ := Upgrade58.NonlocalRobinTraceNorm.count_growth hΩ hD_meas
    (Upgrade58.NonlocalRobinTraceNorm.constantOp_symm Ω 0) hreal
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hgrowth_ev
  let R₁ : ℝ := max R₀ 1
  let B : ℝ := max (B₀ + 1) (count S.μ .closed 1 R₁ + 1)
  have hB : 0 < B := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨B, hB, fun r hr => ?_⟩
  by_cases hge : R₁ ≤ r
  · have hr_R0 : R₀ ≤ r := le_trans (le_max_left _ _) hge
    calc count S.μ .closed 1 r ≤ B₀ * r ^ d := hR₀ r hr_R0 .closed
      _ ≤ B * (1 + r) ^ d := mul_le_mul (le_trans (by linarith) (le_max_left _ _))
          (pow_le_pow_left₀ hr (by linarith) d) (pow_nonneg hr d) hB.le
  · push Not at hge
    have hmono : count S.μ .closed 1 r ≤ count S.μ .closed 1 R₁ := by
      unfold count
      have hfin : ({j : ℕ | S.μ j ^ 1 ≤ R₁ ^ (2 * 1)} : Set ℕ).Finite := by
        obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp hS.2.2.2 (R₁ ^ 2 + 1))
        refine (Set.finite_lt_nat N).subset fun j hj => ?_
        by_contra hlt; have := hN j (Nat.not_lt.mp hlt); simp only [Set.mem_ofPred_eq, pow_one, mul_one] at hj; linarith
      have hsub : {j : ℕ | Cut.closed.test (S.μ j ^ 1) (r ^ (2 * 1))} ⊆
          {j : ℕ | Cut.closed.test (S.μ j ^ 1) (R₁ ^ (2 * 1))} := fun j hj => by
        simp only [Set.mem_ofPred_eq, Cut.test, pow_one, mul_one] at hj ⊢
        exact hj.trans (pow_le_pow_left₀ hr hge.le 2)
      exact Nat.cast_le.mpr (Set.ncard_le_ncard hsub hfin)
    have hpow : (1 : ℝ) ≤ (1 + r) ^ d := one_le_pow₀ (by linarith)
    calc count S.μ .closed 1 r ≤ count S.μ .closed 1 R₁ := hmono
      _ ≤ B := le_trans (by linarith) (le_max_right _ _)
      _ = B * 1 := (mul_one B).symm
      _ ≤ B * (1 + r) ^ d := mul_le_mul_of_nonneg_left hpow hB.le

/-! ## Section 3: Weighted Spectral Convolutions & Positive Trace Subtraction -/

def weightedTotalConvK (Ω : Set (V d)) (S : Spectrum d)
    (φ : Func d) (h T u : ℝ) : ℝ :=
  ∑' j : ℕ, kT T (u - h * S.μ j) * modalSqWeight Ω S φ j

def weightedTotalConvF (Ω : Set (V d)) (S : Spectrum d)
    (φ : Func d) (h T u : ℝ) : ℝ :=
  ∑' j : ℕ, FT T (u - h * S.μ j) * modalSqWeight Ω S φ j

def weightedPacketConvK (Ω : Set (V d)) (h : ℝ) (φ : Func d) (S : Spectrum d) (T : ℝ)
    (z : State d) (u : ℝ) : ℝ :=
  ∑' j : ℕ, kT T (u - h * S.μ j) * weightedPacketWeight Ω h φ S thetaCut z j

def weightedPacketConvF (Ω : Set (V d)) (h : ℝ) (φ : Func d) (S : Spectrum d) (T : ℝ)
    (z : State d) (u : ℝ) : ℝ :=
  ∑' j : ℕ, FT T (u - h * S.μ j) * weightedPacketWeight Ω h φ S thetaCut z j

def weightedPacketSharp (Ω : Set (V d)) (h : ℝ) (φ : Func d) (S : Spectrum d) (c : Cut)
    (z : State d) : ℝ :=
  ∑' j : ℕ, stepFn c (1 / h - h * S.μ j) * weightedPacketWeight Ω h φ S thetaCut z j

def weightedRestConvK (Ω : Set (V d)) (S : Spectrum d)
    (h : ℝ) (φ : Func d) (T : ℝ) (G : Set (State d)) (u : ℝ) : ℝ :=
  ∑' j : ℕ, kT T (u - h * S.μ j) * weightedRestWeight Ω h φ S thetaCut G j

def weightedRestConvF (Ω : Set (V d)) (S : Spectrum d)
    (h : ℝ) (φ : Func d) (T : ℝ) (G : Set (State d)) (u : ℝ) : ℝ :=
  ∑' j : ℕ, FT T (u - h * S.μ j) * weightedRestWeight Ω h φ S thetaCut G j

def weightedRestSharp (Ω : Set (V d)) (S : Spectrum d)
    (h : ℝ) (φ : Func d) (c : Cut) (G : Set (State d)) : ℝ :=
  ∑' j : ℕ, stepFn c (1 / h - h * S.μ j) * weightedRestWeight Ω h φ S thetaCut G j

theorem contDiff_norm_sq_complex {φ : Func d} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (fun y : V d => ((‖φ y‖ ^ 2 : ℝ) : ℂ)) := by
  have h1 : (fun y : V d => ‖φ y‖ ^ 2) = fun y => (φ y).re ^ 2 + (φ y).im ^ 2 := by
    ext y; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  exact Complex.ofRealCLM.contDiff.comp (h1 ▸
    ((Complex.reCLM.contDiff.comp hφ).pow 2).add ((Complex.imCLM.contDiff.comp hφ).pow 2))

theorem weightedTotalConvK_eq_complex {Ω D : Set (V (n + 1))} (hΩ : Domain Ω)
    {S : Spectrum (n + 1)} (hS : BasisFor Ω D 0 S)
    {φ : Func (n + 1)} (hφ : ContDiff ℝ ∞ φ) (h T u : ℝ) :
    ((weightedTotalConvK Ω S φ h T u : ℝ) : ℂ) =
      weightedConvK hΩ hS (contDiff_norm_sq_complex hφ) h T u := by
  unfold weightedTotalConvK weightedConvK
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun j => ?_
  rw [Complex.ofReal_mul, modalSqWeight_eq_weightedCoeff hΩ hS hφ j]

theorem weightedTotalConvF_eq_complex {Ω D : Set (V (n + 1))} (hΩ : Domain Ω)
    {S : Spectrum (n + 1)} (hS : BasisFor Ω D 0 S)
    {φ : Func (n + 1)} (hφ : ContDiff ℝ ∞ φ) (h T u : ℝ) :
    ((weightedTotalConvF Ω S φ h T u : ℝ) : ℂ) =
      weightedConvF hΩ hS (contDiff_norm_sq_complex hφ) h T u := by
  unfold weightedTotalConvF weightedConvF
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun j => ?_
  rw [Complex.ofReal_mul, modalSqWeight_eq_weightedCoeff hΩ hS hφ j]

theorem weighted_positive_subtraction_general (hΩ : Domain Ω) {σ : V d → ℝ} (hS : BasisFor Ω D σ S)
    {φ : Func d} (hφ : ContDiff ℝ ∞ φ) {h : ℝ} (hh : 0 < h)
    {G : Set (State d)} (hG : MeasurableSet G)
    {f : ℕ → ℝ} (hf0 : ∀ j, 0 ≤ f j) (hf_summ : Summable f) :
    IntegrableOn (fun z => ∑' j, f j * weightedPacketWeight Ω h φ S thetaCut z j) G (liouville Ω) ∧
    (∑' j, f j * modalSqWeight Ω S φ j) =
      (2 * Real.pi * h) ^ (-(d : ℝ)) *
        (∫ z in G, (∑' j, f j * weightedPacketWeight Ω h φ S thetaCut z j) ∂liouville Ω) +
      ∑' j, f j * weightedRestWeight Ω h φ S thetaCut G j := by
  have : IsFiniteMeasure (liouville Ω) := finite_liouville hΩ.2.2.2.1
  obtain ⟨M_φ, hM_φ, _, hmod_le, hmeas_w, hpw_le⟩ := weightedPacketWeight_measurable_and_le hΩ hS hφ hh
  have hrest_bd : ∀ j, 0 ≤ weightedRestWeight Ω h φ S thetaCut G j ∧
      weightedRestWeight Ω h φ S thetaCut G j ≤ modalSqWeight Ω S φ j :=
    fun j => weightedRestWeight_bounds hΩ hS hφ hh hG j
  have hterm_int : ∀ j : ℕ, Integrable (fun z => f j * weightedPacketWeight Ω h φ S thetaCut z j)
      ((liouville Ω).restrict G) := fun j =>
    (integrable_const (f j * (2 ^ (d - 1) * M_φ))).mono'
      (measurable_const.mul (hmeas_w j)).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (mul_nonneg (hf0 j) (hpw_le z j).1)]
        exact mul_le_mul_of_nonneg_left (hpw_le z j).2 (hf0 j))
  have hsumm_int : Summable (fun j => ∫ z in G, ‖f j * weightedPacketWeight Ω h φ S thetaCut z j‖ ∂liouville Ω) := by
    refine (hf_summ.mul_right (2 ^ (d - 1) * M_φ * (liouville Ω).real G)).of_nonneg_of_le
      (fun j => integral_nonneg fun _ => norm_nonneg _) fun j => ?_
    have hle : (∫ z in G, ‖f j * weightedPacketWeight Ω h φ S thetaCut z j‖ ∂liouville Ω) ≤
        ∫ _ in G, (f j * (2 ^ (d - 1) * M_φ)) ∂liouville Ω :=
      integral_mono (hterm_int j).norm (integrable_const _) fun z => by
        rw [Real.norm_of_nonneg (mul_nonneg (hf0 j) (hpw_le z j).1)]
        exact mul_le_mul_of_nonneg_left (hpw_le z j).2 (hf0 j)
    refine hle.trans_eq ?_; rw [setIntegral_const, smul_eq_mul]; ring
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hterm_int hsumm_int
  have hint_sum : IntegrableOn (fun z => ∑' j, f j * weightedPacketWeight Ω h φ S thetaCut z j) G (liouville Ω) := by
    have hsumm_z : ∀ z : State d, Summable (fun j => f j * weightedPacketWeight Ω h φ S thetaCut z j) := fun z =>
      (hf_summ.mul_right (2 ^ (d - 1) * M_φ)).of_nonneg_of_le
        (fun j => mul_nonneg (hf0 j) (hpw_le z j).1)
        (fun j => mul_le_mul_of_nonneg_left (hpw_le z j).2 (hf0 j))
    have haesm : AEStronglyMeasurable (fun z => ∑' j, f j * weightedPacketWeight Ω h φ S thetaCut z j)
        ((liouville Ω).restrict G) :=
      aestronglyMeasurable_of_tendsto_ae atTop
        (f := fun N z => ∑ j ∈ Finset.range N, f j * weightedPacketWeight Ω h φ S thetaCut z j)
        (fun N => (Finset.measurable_sum _ fun j _ => measurable_const.mul (hmeas_w j)).aestronglyMeasurable)
        (Eventually.of_forall fun z => (hsumm_z z).hasSum.tendsto_sum_nat)
    refine (integrable_const ((∑' j, f j) * (2 ^ (d - 1) * M_φ))).mono' haesm (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (tsum_nonneg fun j => mul_nonneg (hf0 j) (hpw_le z j).1), ← tsum_mul_right]
    exact (hsumm_z z).tsum_le_tsum (fun j => mul_le_mul_of_nonneg_left (hpw_le z j).2 (hf0 j))
      (hf_summ.mul_right _)
  refine ⟨hint_sum, ?_⟩
  rw [← hswap, ← tsum_mul_left]
  have hsumm1 : Summable (fun j => (2 * Real.pi * h) ^ (-(d : ℝ)) *
      ∫ z in G, f j * weightedPacketWeight Ω h φ S thetaCut z j ∂liouville Ω) := by
    refine (hf_summ.mul_right M_φ).of_nonneg_of_le (fun j => mul_nonneg (by positivity)
      (setIntegral_nonneg hG fun z _ => mul_nonneg (hf0 j) (hpw_le z j).1)) fun j => ?_
    rw [integral_const_mul]
    have h0 := (hrest_bd j).1; unfold weightedRestWeight at h0
    have hleM : (2 * Real.pi * h) ^ (-(d : ℝ)) *
        ∫ z in G, weightedPacketWeight Ω h φ S thetaCut z j ∂liouville Ω ≤ M_φ :=
      le_trans (by linarith) (hmod_le j)
    calc (2 * Real.pi * h) ^ (-(d : ℝ)) * (f j * ∫ z in G, weightedPacketWeight Ω h φ S thetaCut z j ∂liouville Ω)
        = f j * ((2 * Real.pi * h) ^ (-(d : ℝ)) * ∫ z in G, weightedPacketWeight Ω h φ S thetaCut z j ∂liouville Ω) := by ring
      _ ≤ f j * M_φ := mul_le_mul_of_nonneg_left hleM (hf0 j)
  have hsumm2 : Summable (fun j => f j * weightedRestWeight Ω h φ S thetaCut G j) :=
    (hf_summ.mul_right M_φ).of_nonneg_of_le (fun j => mul_nonneg (hf0 j) (hrest_bd j).1)
      (fun j => mul_le_mul_of_nonneg_left ((hrest_bd j).2.trans (hmod_le j)) (hf0 j))
  rw [← hsumm1.tsum_add hsumm2]
  refine tsum_congr fun j => ?_
  rw [integral_const_mul]; unfold weightedRestWeight; ring

/-! ## Section 4: Weighted Autocorrelation-to-Convolution Comparison -/

private theorem continuous_corr_weightedPacketLp (hΩ : Domain Ω) {σ : V d → ℝ}
    (hS : BasisFor Ω D σ S) {φ : Func d} (hφ : ContDiff ℝ ∞ φ) {h : ℝ} (hh : 0 < h) (z : State d) :
    Continuous (fun q : ℝ × ℝ => corr h hS (weightedPacketLp hΩ h hφ z.1 (q.1 • z.2.val)) q.2) := by
  obtain ⟨M, hM⟩ := hΩ.2.2.2.1.isCompact_closure.exists_bound_of_continuousOn hφ.continuous.continuousOn
  let M₀ : ℝ := max M 0
  have hM₀ : 0 ≤ M₀ := le_max_right M 0
  have hδ : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have hwp_cont : Continuous (fun ρ : ℝ => weightedPacketLp hΩ h hφ z.1 (ρ • z.2.val)) := by
    rw [Metric.continuous_iff]
    intro ρ₀ ε hε
    have hL2_cont : Continuous (fun ρ : ℝ =>
        ∫ y, ‖weightedPacket h φ z.1 (ρ • z.2.val) y - weightedPacket h φ z.1 (ρ₀ • z.2.val) y‖ ^ 2 ∂dx Ω) := by
      have hCg : ∀ y : V d, gauss y ≤ Real.pi ^ (-(d : ℝ) / 4) := fun y => by
        unfold gauss; exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ‖y‖]))
      let B : ℝ := (2 * M₀ * (Real.sqrt h ^ (-(d : ℝ) / 2) * Real.pi ^ (-(d : ℝ) / 4))) ^ 2
      have : IsFiniteMeasure (dx Ω) := finite_dx hΩ.2.2.2.1
      refine continuous_of_dominated (bound := fun _ => B) ?_ ?_ (integrable_const B) ?_
      · intro ρ
        exact (((hφ.continuous.mul (packet_contDiff h z.1 (ρ • z.2.val)).continuous).sub
          (hφ.continuous.mul (packet_contDiff h z.1 (ρ₀ • z.2.val)).continuous)).norm.pow 2).aestronglyMeasurable
      · intro ρ
        filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with y hy
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hbd1 : ∀ r : ℝ, ‖weightedPacket h φ z.1 (r • z.2.val) y‖ ≤
            M₀ * (Real.sqrt h ^ (-(d : ℝ) / 2) * Real.pi ^ (-(d : ℝ) / 4)) := fun r => by
          unfold weightedPacket packet
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hδ.le _),
            show Complex.I * ((inner ℝ (r • z.2.val) (y - z.1) / h : ℝ) : ℂ) =
              ((inner ℝ (r • z.2.val) (y - z.1) / h : ℝ) : ℂ) * Complex.I by ring,
            Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (gauss_pos _).le]
          exact mul_le_mul ((hM y (subset_closure hy)).trans (le_max_left M 0))
            (mul_le_mul_of_nonneg_left (hCg _) (Real.rpow_nonneg hδ.le _))
            (mul_nonneg (Real.rpow_nonneg hδ.le _) (gauss_pos _).le) hM₀
        have hsub : ‖weightedPacket h φ z.1 (ρ • z.2.val) y - weightedPacket h φ z.1 (ρ₀ • z.2.val) y‖ ≤
            2 * M₀ * (Real.sqrt h ^ (-(d : ℝ) / 2) * Real.pi ^ (-(d : ℝ) / 4)) := by
          calc _ ≤ ‖weightedPacket h φ z.1 (ρ • z.2.val) y‖ + ‖weightedPacket h φ z.1 (ρ₀ • z.2.val) y‖ := norm_sub_le _ _
            _ ≤ _ := by linarith [hbd1 ρ, hbd1 ρ₀]
        exact pow_le_pow_left₀ (norm_nonneg _) hsub 2
      · refine Eventually.of_forall fun y => ?_
        unfold weightedPacket packet
        have hin : Continuous (fun ρ : ℝ => inner ℝ (ρ • z.2.val) (y - z.1) / h) :=
          ((continuous_id.smul continuous_const).inner continuous_const).div_const h
        exact (((continuous_const.mul ((continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp hin)))).mul continuous_const)).sub
          continuous_const).norm).pow 2
    obtain ⟨δ', hδ', hball⟩ := Metric.continuousAt_iff.mp hL2_cont.continuousAt (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨δ', hδ', fun ρ hρ => ?_⟩
    have h0 : (∫ y, ‖weightedPacket h φ z.1 (ρ₀ • z.2.val) y - weightedPacket h φ z.1 (ρ₀ • z.2.val) y‖ ^ 2 ∂dx Ω) = 0 := by simp
    have hlt := hball hρ; rw [h0, Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hlt
    have hdist_sq : dist (weightedPacketLp hΩ h hφ z.1 (ρ • z.2.val)) (weightedPacketLp hΩ h hφ z.1 (ρ₀ • z.2.val)) ^ 2 =
        ∫ y, ‖weightedPacket h φ z.1 (ρ • z.2.val) y - weightedPacket h φ z.1 (ρ₀ • z.2.val) y‖ ^ 2 ∂dx Ω := by
      rw [dist_eq_norm, ← L2_sq]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (weightedPacketLp hΩ h hφ z.1 (ρ • z.2.val)) (weightedPacketLp hΩ h hφ z.1 (ρ₀ • z.2.val)),
        weightedPacketLp_ae hΩ h hφ z.1 (ρ • z.2.val), weightedPacketLp_ae hΩ h hφ z.1 (ρ₀ • z.2.val)] with y hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2]
    have hsq_lt : dist (weightedPacketLp hΩ h hφ z.1 (ρ • z.2.val)) (weightedPacketLp hΩ h hφ z.1 (ρ₀ • z.2.val)) ^ 2 < ε ^ 2 := by
      rwa [hdist_sq]
    nlinarith [dist_nonneg (x := weightedPacketLp hΩ h hφ z.1 (ρ • z.2.val)) (y := weightedPacketLp hΩ h hφ z.1 (ρ₀ • z.2.val))]
  -- Continuity of `(u, t) ↦ corr h hS u t` via uniform-in-`t` norm Lipschitz + pointwise continuity in `t`
  rw [Metric.continuous_iff]
  intro ⟨ρ₀, t₀⟩ ε hε
  let u₀ := weightedPacketLp hΩ h hφ z.1 (ρ₀ • z.2.val)
  have hnorm_u : ∀ ρ : ℝ, ‖weightedPacketLp hΩ h hφ z.1 (ρ • z.2.val)‖ ≤ M₀ := fun ρ => by
    have h1 : ‖weightedPacketLp hΩ h hφ z.1 (ρ • z.2.val)‖ ^ 2 ≤ M₀ ^ 2 := by
      have hsq : ‖weightedPacketLp hΩ h hφ z.1 (ρ • z.2.val)‖ ^ 2 =
          ∫ y, ‖weightedPacket h φ z.1 (ρ • z.2.val) y‖ ^ 2 ∂dx Ω := by
        rw [← L2_sq]; exact integral_congr_ae ((weightedPacketLp_ae hΩ h hφ z.1 (ρ • z.2.val)).mono fun y hy => by dsimp only; rw [hy])
      have hp1 : (∫ y, ‖packet h z.1 (ρ • z.2.val) y‖ ^ 2 ∂dx Ω) ≤ 1 := by
        have h' : ‖packetLp hΩ h z.1 (ρ • z.2.val)‖ ^ 2 ≤ 1 := by
          have := packetLp_norm_le_one hΩ hh z.1 (ρ • z.2.val)
          nlinarith [norm_nonneg (packetLp hΩ h z.1 (ρ • z.2.val))]
        have hp_eq : (∫ y, ‖(packetLp hΩ h z.1 (ρ • z.2.val) : Func d) y‖ ^ 2 ∂dx Ω) =
            ∫ y, ‖packet h z.1 (ρ • z.2.val) y‖ ^ 2 ∂dx Ω :=
          integral_congr_ae ((packetLp_ae hΩ h z.1 (ρ • z.2.val)).mono fun y hy => by dsimp only; rw [hy])
        rw [← L2_sq, hp_eq] at h'
        exact h'
      rw [hsq]
      calc _ ≤ ∫ y, M₀ ^ 2 * ‖packet h z.1 (ρ • z.2.val) y‖ ^ 2 ∂dx Ω := by
            refine integral_mono_ae ((weightedPacket_memLp hΩ h hφ z.1 (ρ • z.2.val)).norm.integrable_sq)
              ((packet_memLp hΩ h z.1 (ρ • z.2.val)).norm.integrable_sq.const_mul _) ?_
            filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with y hy
            unfold weightedPacket; rw [norm_mul, mul_pow]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ((hM y (subset_closure hy)).trans (le_max_left M 0)) 2) (sq_nonneg _)
        _ = M₀ ^ 2 * ∫ y, ‖packet h z.1 (ρ • z.2.val) y‖ ^ 2 ∂dx Ω := integral_const_mul _ _
        _ ≤ M₀ ^ 2 * 1 := mul_le_mul_of_nonneg_left hp1 (sq_nonneg _)
        _ = M₀ ^ 2 := mul_one _
    nlinarith [norm_nonneg (weightedPacketLp hΩ h hφ z.1 (ρ • z.2.val))]
  have hcorr_t : Continuous (fun t : ℝ => corr h hS u₀ t) := continuous_corr h hS u₀
  obtain ⟨δ_t, hδt, hbt⟩ := Metric.continuousAt_iff.mp hcorr_t.continuousAt (ε / 2) (by positivity)
  let B_u : ℝ := 2 * M₀ + 1
  obtain ⟨δ_ρ, hδρ, hbρ⟩ := Metric.continuousAt_iff.mp hwp_cont.continuousAt (ε / (2 * B_u)) (by positivity)
  refine ⟨min δ_ρ δ_t, lt_min hδρ hδt, fun ⟨ρ, t⟩ hq => ?_⟩
  have hqρ : dist ρ ρ₀ < δ_ρ := (le_max_left _ _).trans_lt (hq.trans_le (min_le_left _ _))
  have hqt : dist t t₀ < δ_t := (le_max_right _ _).trans_lt (hq.trans_le (min_le_right _ _))
  let u := weightedPacketLp hΩ h hφ z.1 (ρ • z.2.val)
  have hdiff_u : ‖corr h hS u t - corr h hS u₀ t‖ ≤ (‖u‖ + ‖u₀‖) * ‖u - u₀‖ := by
    have hu_sub : Dyn.unitary h hS t (u - u₀) = Dyn.unitary h hS t u - Dyn.unitary h hS t u₀ := by
      apply (hilbertBasis hS).repr.injective
      ext j
      change Dyn.coeff hS (Dyn.unitary h hS t (u - u₀)) j =
        ((hilbertBasis hS).repr (Dyn.unitary h hS t u - Dyn.unitary h hS t u₀)) j
      rw [map_sub, FunLike.coe_sub, Pi.sub_apply]
      change Dyn.coeff hS (Dyn.unitary h hS t (u - u₀)) j =
        Dyn.coeff hS (Dyn.unitary h hS t u) j - Dyn.coeff hS (Dyn.unitary h hS t u₀) j
      rw [coeff_unitary, coeff_unitary, coeff_unitary, ← mul_sub]
      congr 1
      change ((hilbertBasis hS).repr (u - u₀)) j = ((hilbertBasis hS).repr u) j - ((hilbertBasis hS).repr u₀) j
      rw [map_sub, FunLike.coe_sub, Pi.sub_apply]
    unfold corr
    have hsplit : ⟪u, Dyn.unitary h hS t u⟫ - ⟪u₀, Dyn.unitary h hS t u₀⟫ =
        ⟪u - u₀, Dyn.unitary h hS t u⟫ + ⟪u₀, Dyn.unitary h hS t (u - u₀)⟫ := by
      rw [inner_sub_left, hu_sub, inner_sub_right]; ring
    rw [hsplit]
    calc ‖⟪u - u₀, Dyn.unitary h hS t u⟫ + ⟪u₀, Dyn.unitary h hS t (u - u₀)⟫‖
        ≤ ‖⟪u - u₀, Dyn.unitary h hS t u⟫‖ + ‖⟪u₀, Dyn.unitary h hS t (u - u₀)⟫‖ := norm_add_le _ _
      _ ≤ ‖u - u₀‖ * ‖Dyn.unitary h hS t u‖ + ‖u₀‖ * ‖Dyn.unitary h hS t (u - u₀)‖ :=
          add_le_add (norm_inner_le_norm (𝕜 := ℂ) _ _) (norm_inner_le_norm (𝕜 := ℂ) _ _)
      _ = (‖u‖ + ‖u₀‖) * ‖u - u₀‖ := by rw [norm_unitary, norm_unitary]; ring
  have h1 : ‖corr h hS u t - corr h hS u₀ t‖ < ε / 2 := by
    have hdu : ‖u - u₀‖ < ε / (2 * B_u) := by simpa [dist_eq_norm] using hbρ hqρ
    have hsum_le : ‖u‖ + ‖u₀‖ < B_u := by dsimp only [B_u]; linarith [hnorm_u ρ, hnorm_u ρ₀]
    calc ‖corr h hS u t - corr h hS u₀ t‖ ≤ (‖u‖ + ‖u₀‖) * ‖u - u₀‖ := hdiff_u
      _ ≤ B_u * ‖u - u₀‖ := mul_le_mul_of_nonneg_right hsum_le.le (norm_nonneg _)
      _ < B_u * (ε / (2 * B_u)) := mul_lt_mul_of_pos_left hdu (by dsimp only [B_u]; positivity)
      _ = ε / 2 := by field_simp [show B_u ≠ 0 by dsimp only [B_u]; positivity]
  have h2 : ‖corr h hS u₀ t - corr h hS u₀ t₀‖ < ε / 2 := by simpa [dist_eq_norm] using hbt hqt
  change dist (corr h hS u t) (corr h hS u₀ t₀) < ε
  rw [dist_eq_norm, show corr h hS u t - corr h hS u₀ t₀ =
    (corr h hS u t - corr h hS u₀ t) + (corr h hS u₀ t - corr h hS u₀ t₀) by ring]
  exact (norm_add_le _ _).trans_lt (by linarith)

private theorem weightedPacketConv_eq_fourier_general (hΩ : Domain Ω) {σ : V d → ℝ}
    (hS : BasisFor Ω D σ S) {φ : Func d} (hφ : ContDiff ℝ ∞ φ) {h : ℝ} (hh : 0 < h)
    (z : State d) (u : ℝ) {W : ℝ → ℂ} (hW_int : Integrable W volume)
    {Φ : ℝ → ℝ} (hΦ_bdd : ∃ M : ℝ, ∀ w : ℝ, |Φ w| ≤ M)
    (hΦ_eq : ∀ w : ℝ, (Φ w : ℂ) = ((2 * Real.pi)⁻¹ : ℂ) *
      ∫ t : ℝ, W t * Complex.exp (Complex.I * ((t * w : ℝ) : ℂ))) :
    ((∑' j, Φ (u - h * S.μ j) * weightedPacketWeight Ω h φ S thetaCut z j : ℝ) : ℂ) =
      ((2 * Real.pi)⁻¹ : ℂ) * ∫ t : ℝ, W t * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
        ∫ ρ in Ioi (0 : ℝ), ((thetaCut ρ * ρ ^ (d - 1) : ℝ) : ℂ) *
          corr h hS (weightedPacketLp hΩ h hφ z.1 (ρ • z.2.val)) t := by
  obtain ⟨M, hM⟩ := hΦ_bdd
  obtain ⟨M_φ, hM_φ, hbd_φ, hpw_summ, _⟩ := summable_weightedPacketWeight_thetaCut hΩ hS hφ hh z
  obtain ⟨_, _, _, _, _, hpw_le⟩ := weightedPacketWeight_measurable_and_le hΩ hS hφ hh
  rw [Complex.ofReal_tsum]
  have hspec_ρ : ∀ ρ : ℝ,
      (∑' j, (Φ (u - h * S.μ j) : ℂ) *
        ((‖pair Ω (S.φ j).f (weightedPacket h φ z.1 (ρ • z.2.val))‖ ^ 2 : ℝ) : ℂ)) =
      ((2 * Real.pi)⁻¹ : ℂ) * ∫ t : ℝ, W t * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
        corr h hS (weightedPacketLp hΩ h hφ z.1 (ρ • z.2.val)) t := fun ρ => by
    have hinv := spectral_fourier_inversion h hS (weightedPacketLp hΩ h hφ z.1 (ρ • z.2.val)) hW_int (h * u)
    rw [mul_div_cancel_left₀ u hh.ne'] at hinv
    have hcoeff_eq : ∀ j : ℕ, ‖pair Ω (S.φ j).f (weightedPacket h φ z.1 (ρ • z.2.val))‖ ^ 2 =
        ‖Dyn.coeff hS (weightedPacketLp hΩ h hφ z.1 (ρ • z.2.val)) j‖ ^ 2 := fun j => by
      rw [coeff_eq_pair hS _ j]
      have hsymm : ‖pair Ω (S.φ j).f (weightedPacket h φ z.1 (ρ • z.2.val))‖ =
          ‖pair Ω (weightedPacket h φ z.1 (ρ • z.2.val)) (S.φ j).f‖ := norm_pair_symm Ω _ _
      rw [hsymm]
      exact congrArg (fun c => ‖c‖ ^ 2)
        ((pair_congr (weightedPacketLp_ae hΩ h hφ z.1 (ρ • z.2.val)) (EventuallyEq.refl _ _)).symm)
    have hlhs : (fun j => (Φ (u - h * S.μ j) : ℂ) *
          ((‖pair Ω (S.φ j).f (weightedPacket h φ z.1 (ρ • z.2.val))‖ ^ 2 : ℝ) : ℂ)) =
        fun j => ((2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ,
          Complex.exp (Complex.I * ((t * (u - h * S.μ j) : ℝ) : ℂ)) * W t) *
          ((‖Dyn.coeff hS (weightedPacketLp hΩ h hφ z.1 (ρ • z.2.val)) j‖ ^ 2 : ℝ) : ℂ) := by
      ext j; rw [hcoeff_eq j, hΦ_eq]; congr 2
      exact integral_congr_ae (Eventually.of_forall fun t => mul_comm _ _)
    rw [hlhs, hinv]; congr 1
    exact integral_congr_ae (Eventually.of_forall fun t => by ring)
  have hterm_ρ_int : ∀ j : ℕ, Integrable (fun ρ : ℝ =>
      (Φ (u - h * S.μ j) : ℂ) *
        ((thetaCut ρ * ρ ^ (d - 1) * ‖pair Ω (S.φ j).f (weightedPacket h φ z.1 (ρ • z.2.val))‖ ^ 2 : ℝ) : ℂ))
      (volume.restrict (Ioi (0 : ℝ))) := fun j => by
    let v := mulConjLp hΩ hφ (modeVec hS j)
    have hpeq : ∀ ρ : ℝ, pair Ω (S.φ j).f (weightedPacket h φ z.1 (ρ • z.2.val)) = pair Ω v (packet h z.1 (ρ • z.2.val)) := fun ρ => by
      rw [← inner_packetLp hΩ, ← inner_weightedPacketLp_eq_mulConj, inner_weightedPacketLp]
      exact pair_congr (modeVec_ae hS j).symm EventuallyEq.rfl
    have hc_p : Continuous (fun ρ : ℝ => ‖pair Ω (S.φ j).f (weightedPacket h φ z.1 (ρ • z.2.val))‖ ^ 2) := by
      simp_rw [hpeq]
      have hδ : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
      have hCg : ∀ y : V d, gauss y ≤ Real.pi ^ (-(d : ℝ) / 4) := fun y => by
        unfold gauss; exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ‖y‖]))
      refine (continuous_of_dominated
        (bound := fun y => ‖(v : Func d) y‖ * (Real.sqrt h ^ (-(d : ℝ) / 2) * Real.pi ^ (-(d : ℝ) / 4))) ?_ ?_ ?_ ?_).norm.pow 2
      · intro ρ
        exact ((Lp.aestronglyMeasurable v).mul
          (Complex.continuous_conj.comp (packet_contDiff h z.1 (ρ • z.2.val)).continuous).aestronglyMeasurable)
      · intro ρ; refine Eventually.of_forall fun y => ?_
        rw [norm_mul, RCLike.norm_conj]; unfold packet
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hδ.le _),
          show Complex.I * ((inner ℝ (ρ • z.2.val) (y - z.1) / h : ℝ) : ℂ) =
            ((inner ℝ (ρ • z.2.val) (y - z.1) / h : ℝ) : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (gauss_pos _).le]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hCg _) (by positivity)) (norm_nonneg _)
      · have : IsFiniteMeasure (dx Ω) := finite_dx hΩ.2.2.2.1
        exact ((Lp.memLp v).integrable one_le_two).norm.mul_const _
      · refine Eventually.of_forall fun y => ?_
        unfold packet
        have hin : Continuous (fun ρ : ℝ => inner ℝ (ρ • z.2.val) (y - z.1) / h) :=
          ((continuous_id.smul continuous_const).inner continuous_const).div_const h
        exact continuous_const.mul (Complex.continuous_conj.comp
          ((continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hin)))).mul continuous_const))
    exact (Complex.ofRealCLM.integrable_comp (((thetaCut_contDiff.continuous.mul (continuous_id.pow _)).mul hc_p).integrable_of_hasCompactSupport
      ((thetaCut_hasCompactSupport.mul_right).mul_right)).integrableOn).const_mul _
  have hsumm_norm_ρ : Summable (fun j : ℕ => ∫ ρ in Ioi (0 : ℝ),
      ‖(Φ (u - h * S.μ j) : ℂ) *
        ((thetaCut ρ * ρ ^ (d - 1) * ‖pair Ω (S.φ j).f (weightedPacket h φ z.1 (ρ • z.2.val))‖ ^ 2 : ℝ) : ℂ)‖) := by
    refine (hpw_summ.mul_left M).of_nonneg_of_le (fun j => integral_nonneg fun _ => norm_nonneg _) fun j => ?_
    have heq : (∫ ρ in Ioi (0 : ℝ),
        ‖(Φ (u - h * S.μ j) : ℂ) *
          ((thetaCut ρ * ρ ^ (d - 1) * ‖pair Ω (S.φ j).f (weightedPacket h φ z.1 (ρ • z.2.val))‖ ^ 2 : ℝ) : ℂ)‖) =
        |Φ (u - h * S.μ j)| * weightedPacketWeight Ω h φ S thetaCut z j := by
      unfold weightedPacketWeight; rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg (mul_nonneg (mul_nonneg (thetaCut_nonneg ρ) (pow_nonneg hρ.le _)) (sq_nonneg _))]
    rw [heq]; exact mul_le_mul_of_nonneg_right (hM _) (hpw_le z j).1
  have hswap_j := MeasureTheory.integral_tsum_of_summable_integral_norm hterm_ρ_int hsumm_norm_ρ
  have hlhs_eq : (∑' j, ((Φ (u - h * S.μ j) * weightedPacketWeight Ω h φ S thetaCut z j : ℝ) : ℂ)) =
      ∫ ρ in Ioi (0 : ℝ), ((thetaCut ρ * ρ ^ (d - 1) : ℝ) : ℂ) *
        (((2 * Real.pi)⁻¹ : ℂ) * ∫ t : ℝ, W t * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
          corr h hS (weightedPacketLp hΩ h hφ z.1 (ρ • z.2.val)) t) := by
    have h1 : (∑' j, ((Φ (u - h * S.μ j) * weightedPacketWeight Ω h φ S thetaCut z j : ℝ) : ℂ)) =
        ∑' j, ∫ ρ in Ioi (0 : ℝ), (Φ (u - h * S.μ j) : ℂ) *
          ((thetaCut ρ * ρ ^ (d - 1) * ‖pair Ω (S.φ j).f (weightedPacket h φ z.1 (ρ • z.2.val))‖ ^ 2 : ℝ) : ℂ) := by
      refine tsum_congr fun j => ?_
      rw [Complex.ofReal_mul]; unfold weightedPacketWeight
      rw [← integral_complex_ofReal, ← integral_const_mul]
    rw [h1, hswap_j]
    refine setIntegral_congr_fun measurableSet_Ioi fun ρ _ => ?_
    rw [← hspec_ρ ρ, ← tsum_mul_left]
    exact tsum_congr fun j => by push_cast; ring
  rw [hlhs_eq]
  -- Fubini swap between `ρ ∈ Ioi 0` and `t ∈ ℝ`
  have hcorr_cont := continuous_corr_weightedPacketLp hΩ hS hφ hh z
  have hnorm_corr : ∀ ρ t : ℝ, ‖corr h hS (weightedPacketLp hΩ h hφ z.1 (ρ • z.2.val)) t‖ ≤ M_φ := fun ρ t => by
    refine (norm_corr_le h hS _ t).trans ?_
    have hsq : ‖weightedPacketLp hΩ h hφ z.1 (ρ • z.2.val)‖ ^ 2 =
        ∫ y, ‖weightedPacket h φ z.1 (ρ • z.2.val) y‖ ^ 2 ∂dx Ω := by
      rw [← L2_sq]; exact integral_congr_ae ((weightedPacketLp_ae hΩ h hφ z.1 (ρ • z.2.val)).mono fun y hy => by dsimp only; rw [hy])
    have hp1 : (∫ y, ‖packet h z.1 (ρ • z.2.val) y‖ ^ 2 ∂dx Ω) ≤ 1 := by
      have h' : ‖packetLp hΩ h z.1 (ρ • z.2.val)‖ ^ 2 ≤ 1 := by
        have := packetLp_norm_le_one hΩ hh z.1 (ρ • z.2.val)
        nlinarith [norm_nonneg (packetLp hΩ h z.1 (ρ • z.2.val))]
      have hp_eq : (∫ y, ‖(packetLp hΩ h z.1 (ρ • z.2.val) : Func d) y‖ ^ 2 ∂dx Ω) =
          ∫ y, ‖packet h z.1 (ρ • z.2.val) y‖ ^ 2 ∂dx Ω :=
        integral_congr_ae ((packetLp_ae hΩ h z.1 (ρ • z.2.val)).mono fun y hy => by dsimp only; rw [hy])
      rw [← L2_sq, hp_eq] at h'
      exact h'
    rw [hsq]
    calc (∫ y, ‖weightedPacket h φ z.1 (ρ • z.2.val) y‖ ^ 2 ∂dx Ω)
        ≤ ∫ y, M_φ * ‖packet h z.1 (ρ • z.2.val) y‖ ^ 2 ∂dx Ω := by
          refine integral_mono_ae ((weightedPacket_memLp hΩ h hφ z.1 (ρ • z.2.val)).norm.integrable_sq)
            ((packet_memLp hΩ h z.1 (ρ • z.2.val)).norm.integrable_sq.const_mul _) ?_
          filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with y hy
          unfold weightedPacket; rw [norm_mul, mul_pow]
          exact mul_le_mul_of_nonneg_right (hbd_φ y (subset_closure hy)) (sq_nonneg _)
      _ = M_φ * ∫ y, ‖packet h z.1 (ρ • z.2.val) y‖ ^ 2 ∂dx Ω := integral_const_mul _ _
      _ ≤ M_φ * 1 := mul_le_mul_of_nonneg_left hp1 hM_φ
      _ = M_φ := mul_one _
  have hθ_pt : ∀ ρ ∈ Ioi (0 : ℝ), thetaCut ρ * ρ ^ (d - 1) ≤
      (Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => (2 ^ (d - 1) : ℝ)) ρ := fun ρ hρ => by
    by_cases hmem : ρ ∈ Icc (1 / 2 : ℝ) (3 / 2)
    · rw [indicator_of_mem hmem]
      have := mul_le_mul (thetaCut_le_one ρ)
        (pow_le_pow_left₀ (by linarith [hmem.1]) (by linarith [hmem.2] : ρ ≤ 2) (d - 1))
        (pow_nonneg (by linarith [hmem.1]) _) zero_le_one
      linarith
    · rw [indicator_of_notMem hmem, thetaCut_eq_zero_of_notMem_Ioo (fun hm => hmem ⟨hm.1.le, hm.2.le⟩), zero_mul]
  have hdom_ρ : Integrable (fun ρ : ℝ => (Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => (2 ^ (d - 1) : ℝ)) ρ)
      (volume.restrict (Ioi (0 : ℝ))) :=
    ((integrableOn_const (by simp : volume (Icc (1 / 2 : ℝ) (3 / 2)) ≠ ⊤)).integrable_indicator measurableSet_Icc).integrableOn
  have hprod_int : Integrable (Function.uncurry fun ρ t : ℝ =>
      ((thetaCut ρ * ρ ^ (d - 1) : ℝ) : ℂ) *
        (W t * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
          corr h hS (weightedPacketLp hΩ h hφ z.1 (ρ • z.2.val)) t))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have hdom_prod : Integrable (fun q : ℝ × ℝ =>
        ((Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => (2 ^ (d - 1) : ℝ)) q.1) * (M_φ * ‖W q.2‖))
        ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
      hdom_ρ.mul_prod (hW_int.norm.const_mul M_φ)
    have hmeas : AEStronglyMeasurable (fun q : ℝ × ℝ =>
        ((thetaCut q.1 * q.1 ^ (d - 1) : ℝ) : ℂ) *
          (W q.2 * Complex.exp (Complex.I * ((q.2 * u : ℝ) : ℂ)) *
            corr h hS (weightedPacketLp hΩ h hφ z.1 (q.1 • z.2.val)) q.2))
        ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
      have hm1 : AEStronglyMeasurable (fun q : ℝ × ℝ => ((thetaCut q.1 * q.1 ^ (d - 1) : ℝ) : ℂ))
          ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
        (Complex.continuous_ofReal.comp ((thetaCut_contDiff.continuous.comp continuous_fst).mul
          (continuous_fst.pow _))).aestronglyMeasurable
      have hm2 : AEStronglyMeasurable (fun q : ℝ × ℝ => W q.2)
          ((volume.restrict (Ioi (0 : ℝ))).prod volume) := hW_int.aestronglyMeasurable.comp_snd
      have hm3 : AEStronglyMeasurable (fun q : ℝ × ℝ => Complex.exp (Complex.I * ((q.2 * u : ℝ) : ℂ)))
          ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
        (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_snd.mul continuous_const)))).aestronglyMeasurable
      exact hm1.mul ((hm2.mul hm3).mul hcorr_cont.aestronglyMeasurable)
    refine hdom_prod.mono' hmeas ?_
    have hae_prod : ∀ᵐ q : ℝ × ℝ ∂((volume.restrict (Ioi (0 : ℝ))).prod volume), q.1 ∈ Ioi (0 : ℝ) :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_fst)).mpr (by
        have h1 : ∀ᵐ ρ ∂volume.restrict (Ioi (0 : ℝ)), ρ ∈ Ioi (0 : ℝ) := ae_restrict_mem measurableSet_Ioi
        exact h1.mono fun ρ hρ => Eventually.of_forall fun _ => hρ)
    filter_upwards [hae_prod] with q hq
    dsimp only [Function.uncurry]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (thetaCut_nonneg q.1) (pow_nonneg hq.le _)),
      show Complex.I * ((q.2 * u : ℝ) : ℂ) = ((q.2 * u : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, mul_comm M_φ]
    exact mul_le_mul (hθ_pt q.1 hq) (mul_le_mul_of_nonneg_left (hnorm_corr q.1 q.2) (norm_nonneg _))
      (by positivity) (indicator_nonneg (fun _ _ => by positivity) q.1)
  have hpull : (∫ ρ in Ioi (0 : ℝ), ((thetaCut ρ * ρ ^ (d - 1) : ℝ) : ℂ) *
      (((2 * Real.pi)⁻¹ : ℂ) * ∫ t : ℝ, W t * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
        corr h hS (weightedPacketLp hΩ h hφ z.1 (ρ • z.2.val)) t)) =
      ((2 * Real.pi)⁻¹ : ℂ) * ∫ ρ in Ioi (0 : ℝ), ∫ t : ℝ,
        ((thetaCut ρ * ρ ^ (d - 1) : ℝ) : ℂ) *
          (W t * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
            corr h hS (weightedPacketLp hΩ h hφ z.1 (ρ • z.2.val)) t) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun ρ _ => ?_
    rw [← mul_assoc, mul_comm (((thetaCut ρ * ρ ^ (d - 1) : ℝ) : ℂ)), mul_assoc, ← integral_const_mul]
  rw [hpull, MeasureTheory.integral_integral_swap hprod_int]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only; rw [← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun ρ _ => by ring

set_option maxHeartbeats 800000 in
private theorem weightedPacket_free_fourier_diff_le (hΩ : Domain Ω) {σ : V d → ℝ}
    (hS : BasisFor Ω D σ S) {φ : Func d} (hφ : ContDiff ℝ ∞ φ) {h T δ : ℝ}
    (hh : 0 < h) (hδ : 0 ≤ δ) (z : State d) (u : ℝ)
    {w : V d → ℝ} (hw_cont : Continuous w) (hw0 : ∀ ζ, 0 ≤ w ζ) (hwi : Integrable w volume)
    {W : ℝ → ℂ} (hW_int : Integrable W volume) (hW_supp : ∀ t : ℝ, T < |t| → W t = 0)
    {lhs rhs : ℝ}
    (hlhs : (lhs : ℂ) = ((2 * Real.pi)⁻¹ : ℂ) * ∫ t : ℝ, W t * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
      ∫ ρ in Ioi (0 : ℝ), ((thetaCut ρ * ρ ^ (d - 1) : ℝ) : ℂ) *
        corr h hS (weightedPacketLp hΩ h hφ z.1 (ρ • z.2.val)) t)
    (hrhs : (rhs : ℂ) = ((2 * Real.pi)⁻¹ : ℂ) * ∫ t : ℝ, W t * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
      ∫ ρ in Ioi (0 : ℝ), ((thetaCut ρ * ρ ^ (d - 1) : ℝ) : ℂ) * freeDensityCorr w h (ρ • z.2.val) t)
    (hcorr : ∀ ρ ∈ Icc (1 / 2 : ℝ) (3 / 2), ∀ t : ℝ, |t| ≤ T →
      ‖corr h hS (weightedPacketLp hΩ h hφ z.1 (ρ • z.2.val)) t - freeDensityCorr w h (ρ • z.2.val) t‖ ≤ δ) :
    |lhs - rhs| ≤ (2 * Real.pi)⁻¹ * (∫ t : ℝ, ‖W t‖) * 2 ^ (d - 1) * δ := by
  obtain ⟨M_φ, hM_φ, hbd_φ, _, _⟩ := summable_weightedPacketWeight_thetaCut hΩ hS hφ hh z
  have hθ_pt : ∀ ρ ∈ Ioi (0 : ℝ), thetaCut ρ * ρ ^ (d - 1) ≤
      (Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => (2 ^ (d - 1) : ℝ)) ρ := fun ρ hρ => by
    by_cases hmem : ρ ∈ Icc (1 / 2 : ℝ) (3 / 2)
    · rw [indicator_of_mem hmem]
      have := mul_le_mul (thetaCut_le_one ρ)
        (pow_le_pow_left₀ (by linarith [hmem.1]) (by linarith [hmem.2] : ρ ≤ 2) (d - 1))
        (pow_nonneg (by linarith [hmem.1]) _) zero_le_one
      linarith
    · rw [indicator_of_notMem hmem, thetaCut_eq_zero_of_notMem_Ioo (fun hm => hmem ⟨hm.1.le, hm.2.le⟩), zero_mul]
  have hind_int : IntegrableOn ((Icc (1 / 2 : ℝ) (3 / 2)).indicator fun _ => (2 ^ (d - 1) : ℝ)) (Ioi 0) volume :=
    ((integrableOn_const (by simp : volume (Icc (1 / 2 : ℝ) (3 / 2)) ≠ ⊤)).integrable_indicator measurableSet_Icc).integrableOn
  have hind_val : (∫ ρ in Ioi (0 : ℝ), (Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => (2 ^ (d - 1) : ℝ)) ρ) ≤ 2 ^ (d - 1) := by
    calc _ ≤ ∫ ρ : ℝ, (Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => (2 ^ (d - 1) : ℝ)) ρ :=
          setIntegral_le_integral
            ((integrableOn_const (by simp : volume (Icc (1 / 2 : ℝ) (3 / 2)) ≠ ⊤)).integrable_indicator measurableSet_Icc)
            (Eventually.of_forall fun _ => indicator_nonneg (fun _ _ => by positivity) _)
      _ = 2 ^ (d - 1) := by
          rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
            Real.volume_real_Icc_of_le (by norm_num)]; norm_num
  have hnorm_c1 : ∀ ρ t : ℝ, ‖corr h hS (weightedPacketLp hΩ h hφ z.1 (ρ • z.2.val)) t‖ ≤ M_φ := fun ρ t => by
    refine (norm_corr_le h hS _ t).trans ?_
    have hsq : ‖weightedPacketLp hΩ h hφ z.1 (ρ • z.2.val)‖ ^ 2 =
        ∫ y, ‖weightedPacket h φ z.1 (ρ • z.2.val) y‖ ^ 2 ∂dx Ω := by
      rw [← L2_sq]; exact integral_congr_ae ((weightedPacketLp_ae hΩ h hφ z.1 (ρ • z.2.val)).mono fun y hy => by dsimp only; rw [hy])
    have hp1 : (∫ y, ‖packet h z.1 (ρ • z.2.val) y‖ ^ 2 ∂dx Ω) ≤ 1 := by
      have h' : ‖packetLp hΩ h z.1 (ρ • z.2.val)‖ ^ 2 ≤ 1 := by
        have := packetLp_norm_le_one hΩ hh z.1 (ρ • z.2.val)
        nlinarith [norm_nonneg (packetLp hΩ h z.1 (ρ • z.2.val))]
      have hp_eq : (∫ y, ‖(packetLp hΩ h z.1 (ρ • z.2.val) : Func d) y‖ ^ 2 ∂dx Ω) =
          ∫ y, ‖packet h z.1 (ρ • z.2.val) y‖ ^ 2 ∂dx Ω :=
        integral_congr_ae ((packetLp_ae hΩ h z.1 (ρ • z.2.val)).mono fun y hy => by dsimp only; rw [hy])
      rw [← L2_sq, hp_eq] at h'
      exact h'
    rw [hsq]
    calc _ ≤ ∫ y, M_φ * ‖packet h z.1 (ρ • z.2.val) y‖ ^ 2 ∂dx Ω := by
          refine integral_mono_ae ((weightedPacket_memLp hΩ h hφ z.1 (ρ • z.2.val)).norm.integrable_sq)
            ((packet_memLp hΩ h z.1 (ρ • z.2.val)).norm.integrable_sq.const_mul _) ?_
          filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with y hy
          unfold weightedPacket; rw [norm_mul, mul_pow]
          exact mul_le_mul_of_nonneg_right (hbd_φ y (subset_closure hy)) (sq_nonneg _)
      _ = M_φ * ∫ y, ‖packet h z.1 (ρ • z.2.val) y‖ ^ 2 ∂dx Ω := integral_const_mul _ _
      _ ≤ M_φ * 1 := mul_le_mul_of_nonneg_left hp1 hM_φ
      _ = M_φ := mul_one _
  let I_w : ℝ := ∫ ζ : V d, w ζ
  have hIw0 : 0 ≤ I_w := integral_nonneg hw0
  have hnorm_c0 : ∀ ρ t : ℝ, ‖freeDensityCorr w h (ρ • z.2.val) t‖ ≤ I_w :=
    fun ρ t => norm_freeDensityCorr_le hw0 hwi h (ρ • z.2.val) t
  have hc1 := continuous_corr_weightedPacketLp hΩ hS hφ hh z
  have hc0 : Continuous (fun q : ℝ × ℝ => freeDensityCorr w h (q.1 • z.2.val) q.2) := by
    unfold freeDensityCorr
    refine continuous_of_dominated (bound := w) ?_ ?_ hwi ?_
    · intro q
      exact ((Complex.continuous_ofReal.comp hw_cont).mul (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          ((continuous_const.mul ((continuous_const.add (continuous_const_smul (Real.sqrt h))).norm.pow 2)).div_const h))))).aestronglyMeasurable
    · intro q; refine Eventually.of_forall fun ζ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 ζ),
        show -Complex.I * ((q.2 * ‖q.1 • z.2.val + Real.sqrt h • ζ‖ ^ 2 / h : ℝ) : ℂ) =
          ((-(q.2 * ‖q.1 • z.2.val + Real.sqrt h • ζ‖ ^ 2 / h) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    · refine Eventually.of_forall fun ζ => continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          ((continuous_snd.mul (((continuous_fst.smul continuous_const).add continuous_const).norm.pow 2)).div_const h))))
  let I1 : ℝ → ℂ := fun t => ∫ ρ in Ioi (0 : ℝ), ((thetaCut ρ * ρ ^ (d - 1) : ℝ) : ℂ) *
    corr h hS (weightedPacketLp hΩ h hφ z.1 (ρ • z.2.val)) t
  let I0 : ℝ → ℂ := fun t => ∫ ρ in Ioi (0 : ℝ), ((thetaCut ρ * ρ ^ (d - 1) : ℝ) : ℂ) *
    freeDensityCorr w h (ρ • z.2.val) t
  have hI1_cont : Continuous I1 := by
    dsimp only [I1]
    refine continuous_of_dominated (bound := fun ρ => (Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => (2 ^ (d - 1) : ℝ)) ρ * M_φ)
      ?_ ?_ (hind_int.mul_const M_φ) ?_
    · intro t
      have hpair_map : Continuous (fun ρ : ℝ => (ρ, t)) := Continuous.prodMk continuous_id continuous_const
      have hcomp : Continuous (fun ρ : ℝ => corr h hS (weightedPacketLp hΩ h hφ z.1 (ρ • z.2.val)) t) :=
        by simpa only [Function.comp_def] using hc1.comp hpair_map
      exact ((Complex.continuous_ofReal.comp (thetaCut_contDiff.continuous.mul (continuous_id.pow _))).mul hcomp).aestronglyMeasurable
    · intro t; refine (ae_restrict_mem measurableSet_Ioi).mono fun ρ hρ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (thetaCut_nonneg ρ) (pow_nonneg hρ.le _))]
      exact mul_le_mul (hθ_pt ρ hρ) (hnorm_c1 ρ t) (norm_nonneg _) (indicator_nonneg (fun _ _ => by positivity) ρ)
    · refine Eventually.of_forall fun ρ => ?_
      have hpair_map : Continuous (fun t : ℝ => (ρ, t)) := Continuous.prodMk continuous_const continuous_id
      have hcomp : Continuous (fun t : ℝ => corr h hS (weightedPacketLp hΩ h hφ z.1 (ρ • z.2.val)) t) :=
        by simpa only [Function.comp_def] using hc1.comp hpair_map
      exact continuous_const.mul hcomp
  have hI0_cont : Continuous I0 := by
    dsimp only [I0]
    refine continuous_of_dominated (bound := fun ρ => (Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => (2 ^ (d - 1) : ℝ)) ρ * I_w)
      ?_ ?_ (hind_int.mul_const I_w) ?_
    · intro t
      have hpair_map : Continuous (fun ρ : ℝ => (ρ, t)) := Continuous.prodMk continuous_id continuous_const
      have hcomp : Continuous (fun ρ : ℝ => freeDensityCorr w h (ρ • z.2.val) t) :=
        by simpa only [Function.comp_def] using hc0.comp hpair_map
      exact ((Complex.continuous_ofReal.comp (thetaCut_contDiff.continuous.mul (continuous_id.pow _))).mul hcomp).aestronglyMeasurable
    · intro t; refine (ae_restrict_mem measurableSet_Ioi).mono fun ρ hρ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (thetaCut_nonneg ρ) (pow_nonneg hρ.le _))]
      exact mul_le_mul (hθ_pt ρ hρ) (hnorm_c0 ρ t) (norm_nonneg _) (indicator_nonneg (fun _ _ => by positivity) ρ)
    · refine Eventually.of_forall fun ρ => ?_
      have hpair_map : Continuous (fun t : ℝ => (ρ, t)) := Continuous.prodMk continuous_const continuous_id
      have hcomp : Continuous (fun t : ℝ => freeDensityCorr w h (ρ • z.2.val) t) :=
        by simpa only [Function.comp_def] using hc0.comp hpair_map
      exact continuous_const.mul hcomp
  have hI1_bdd : ∀ t : ℝ, ‖I1 t‖ ≤ 2 ^ (d - 1) * M_φ := fun t => by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hi : IntegrableOn (fun ρ => ‖((thetaCut ρ * ρ ^ (d - 1) : ℝ) : ℂ) *
        corr h hS (weightedPacketLp hΩ h hφ z.1 (ρ • z.2.val)) t‖) (Ioi 0) volume :=
      (hind_int.mul_const M_φ).mono' ((Complex.continuous_ofReal.comp (thetaCut_contDiff.continuous.mul (continuous_id.pow _))).mul
        (hc1.comp (continuous_id.prodMk continuous_const))).norm.aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioi).mono fun ρ hρ => by
          rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (mul_nonneg (thetaCut_nonneg ρ) (pow_nonneg hρ.le _))]
          exact mul_le_mul (hθ_pt ρ hρ) (hnorm_c1 ρ t) (norm_nonneg _) (indicator_nonneg (fun _ _ => by positivity) ρ))
    calc _ ≤ ∫ ρ in Ioi (0 : ℝ), (Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => (2 ^ (d - 1) : ℝ)) ρ * M_φ :=
          setIntegral_mono_on hi (hind_int.mul_const M_φ) measurableSet_Ioi fun ρ hρ => by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (thetaCut_nonneg ρ) (pow_nonneg hρ.le _))]
            exact mul_le_mul (hθ_pt ρ hρ) (hnorm_c1 ρ t) (norm_nonneg _) (indicator_nonneg (fun _ _ => by positivity) ρ)
      _ = (∫ ρ in Ioi (0 : ℝ), (Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => (2 ^ (d - 1) : ℝ)) ρ) * M_φ := integral_mul_const _ _
      _ ≤ 2 ^ (d - 1) * M_φ := mul_le_mul_of_nonneg_right hind_val hM_φ
  have hI0_bdd : ∀ t : ℝ, ‖I0 t‖ ≤ 2 ^ (d - 1) * I_w := fun t => by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hi : IntegrableOn (fun ρ => ‖((thetaCut ρ * ρ ^ (d - 1) : ℝ) : ℂ) * freeDensityCorr w h (ρ • z.2.val) t‖) (Ioi 0) volume :=
      (hind_int.mul_const I_w).mono' ((Complex.continuous_ofReal.comp (thetaCut_contDiff.continuous.mul (continuous_id.pow _))).mul
        (hc0.comp (continuous_id.prodMk continuous_const))).norm.aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioi).mono fun ρ hρ => by
          rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (mul_nonneg (thetaCut_nonneg ρ) (pow_nonneg hρ.le _))]
          exact mul_le_mul (hθ_pt ρ hρ) (hnorm_c0 ρ t) (norm_nonneg _) (indicator_nonneg (fun _ _ => by positivity) ρ))
    calc _ ≤ ∫ ρ in Ioi (0 : ℝ), (Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => (2 ^ (d - 1) : ℝ)) ρ * I_w :=
          setIntegral_mono_on hi (hind_int.mul_const I_w) measurableSet_Ioi fun ρ hρ => by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (thetaCut_nonneg ρ) (pow_nonneg hρ.le _))]
            exact mul_le_mul (hθ_pt ρ hρ) (hnorm_c0 ρ t) (norm_nonneg _) (indicator_nonneg (fun _ _ => by positivity) ρ)
      _ = (∫ ρ in Ioi (0 : ℝ), (Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => (2 ^ (d - 1) : ℝ)) ρ) * I_w := integral_mul_const _ _
      _ ≤ 2 ^ (d - 1) * I_w := mul_le_mul_of_nonneg_right hind_val hIw0
  have hint1 : Integrable (fun t : ℝ => W t * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * I1 t) volume :=
    (hW_int.norm.mul_const (2 ^ (d - 1) * M_φ)).mono'
      ((hW_int.aestronglyMeasurable.mul (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))).aestronglyMeasurable).mul hI1_cont.aestronglyMeasurable)
      (Eventually.of_forall fun t => by
        rw [norm_mul, norm_mul, show Complex.I * ((t * u : ℝ) : ℂ) = ((t * u : ℝ) : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact mul_le_mul_of_nonneg_left (hI1_bdd t) (norm_nonneg _))
  have hint0 : Integrable (fun t : ℝ => W t * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * I0 t) volume :=
    (hW_int.norm.mul_const (2 ^ (d - 1) * I_w)).mono'
      ((hW_int.aestronglyMeasurable.mul (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))).aestronglyMeasurable).mul hI0_cont.aestronglyMeasurable)
      (Eventually.of_forall fun t => by
        rw [norm_mul, norm_mul, show Complex.I * ((t * u : ℝ) : ℂ) = ((t * u : ℝ) : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact mul_le_mul_of_nonneg_left (hI0_bdd t) (norm_nonneg _))
  have hdiff_pt : ∀ t : ℝ, ‖W t * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * (I1 t - I0 t)‖ ≤
      ‖W t‖ * (2 ^ (d - 1) * δ) := fun t => by
    by_cases ht : |t| ≤ T
    · rw [norm_mul, norm_mul, show Complex.I * ((t * u : ℝ) : ℂ) = ((t * u : ℝ) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have hi1 : IntegrableOn (fun ρ : ℝ => ((thetaCut ρ * ρ ^ (d - 1) : ℝ) : ℂ) *
          corr h hS (weightedPacketLp hΩ h hφ z.1 (ρ • z.2.val)) t) (Ioi 0) volume :=
        (hind_int.mul_const M_φ).mono' ((Complex.continuous_ofReal.comp (thetaCut_contDiff.continuous.mul (continuous_id.pow _))).mul
          (hc1.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
          ((ae_restrict_mem measurableSet_Ioi).mono fun ρ hρ => by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (thetaCut_nonneg ρ) (pow_nonneg hρ.le _))]
            exact mul_le_mul (hθ_pt ρ hρ) (hnorm_c1 ρ t) (norm_nonneg _) (indicator_nonneg (fun _ _ => by positivity) ρ))
      have hi0 : IntegrableOn (fun ρ : ℝ => ((thetaCut ρ * ρ ^ (d - 1) : ℝ) : ℂ) *
          freeDensityCorr w h (ρ • z.2.val) t) (Ioi 0) volume :=
        (hind_int.mul_const I_w).mono' ((Complex.continuous_ofReal.comp (thetaCut_contDiff.continuous.mul (continuous_id.pow _))).mul
          (hc0.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
          ((ae_restrict_mem measurableSet_Ioi).mono fun ρ hρ => by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (thetaCut_nonneg ρ) (pow_nonneg hρ.le _))]
            exact mul_le_mul (hθ_pt ρ hρ) (hnorm_c0 ρ t) (norm_nonneg _) (indicator_nonneg (fun _ _ => by positivity) ρ))
      have hsub_eq : I1 t - I0 t = ∫ ρ in Ioi (0 : ℝ), ((thetaCut ρ * ρ ^ (d - 1) : ℝ) : ℂ) *
          (corr h hS (weightedPacketLp hΩ h hφ z.1 (ρ • z.2.val)) t - freeDensityCorr w h (ρ • z.2.val) t) := by
        dsimp only [I1, I0]; rw [← integral_sub hi1 hi0]
        exact setIntegral_congr_fun measurableSet_Ioi fun ρ _ => by ring
      rw [hsub_eq]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hle_pt : ∀ ρ ∈ Ioi (0 : ℝ), ‖((thetaCut ρ * ρ ^ (d - 1) : ℝ) : ℂ) *
          (corr h hS (weightedPacketLp hΩ h hφ z.1 (ρ • z.2.val)) t - freeDensityCorr w h (ρ • z.2.val) t)‖ ≤
          (Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => (2 ^ (d - 1) : ℝ)) ρ * δ := fun ρ hρ => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (thetaCut_nonneg ρ) (pow_nonneg hρ.le _))]
        by_cases hmem : ρ ∈ Icc (1 / 2 : ℝ) (3 / 2)
        · exact mul_le_mul (hθ_pt ρ hρ) (hcorr ρ hmem t ht) (norm_nonneg _) (indicator_nonneg (fun _ _ => by positivity) ρ)
        · rw [thetaCut_eq_zero_of_notMem_Ioo (fun hm => hmem ⟨hm.1.le, hm.2.le⟩), zero_mul, zero_mul,
            indicator_of_notMem hmem, zero_mul]
      have hsub_n : IntegrableOn (fun ρ : ℝ => ‖((thetaCut ρ * ρ ^ (d - 1) : ℝ) : ℂ) *
          (corr h hS (weightedPacketLp hΩ h hφ z.1 (ρ • z.2.val)) t - freeDensityCorr w h (ρ • z.2.val) t)‖) (Ioi 0) volume :=
        (hind_int.mul_const δ).mono' ((Complex.continuous_ofReal.comp (thetaCut_contDiff.continuous.mul (continuous_id.pow _))).mul
          ((hc1.comp (continuous_id.prodMk continuous_const)).sub (hc0.comp (continuous_id.prodMk continuous_const)))).norm.aestronglyMeasurable
          ((ae_restrict_mem measurableSet_Ioi).mono fun ρ hρ => by
            rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hle_pt ρ hρ)
      calc _ ≤ ∫ ρ in Ioi (0 : ℝ), (Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => (2 ^ (d - 1) : ℝ)) ρ * δ :=
            setIntegral_mono_on hsub_n (hind_int.mul_const δ) measurableSet_Ioi hle_pt
        _ = (∫ ρ in Ioi (0 : ℝ), (Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => (2 ^ (d - 1) : ℝ)) ρ) * δ := integral_mul_const _ _
        _ ≤ 2 ^ (d - 1) * δ := mul_le_mul_of_nonneg_right hind_val hδ
    · rw [hW_supp t (lt_of_not_ge ht), zero_mul, zero_mul, norm_zero, zero_mul]
  have hsub_c : ((lhs - rhs : ℝ) : ℂ) =
      ((2 * Real.pi)⁻¹ : ℂ) * ∫ t : ℝ, W t * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * (I1 t - I0 t) := by
    rw [Complex.ofReal_sub, hlhs, hrhs, ← mul_sub, ← integral_sub hint1 hint0]
    congr 1; exact integral_congr_ae (Eventually.of_forall fun t => by ring)
  have hnorm_sub : |lhs - rhs| = ‖((lhs - rhs : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_sub, hsub_c, norm_mul, norm_inv, Complex.norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  calc (2 * Real.pi)⁻¹ * ‖∫ t : ℝ, W t * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * (I1 t - I0 t)‖
      ≤ (2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖W t * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * (I1 t - I0 t)‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ ≤ (2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖W t‖ * (2 ^ (d - 1) * δ) := by
        refine mul_le_mul_of_nonneg_left (integral_mono ?_ (hW_int.norm.mul_const _) hdiff_pt) (by positivity)
        exact (hint1.sub hint0).norm.congr (Eventually.of_forall fun t => by dsimp only; rw [Pi.sub_apply, ← mul_sub])
    _ = (2 * Real.pi)⁻¹ * ((∫ t : ℝ, ‖W t‖) * (2 ^ (d - 1) * δ)) := by rw [integral_mul_const]
    _ = (2 * Real.pi)⁻¹ * (∫ t : ℝ, ‖W t‖) * 2 ^ (d - 1) * δ := by ring

theorem weightedPacketConvK_sub_freeDensityConvK_le (hΩ : Domain Ω) {σ : V d → ℝ}
    (hS : BasisFor Ω D σ S) {φ : Func d} (hφ : ContDiff ℝ ∞ φ)
    {h T δ : ℝ} (hh : 0 < h) (hT : 0 < T) (hδ : 0 ≤ δ) (z : State d) (u : ℝ)
    {w : V d → ℝ} (hw_cont : Continuous w) (hw0 : ∀ ζ, 0 ≤ w ζ) (hwi : Integrable w volume)
    (hcorr : ∀ ρ ∈ Icc (1 / 2 : ℝ) (3 / 2), ∀ t : ℝ, |t| ≤ T →
      ‖corr h hS (weightedPacketLp hΩ h hφ z.1 (ρ • z.2.val)) t - freeDensityCorr w h (ρ • z.2.val) t‖ ≤ δ) :
    |weightedPacketConvK Ω h φ S T z u - freeDensityConvK d w h T z.2 u| ≤ 2 ^ d * T * δ := by
  have hW_supp : ∀ t : ℝ, T < |t| → (kHat (t / T) : ℂ) = 0 := fun t ht => by
    have hge : 2 / 3 ≤ |t / T| := by rw [abs_div, abs_of_pos hT, le_div_iff₀ hT]; linarith
    simp [kHat_eq_zero_of_abs_ge hge]
  have hW_int : Integrable (fun t : ℝ => (kHat (t / T) : ℂ)) volume :=
    (Complex.continuous_ofReal.comp (kHat_contDiff.continuous.comp (continuous_id.div_const T))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -T) (b := T)) fun t ht => by
        by_contra hnot
        have habs : T < |t| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hnot
          rcases hnot with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        exact ht (hW_supp t habs))
  have hΦ_bdd : ∃ M : ℝ, ∀ x : ℝ, |kT T x| ≤ M := by
    obtain ⟨C, _, hC⟩ := ker_decay 0
    refine ⟨T * C, fun x => ?_⟩
    rw [abs_of_nonneg (kT_nonneg hT.le x), kT]
    have := hC (T * x); simp only [pow_zero, div_one] at this
    exact mul_le_mul_of_nonneg_left this hT.le
  have hp := weightedPacketConv_eq_fourier_general hΩ hS hφ hh z u hW_int hΦ_bdd (fun x => by
    rw [kT_eq_fourier hT x]; congr 1; exact integral_congr_ae (Eventually.of_forall fun t => mul_comm _ _))
  have hf := freeDensityConvK_eq_fourier hw_cont hw0 hwi (h := h) hT z.2 u
  have hbase := weightedPacket_free_fourier_diff_le hΩ hS hφ hh hδ z u hw_cont hw0 hwi hW_int hW_supp hp hf hcorr
  have hW_L1 : (∫ t : ℝ, ‖(kHat (t / T) : ℂ)‖) ≤ 2 * T := by
    have hdom : Integrable (fun t : ℝ => (Icc (-T) T).indicator (fun _ => (1 : ℝ)) t) volume :=
      (integrableOn_const (C := (1 : ℝ)) (by simp : volume (Icc (-T) T) ≠ ⊤)).integrable_indicator measurableSet_Icc
    calc (∫ t : ℝ, ‖(kHat (t / T) : ℂ)‖)
        ≤ ∫ t : ℝ, (Icc (-T) T).indicator (fun _ => (1 : ℝ)) t := by
          refine integral_mono hW_int.norm hdom fun t => ?_
          by_cases hm : t ∈ Icc (-T) T
          · rw [indicator_of_mem hm, Complex.norm_real, Real.norm_of_nonneg (kHat_nonneg _)]; exact kHat_le_one _
          · rw [indicator_of_notMem hm]
            have habs : T < |t| := by
              rw [mem_Icc, not_and_or, not_le, not_le] at hm
              rcases hm with h1 | h2
              · rw [abs_of_neg (by linarith)]; linarith
              · rw [abs_of_pos (by linarith)]; linarith
            rw [hW_supp t habs, norm_zero]
      _ = 2 * T := by rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc_of_le (by linarith)]; ring
  have h2pi : (2 * Real.pi)⁻¹ * 2 ≤ 1 := by rw [← div_eq_inv_mul, div_le_one (by positivity)]; linarith [Real.pi_gt_three]
  have hpow_le : (2 : ℝ) ^ (d - 1) ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) (Nat.sub_le d 1)
  calc |weightedPacketConvK Ω h φ S T z u - freeDensityConvK d w h T z.2 u|
      ≤ (2 * Real.pi)⁻¹ * (∫ t : ℝ, ‖(kHat (t / T) : ℂ)‖) * 2 ^ (d - 1) * δ := hbase
    _ ≤ (2 * Real.pi)⁻¹ * (2 * T) * 2 ^ (d - 1) * δ := by gcongr
    _ = ((2 * Real.pi)⁻¹ * 2) * 2 ^ (d - 1) * T * δ := by ring
    _ ≤ 1 * 2 ^ d * T * δ := by gcongr
    _ = 2 ^ d * T * δ := by ring

theorem weightedPacketConvF_sub_freeDensityConvDiff_le (hΩ : Domain Ω) {σ : V d → ℝ}
    (hS : BasisFor Ω D σ S) {φ : Func d} (hφ : ContDiff ℝ ∞ φ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {h T s₀ δ : ℝ}, 0 < h → 0 < s₀ → s₀ ≤ T → 0 ≤ δ →
        ∀ (z : State d) (u : ℝ) {w : V d → ℝ}, Continuous w → (∀ ζ, 0 ≤ w ζ) → Integrable w volume →
          (∀ ρ ∈ Icc (1 / 2 : ℝ) (3 / 2), ∀ t : ℝ, |t| ≤ T →
            ‖corr h hS (weightedPacketLp hΩ h hφ z.1 (ρ • z.2.val)) t - freeDensityCorr w h (ρ • z.2.val) t‖ ≤ δ) →
          |(weightedPacketConvF Ω h φ S T z u - weightedPacketConvF Ω h φ S s₀ z u) -
            freeDensityConvDiff d w h T s₀ z.2 u| ≤ C * (1 + Real.log (T / s₀)) * δ := by
  obtain ⟨Cdiff, hCdiff0, hdiff_L1⟩ := diffHat_integrable_and_L1
  refine ⟨(2 * Real.pi)⁻¹ * Cdiff * 2 ^ (d - 1), by positivity, fun {h T s₀ δ} hh hs hle hδ z u {w} hw_cont hw0 hwi hcorr => ?_⟩
  have hT : 0 < T := hs.trans_le hle
  obtain ⟨hW_int, hW_L1⟩ := hdiff_L1 hs hle
  have hW_supp : ∀ t : ℝ, T < |t| → diffHat T s₀ t = 0 := fun t ht => by
    unfold diffHat
    have ht0 : t ≠ 0 := fun h0 => by rw [h0, abs_zero] at ht; linarith
    have h1 : kHat (t / T) = 0 := kHat_eq_zero_of_abs_ge (by rw [abs_div, abs_of_pos hT, le_div_iff₀ hT]; linarith)
    have h2 : kHat (t / s₀) = 0 := kHat_eq_zero_of_abs_ge (by rw [abs_div, abs_of_pos hs, le_div_iff₀ hs]; linarith)
    simp [ht0, h1, h2]
  have hΦ_bdd : ∃ M : ℝ, ∀ x : ℝ, |FT T x - FT s₀ x| ≤ M :=
    ⟨2, fun x => by rw [abs_le]; constructor <;> linarith [FT_nonneg hT.le x, FT_le_one hT x, FT_nonneg hs.le x, FT_le_one hs x]⟩
  obtain ⟨_, _, _, hpw_summ, _⟩ := summable_weightedPacketWeight_thetaCut hΩ hS hφ hh z
  have hFT_summ : ∀ {R : ℝ}, 0 < R → Summable (fun j => FT R (u - h * S.μ j) * weightedPacketWeight Ω h φ S thetaCut z j) := fun {R} hR =>
    hpw_summ.of_nonneg_of_le (fun j => mul_nonneg (FT_nonneg hR.le _) (weightedPacketWeight_nonneg Ω h φ S thetaCut_nonneg z j))
      (fun j => by simpa using mul_le_mul_of_nonneg_right (FT_le_one hR _) (weightedPacketWeight_nonneg Ω h φ S thetaCut_nonneg z j))
  have hsub_tsum : weightedPacketConvF Ω h φ S T z u - weightedPacketConvF Ω h φ S s₀ z u =
      ∑' j, (FT T (u - h * S.μ j) - FT s₀ (u - h * S.μ j)) * weightedPacketWeight Ω h φ S thetaCut z j := by
    unfold weightedPacketConvF; rw [← (hFT_summ hT).tsum_sub (hFT_summ hs)]
    exact tsum_congr fun j => by ring
  have hp := weightedPacketConv_eq_fourier_general hΩ hS hφ hh z u hW_int hΦ_bdd (fun x => by
    show ((FT T x - FT s₀ x : ℝ) : ℂ) = _
    rw [FT_sub_FT_eq_fourier hs hle x]; congr 1; exact integral_congr_ae (Eventually.of_forall fun t => mul_comm _ _))
  rw [← hsub_tsum] at hp
  have hf := freeDensityConvDiff_eq_fourier hw_cont hw0 hwi (h := h) hs hle z.2 u
  have hbase := weightedPacket_free_fourier_diff_le hΩ hS hφ hh hδ z u hw_cont hw0 hwi hW_int hW_supp hp hf hcorr
  calc |(weightedPacketConvF Ω h φ S T z u - weightedPacketConvF Ω h φ S s₀ z u) -
        freeDensityConvDiff d w h T s₀ z.2 u|
      ≤ (2 * Real.pi)⁻¹ * (∫ t : ℝ, ‖diffHat T s₀ t‖) * 2 ^ (d - 1) * δ := hbase
    _ ≤ (2 * Real.pi)⁻¹ * (Cdiff * (1 + Real.log (T / s₀))) * 2 ^ (d - 1) * δ := by gcongr
    _ = (2 * Real.pi)⁻¹ * Cdiff * 2 ^ (d - 1) * (1 + Real.log (T / s₀)) * δ := by ring

/-! ## Section 5: `WeightedPacketComparison` & Unconditional Pure-Wall `φ ≡ 1` Discharge -/

/-- **Local Finite-Time Weighted Packet Propagation (`main.tex §11`, Lemma `thm:packet`, Eq. `eq:corr`)**:
Strictly local finite-time autocorrelation approximation along safe non-returning trajectories
`z ∈ Budget.good` up to `|t| ≤ Budget.duration`. Mentions NO Weyl constants, NO eigenvalue counts,
NO sharp spectral projectors, and NO billiard nonperiodicity (`TheoremA`). -/
def WeightedPacketComparison (hΩ : Domain Ω) {D : Set (V d)} (_hD : Partition Ω D)
    {S : Spectrum d} (hS : BasisFor Ω D 0 S) (φ : Func d) (hφ : ContDiff ℝ ∞ φ) (β : ℝ) : Prop :=
  ∀ u : ℝ, 0 < u →
    ∃ (a C h₁ : ℝ) (m : ℕ), 0 < a ∧ 0 ≤ C ∧ 0 < h₁ ∧
      ∀ h : ℝ, 0 < h → h ≤ h₁ →
        ∀ L : ℕ, m ≤ L → (L : ℝ) ≤ a * Real.log h⁻¹ →
          ∀ z ∈ Budget.good Ω (2 + diam Ω) u L (h ^ β),
            ∀ ρ ∈ Icc (1 / 2 : ℝ) (3 / 2),
              ∀ t : ℝ, |t| ≤ Budget.duration Ω L (h ^ β) z →
                ‖corr h hS (weightedPacketLp hΩ h hφ z.1 (ρ • z.2.val)) t -
                  freeDensityCorr (profileDens hΩ φ h z.1) h (ρ • z.2.val) t‖ ≤ C * h ^ 4

/-- **Unconditional Discharge for Pure Walls & `φ ≡ 1`**:
Proves `WeightedPacketComparison` with ZERO external hypotheses for every smooth domain `Ω`,
pure wall `w ∈ {dirichlet, neumann}`, `φ ≡ 1`, and `0 < β < 1/2`, combining
`R10DynPacket.packetComparison_all` with `WeightedFreeConv.freeDensityCorr_one_sub_corr0`! -/
theorem weightedPacketComparison_of_pure_one (hΩ : Domain Ω) (w : Wall)
    {S : Spectrum d} (hS : BasisFor Ω (w.D Ω) 0 S) {β : ℝ} (hβ : 0 < β) (hβ' : β < 1 / 2) :
    WeightedPacketComparison hΩ (by cases w <;> simp [Wall.D, Partition, isClosed_frontier])
      hS (fun _ => 1) contDiff_const β := by
  have hpc := packetComparison_all hΩ hS hβ hβ'
  obtain ⟨C₁, hC₁0, hcorr_diff⟩ := freeDensityCorr_one_sub_corr0 hΩ
  intro u hu
  obtain ⟨a, C₀, h₁, m, ha, hC₀0, hh₁, hpack⟩ := hpc u hu
  refine ⟨a, C₀ + C₁, min h₁ 1, m, ha, by positivity, lt_min hh₁ zero_lt_one,
    fun h hh hhmin L hmL hL z hz ρ hρ t ht => ?_⟩
  have hh₁' : h ≤ h₁ := hhmin.trans (min_le_left _ _)
  have hh1 : h ≤ 1 := hhmin.trans (min_le_right _ _)
  have hwp_eq : weightedPacketLp hΩ h (φ := fun _ => (1 : ℂ)) contDiff_const z.1 (ρ • z.2.val) =
      packetLp hΩ h z.1 (ρ • z.2.val) := by
    apply Lp.ext
    filter_upwards [weightedPacketLp_ae hΩ h (φ := fun _ => (1 : ℂ)) contDiff_const z.1 (ρ • z.2.val),
      packetLp_ae hΩ h z.1 (ρ • z.2.val)] with y h1 h2
    rw [h1, h2]; unfold weightedPacket; simp
  rw [hwp_eq]
  obtain ⟨_, hreg, _, _, _, _, _, _⟩ := Budget.safe hΩ hu hz
  have hzΩ : z.1 ∈ Ω := hreg.1
  have hA := hpack h hh hh₁' L hmL hL z hz ρ hρ t ht
  have hB := hcorr_diff hh hh1 z.1 hzΩ (ρ • z.2.val) t
  calc ‖corr h hS (packetLp hΩ h z.1 (ρ • z.2.val)) t -
        freeDensityCorr (profileDens hΩ (fun _ => 1) h z.1) h (ρ • z.2.val) t‖
      = ‖(corr h hS (packetLp hΩ h z.1 (ρ • z.2.val)) t - corr0 h (ρ • z.2.val) t) -
          (freeDensityCorr (profileDens hΩ (fun _ => 1) h z.1) h (ρ • z.2.val) t - corr0 h (ρ • z.2.val) t)‖ := by
        congr 1; ring
    _ ≤ ‖corr h hS (packetLp hΩ h z.1 (ρ • z.2.val)) t - corr0 h (ρ • z.2.val) t‖ +
        ‖freeDensityCorr (profileDens hΩ (fun _ => 1) h z.1) h (ρ • z.2.val) t - corr0 h (ρ • z.2.val) t‖ :=
        norm_sub_le _ _
    _ ≤ C₀ * h ^ 4 + C₁ * h ^ 4 := add_le_add hA hB
    _ = (C₀ + C₁) * h ^ 4 := by ring

/-! ## Section 6: Full Weighted `Theorem C` (`main.tex §§13.2–13.3`) -/

set_option maxHeartbeats 800000 in
private theorem weighted_good_pt {Ω D : Set (V (n + 1))} (hΩ : Domain Ω)
    {S : Spectrum (n + 1)} (hS : BasisFor Ω D 0 S) {φ : Func (n + 1)} (hφ : ContDiff ℝ ∞ φ)
    {s₀ h B M_φ M₈ Ctaub Cfk Cfd Cfd_c Cpkt a_p t β : ℝ}
    (hs₀ : 0 < s₀) (hh : 0 < h) (hh32 : h ≤ 1 / 32) (_hh16 : h < 1 / 16) (hh1 : h ≤ 1)
    (hB : 0 < B) (hM_φ : 0 ≤ M_φ) (hM₈ : 0 ≤ M₈) (hCtaub : 0 < Ctaub)
    (hCfk0 : 0 ≤ Cfk) (hCfd0 : 0 ≤ Cfd) (hCfd_c0 : 0 ≤ Cfd_c) (hCpkt0 : 0 ≤ Cpkt)
    (ht_pos : 0 < t) (hh_eq : h = t⁻¹) (ht_log2 : a_p * Real.log t * (t⁻¹) ^ 2 ≤ 1)
    {L : ℕ} (hL_log : (L : ℝ) ≤ a_p * Real.log t) (c : Cut)
    (_hgrowth : ∀ r : ℝ, 0 ≤ r → count S.μ .closed 1 r ≤ B * (1 + r) ^ (n + 1))
    (hwt_le : ∀ z j, 0 ≤ weightedPacketWeight Ω h φ S thetaCut z j ∧
      weightedPacketWeight Ω h φ S thetaCut z j ≤ 2 ^ ((n + 1) - 1) * M_φ)
    (hprof : ∀ x ∈ Ω, Integrable (fun ζ : V (n + 1) => (1 + ‖ζ‖) ^ 8 * profileDens hΩ φ h x ζ) volume ∧
      (∫ ζ : V (n + 1), (1 + ‖ζ‖) ^ 8 * profileDens hΩ φ h x ζ) ≤ M₈)
    (htaub : ∀ {w : ℕ → ℝ} {Wmax T M : ℝ}, 0 ≤ Wmax → 0 < T → 0 ≤ M →
      (∀ j, 0 ≤ w j ∧ w j ≤ Wmax) →
      (∀ u ∈ Icc (7 / (8 * h)) (9 / (8 * h)), (∑' j, kT T (u - h * S.μ j) * w j) ≤ M) →
      Summable (fun j => |stepFn c (1 / h - h * S.μ j) - FT T (1 / h - h * S.μ j)| * w j) ∧
      (∑' j, |stepFn c (1 / h - h * S.μ j) - FT T (1 / h - h * S.μ j)| * w j) ≤
        Ctaub * (M / T + B * Wmax * h ^ 2 / T ^ ((n + 1) + 2)))
    (hfk : ∀ {w : V (n + 1) → ℝ}, Continuous w → (∀ ζ, 0 ≤ w ζ) →
      Integrable (fun ζ : V (n + 1) => (1 + ‖ζ‖) ^ 8 * w ζ) volume →
      (∫ ζ : V (n + 1), (1 + ‖ζ‖) ^ 8 * w ζ) ≤ M₈ →
      ∀ T : ℝ, s₀ ≤ T → ∀ (v : Dir (n + 1)) (E : ℝ), E ∈ Icc (7 / 8 : ℝ) (9 / 8) →
        |freeDensityConvK (n + 1) w h T v (E / h) -
          (h / 2) * (∫ ζ : V (n + 1), w ζ) * E ^ (((n + 1 : ℕ) : ℝ) / 2 - 1)| ≤
          Cfk * M₈ * (h ^ (3 / 2 : ℝ) + h ^ 2 / s₀ + T * h ^ 4))
    (hfd : ∀ {w : V (n + 1) → ℝ}, Continuous w → (∀ ζ, 0 ≤ w ζ) →
      Integrable (fun ζ : V (n + 1) => (1 + ‖ζ‖) ^ 8 * w ζ) volume →
      (∫ ζ : V (n + 1), (1 + ‖ζ‖) ^ 8 * w ζ) ≤ M₈ →
      ∀ T : ℝ, s₀ ≤ T → ∀ v : Dir (n + 1),
        |freeDensityConvDiff (n + 1) w h T s₀ v (1 / h)| ≤ Cfd * M₈ * (h ^ 2 / s₀ ^ 2 + h ^ 4))
    (hfd_c : ∀ {T δ : ℝ}, s₀ ≤ T → 0 ≤ δ → ∀ (z : State (n + 1)) (u : ℝ) {w : V (n + 1) → ℝ},
      Continuous w → (∀ ζ, 0 ≤ w ζ) → Integrable w volume →
      (∀ ρ ∈ Icc (1 / 2 : ℝ) (3 / 2), ∀ s : ℝ, |s| ≤ T →
        ‖corr h hS (weightedPacketLp hΩ h hφ z.1 (ρ • z.2.val)) s - freeDensityCorr w h (ρ • z.2.val) s‖ ≤ δ) →
      |(weightedPacketConvF Ω h φ S T z u - weightedPacketConvF Ω h φ S s₀ z u) -
        freeDensityConvDiff (n + 1) w h T s₀ z.2 u| ≤ Cfd_c * (1 + Real.log (T / s₀)) * δ)
    {z : State (n + 1)} (hz : z ∈ Budget.good Ω (2 + diam Ω) s₀ L (t ^ (-β)))
    (hpack_z : ∀ ρ ∈ Icc (1 / 2 : ℝ) (3 / 2), ∀ s : ℝ, |s| ≤ Budget.duration Ω L (t ^ (-β)) z →
      ‖corr h hS (weightedPacketLp hΩ h hφ z.1 (ρ • z.2.val)) s -
        freeDensityCorr (profileDens hΩ φ h z.1) h (ρ • z.2.val) s‖ ≤ Cpkt * h ^ 4) :
    |weightedPacketSharp Ω h φ S c z - weightedPacketConvF Ω h φ S s₀ z (1 / h)| ≤
      (Ctaub * ((1 / 2) * M₈ * (9 / 8 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) +
        Cfk * M₈ * (1 + 1 / s₀ + 1) + 2 ^ (n + 1) * Cpkt + 1)) *
        (h / Budget.duration Ω L (t ^ (-β)) z) +
      (Ctaub * B * (2 ^ ((n + 1) - 1) * M_φ) / s₀ ^ ((n + 1) + 2) +
        Cfd * M₈ * (1 / s₀ ^ 2 + 1) + Cfd_c * (1 + 1 / s₀) * Cpkt + 1) * h ^ 2 := by
  let T : ℝ := Budget.duration Ω L (t ^ (-β)) z
  obtain ⟨_, hreg, hT_ge, h8T_lt_L, _, _, _, _⟩ := Budget.safe hΩ hs₀ hz
  have hT_pos : 0 < T := hs₀.trans_le hT_ge
  have hT_le_L : T ≤ (L : ℝ) := by linarith [hT_pos]
  have hT_le_log : T ≤ a_p * Real.log t := hT_le_L.trans hL_log
  have hTh2 : T * h ^ 2 ≤ 1 := by
    calc T * h ^ 2 ≤ (a_p * Real.log t) * (t⁻¹) ^ 2 := by
          rw [hh_eq]; exact mul_le_mul_of_nonneg_right hT_le_log (by positivity)
      _ ≤ 1 := ht_log2
  have hTh3 : T * h ^ 3 ≤ h := by
    calc T * h ^ 3 = (T * h ^ 2) * h := by ring
      _ ≤ 1 * h := mul_le_mul_of_nonneg_right hTh2 hh.le
      _ = h := one_mul h
  have hTh4_le_h2 : T * h ^ 4 ≤ h ^ 2 := by
    calc T * h ^ 4 = (T * h ^ 2) * h ^ 2 := by ring
      _ ≤ 1 * h ^ 2 := mul_le_mul_of_nonneg_right hTh2 (sq_nonneg h)
      _ = h ^ 2 := one_mul _
  let w : V (n + 1) → ℝ := profileDens hΩ φ h z.1
  have hw_cont : Continuous w := profileDens_continuous hΩ φ h z.1
  have hw0 : ∀ ζ, 0 ≤ w ζ := profileDens_nonneg hΩ φ h z.1
  obtain ⟨hmom8, hM₈_le⟩ := hprof z.1 hreg.1
  have hwi : Integrable w volume := hmom8.mono' hw_cont.aestronglyMeasurable (Eventually.of_forall fun ζ => by
    rw [Real.norm_of_nonneg (hw0 ζ)]
    exact le_mul_of_one_le_left (hw0 ζ) (one_le_pow₀ (by linarith [norm_nonneg ζ])))
  have hIw_le : (∫ ζ : V (n + 1), w ζ) ≤ M₈ :=
    (integral_mono hwi hmom8 fun ζ => le_mul_of_one_le_left (hw0 ζ) (one_le_pow₀ (by linarith [norm_nonneg ζ]))).trans hM₈_le
  let Mpkt : ℝ := (1 / 2) * M₈ * (9 / 8 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) +
    Cfk * M₈ * (1 + 1 / s₀ + 1) + 2 ^ (n + 1) * Cpkt + 1
  have hMpkt0 : 0 ≤ Mpkt := by positivity
  have hdens : ∀ u ∈ Icc (7 / (8 * h)) (9 / (8 * h)),
      (∑' j, kT T (u - h * S.μ j) * weightedPacketWeight Ω h φ S thetaCut z j) ≤ h * Mpkt := fun u hu => by
    let E : ℝ := h * u
    have hE_mem : E ∈ Icc (7 / 8 : ℝ) (9 / 8) := by
      have h1 := hu.1; have h2 := hu.2
      rw [div_le_iff₀ (by positivity)] at h1; rw [le_div_iff₀ (by positivity)] at h2
      exact ⟨by dsimp only [E]; linarith, by dsimp only [E]; linarith⟩
    have hu_eq : u = E / h := by dsimp only [E]; field_simp [hh.ne']
    rw [hu_eq]
    have hfc := weightedPacketConvK_sub_freeDensityConvK_le hΩ hS hφ hh hT_pos (by positivity) z (E / h)
      hw_cont hw0 hwi hpack_z
    have hfk_z := hfk hw_cont hw0 hmom8 hM₈_le T hT_ge z.2 E hE_mem
    have hE_pow : E ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) ≤ (9 / 8 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) := by
      have hexp : 0 ≤ ((n + 1 : ℕ) : ℝ) / 2 - 1 := by
        have hd2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hΩ.1
        linarith
      exact Real.rpow_le_rpow (by linarith [hE_mem.1]) hE_mem.2 hexp
    have hsqrt_le : h ^ (3 / 2 : ℝ) ≤ h := by
      have h1 : h ^ (3 / 2 : ℝ) ≤ h ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hh hh1 (by norm_num)
      rwa [Real.rpow_one] at h1
    have hsq_le : h ^ 2 / s₀ ≤ h * (1 / s₀) := by
      have : h ^ 2 ≤ h := by nlinarith
      rw [div_eq_mul_inv, one_div]; exact mul_le_mul_of_nonneg_right this (inv_nonneg.mpr hs₀.le)
    have hTh4 : T * h ^ 4 ≤ h := hTh4_le_h2.trans (by nlinarith)
    have hfk_bd : freeDensityConvK (n + 1) w h T z.2 (E / h) ≤
        h * ((1 / 2) * M₈ * (9 / 8 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) + Cfk * M₈ * (1 + 1 / s₀ + 1)) := by
      have h1 := (abs_le.mp hfk_z).2
      have hlead : (h / 2) * (∫ ζ : V (n + 1), w ζ) * E ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) ≤
          h * ((1 / 2) * M₈ * (9 / 8 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2 - 1)) := by
        have := mul_le_mul hIw_le hE_pow (Real.rpow_nonneg (by linarith [hE_mem.1]) _) hM₈
        nlinarith [hh]
      have herr : Cfk * M₈ * (h ^ (3 / 2 : ℝ) + h ^ 2 / s₀ + T * h ^ 4) ≤
          h * (Cfk * M₈ * (1 + 1 / s₀ + 1)) := by
        have : h ^ (3 / 2 : ℝ) + h ^ 2 / s₀ + T * h ^ 4 ≤ h * (1 + 1 / s₀ + 1) := by nlinarith
        have hcm := mul_le_mul_of_nonneg_left this (mul_nonneg hCfk0 hM₈)
        linarith
      linarith
    have hpk_bd : 2 ^ (n + 1) * T * (Cpkt * h ^ 4) ≤ h * (2 ^ (n + 1) * Cpkt) := by
      calc 2 ^ (n + 1) * T * (Cpkt * h ^ 4) = (T * h ^ 3) * (2 ^ (n + 1) * Cpkt) * h := by ring
        _ ≤ h * (2 ^ (n + 1) * Cpkt) * 1 := mul_le_mul (mul_le_mul_of_nonneg_right hTh3 (by positivity)) hh1 hh.le (by positivity)
        _ = h * (2 ^ (n + 1) * Cpkt) := mul_one _
    have htri := (abs_le.mp hfc).2
    unfold weightedPacketConvK at htri
    dsimp only [Mpkt]; linarith
  obtain ⟨hsumm_step, htaub_z⟩ := htaub (by positivity) hT_pos (by positivity) (hwt_le z) hdens
  obtain ⟨_, _, _, hpw_summ, _⟩ := summable_weightedPacketWeight_thetaCut hΩ hS hφ hh z
  have hstep_summ : Summable (fun j => stepFn c (1 / h - h * S.μ j) * weightedPacketWeight Ω h φ S thetaCut z j) :=
    hpw_summ.of_nonneg_of_le (fun j => mul_nonneg (by unfold stepFn; cases c <;> split_ifs <;> norm_num) (hwt_le z j).1)
      (fun j => by
        have hle1 : stepFn c (1 / h - h * S.μ j) ≤ 1 := by unfold stepFn; cases c <;> split_ifs <;> norm_num
        simpa using mul_le_mul_of_nonneg_right hle1 (hwt_le z j).1)
  have hFT_summ : Summable (fun j => FT T (1 / h - h * S.μ j) * weightedPacketWeight Ω h φ S thetaCut z j) :=
    hpw_summ.of_nonneg_of_le (fun j => mul_nonneg (FT_nonneg hT_pos.le _) (hwt_le z j).1)
      (fun j => by simpa using mul_le_mul_of_nonneg_right (FT_le_one hT_pos _) (hwt_le z j).1)
  have hstep_T : |weightedPacketSharp Ω h φ S c z - weightedPacketConvF Ω h φ S T z (1 / h)| ≤
      Ctaub * (h * Mpkt / T + B * (2 ^ ((n + 1) - 1) * M_φ) * h ^ 2 / T ^ ((n + 1) + 2)) := by
    unfold weightedPacketSharp weightedPacketConvF
    rw [← hstep_summ.tsum_sub hFT_summ]
    have hnorm := norm_tsum_le_tsum_norm (hstep_summ.sub hFT_summ).norm
    simp only [Real.norm_eq_abs] at hnorm
    refine hnorm.trans ?_
    have heq : (fun j => |stepFn c (1 / h - h * S.μ j) * weightedPacketWeight Ω h φ S thetaCut z j -
          FT T (1 / h - h * S.μ j) * weightedPacketWeight Ω h φ S thetaCut z j|) =
        fun j => |stepFn c (1 / h - h * S.μ j) - FT T (1 / h - h * S.μ j)| * weightedPacketWeight Ω h φ S thetaCut z j := by
      ext j; rw [← sub_mul, abs_mul, abs_of_nonneg (hwt_le z j).1]
    rw [heq]; exact htaub_z
  have hdiff_F : |weightedPacketConvF Ω h φ S T z (1 / h) - weightedPacketConvF Ω h φ S s₀ z (1 / h)| ≤
      (Cfd * M₈ * (1 / s₀ ^ 2 + 1) + Cfd_c * (1 + 1 / s₀) * Cpkt) * h ^ 2 := by
    have h1 := hfd_c hT_ge (by positivity) z (1 / h) hw_cont hw0 hwi hpack_z
    have h2 := hfd hw_cont hw0 hmom8 hM₈_le T hT_ge z.2
    have htri : |weightedPacketConvF Ω h φ S T z (1 / h) - weightedPacketConvF Ω h φ S s₀ z (1 / h)| ≤
        Cfd * M₈ * (h ^ 2 / s₀ ^ 2 + h ^ 4) + Cfd_c * (1 + Real.log (T / s₀)) * (Cpkt * h ^ 4) := by
      have ha := (abs_sub_le (weightedPacketConvF Ω h φ S T z (1 / h) - weightedPacketConvF Ω h φ S s₀ z (1 / h))
        (freeDensityConvDiff (n + 1) w h T s₀ z.2 (1 / h)) 0)
      rw [sub_zero, sub_zero] at ha; linarith
    have hlog_le : Real.log (T / s₀) ≤ T / s₀ := by
      have := Real.log_le_sub_one_of_pos (div_pos hT_pos hs₀); linarith
    have h1log : (1 + Real.log (T / s₀)) * h ^ 4 ≤ (1 + 1 / s₀) * h ^ 2 := by
      have h42 : h ^ 4 ≤ h ^ 2 := pow_le_pow_of_le_one hh.le hh1 (by decide)
      have hTdiv : (T / s₀) * h ^ 4 ≤ (1 / s₀) * h ^ 2 := by
        rw [div_mul_eq_mul_div, one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hTh4_le_h2 hs₀.le
      nlinarith [mul_le_mul_of_nonneg_right hlog_le (pow_nonneg hh.le 4)]
    have hfd_le : h ^ 2 / s₀ ^ 2 + h ^ 4 ≤ (1 / s₀ ^ 2 + 1) * h ^ 2 := by
      have h42 : h ^ 4 ≤ h ^ 2 := pow_le_pow_of_le_one hh.le hh1 (by decide)
      have : h ^ 2 / s₀ ^ 2 = (1 / s₀ ^ 2) * h ^ 2 := by ring
      linarith
    have hA := mul_le_mul_of_nonneg_left hfd_le (mul_nonneg hCfd0 hM₈)
    have hB' : Cfd_c * (1 + Real.log (T / s₀)) * (Cpkt * h ^ 4) ≤ Cfd_c * (1 + 1 / s₀) * Cpkt * h ^ 2 := by
      calc _ = (Cfd_c * Cpkt) * ((1 + Real.log (T / s₀)) * h ^ 4) := by ring
        _ ≤ (Cfd_c * Cpkt) * ((1 + 1 / s₀) * h ^ 2) := mul_le_mul_of_nonneg_left h1log (by positivity)
        _ = _ := by ring
    linarith
  have hT_pow : T ^ ((n + 1) + 2) ≥ s₀ ^ ((n + 1) + 2) := pow_le_pow_left₀ hs₀.le hT_ge _
  have htail_le : Ctaub * (B * (2 ^ ((n + 1) - 1) * M_φ) * h ^ 2 / T ^ ((n + 1) + 2)) ≤
      (Ctaub * B * (2 ^ ((n + 1) - 1) * M_φ) / s₀ ^ ((n + 1) + 2)) * h ^ 2 := by
    have hdiv := div_le_div_of_nonneg_left (show 0 ≤ B * (2 ^ ((n + 1) - 1) * M_φ) * h ^ 2 by positivity)
      (pow_pos hs₀ _) hT_pow
    have hmul := mul_le_mul_of_nonneg_left hdiv hCtaub.le
    linarith [show Ctaub * (B * (2 ^ ((n + 1) - 1) * M_φ) * h ^ 2 / s₀ ^ ((n + 1) + 2)) =
      (Ctaub * B * (2 ^ ((n + 1) - 1) * M_φ) / s₀ ^ ((n + 1) + 2)) * h ^ 2 by ring]
  have htri_all := abs_sub_le (weightedPacketSharp Ω h φ S c z)
    (weightedPacketConvF Ω h φ S T z (1 / h)) (weightedPacketConvF Ω h φ S s₀ z (1 / h))
  have h1 : Ctaub * (h * Mpkt / T) = Ctaub * Mpkt * (h / T) := by ring
  have hstep_split : Ctaub * (h * Mpkt / T + B * (2 ^ ((n + 1) - 1) * M_φ) * h ^ 2 / T ^ ((n + 1) + 2)) =
      Ctaub * Mpkt * (h / T) + Ctaub * (B * (2 ^ ((n + 1) - 1) * M_φ) * h ^ 2 / T ^ ((n + 1) + 2)) := by
    rw [mul_add, h1]
  rw [hstep_split] at hstep_T
  dsimp only [Mpkt] at hstep_T
  linarith [htri_all, hstep_T, hdiff_F, htail_le, show 0 ≤ h ^ 2 by positivity]

set_option maxHeartbeats 800000 in
private theorem weighted_rest_dens {Ω D : Set (V (n + 1))} (hΩ : Domain Ω)
    {S : Spectrum (n + 1)} (hS : BasisFor Ω D 0 S) {φ : Func (n + 1)} (hφ : ContDiff ℝ ∞ φ)
    {s₀ h M_φ M₈ C_diff Cshort Cfk Cpkt t β : ℝ} {L : ℕ}
    (hs₀ : 0 < s₀) (hh : 0 < h) (_hh16 : h < 1 / 16) (hh1 : h ≤ 1)
    (_hM_φ : 0 ≤ M_φ) (hM₈ : 0 ≤ M₈) (_hC_diff : 0 ≤ C_diff)
    (hCfk0 : 0 ≤ Cfk) (_hCpkt0 : 0 ≤ Cpkt) (_ht_pos : 0 < t)
    (_hh_eq : h = t⁻¹)
    {G : Set (State (n + 1))} (hG : MeasurableSet G)
    (hG_eq : G = Budget.good Ω (2 + diam Ω) s₀ L (t ^ (-β)))
    (hbd_φ : ∀ y ∈ closure Ω, ‖φ y‖ ^ 2 ≤ M_φ)
    (hprof : ∀ x ∈ Ω, Integrable (fun ζ : V (n + 1) => (1 + ‖ζ‖) ^ 8 * profileDens hΩ φ h x ζ) volume ∧
      (∫ ζ : V (n + 1), (1 + ‖ζ‖) ^ 8 * profileDens hΩ φ h x ζ) ≤ M₈ ∧
      |(∫ ζ : V (n + 1), profileDens hΩ φ h x ζ) - ‖φ x‖ ^ 2| ≤ C_diff * Real.sqrt h)
    (hshort_k : ∀ E ∈ Icc (7 / 8 : ℝ) (9 / 8),
      ‖weightedConvK hΩ hS (contDiff_norm_sq_complex hφ) h s₀ (E / h) -
        (((((n + 1 : ℕ) : ℝ) / 2) * a (n + 1) * E ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) *
          h ^ (1 - ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * weightedVol Ω (fun y => ((‖φ y‖ ^ 2 : ℝ) : ℂ))‖ ≤
        Cshort * h ^ (1 - ((n + 1 : ℕ) : ℝ)) * Real.sqrt h)
    (hfk : ∀ {w : V (n + 1) → ℝ}, Continuous w → (∀ ζ, 0 ≤ w ζ) →
      Integrable (fun ζ : V (n + 1) => (1 + ‖ζ‖) ^ 8 * w ζ) volume →
      (∫ ζ : V (n + 1), (1 + ‖ζ‖) ^ 8 * w ζ) ≤ M₈ →
      ∀ (v : Dir (n + 1)) (E : ℝ), E ∈ Icc (7 / 8 : ℝ) (9 / 8) →
        |freeDensityConvK (n + 1) w h s₀ v (E / h) -
          (h / 2) * (∫ ζ : V (n + 1), w ζ) * E ^ (((n + 1 : ℕ) : ℝ) / 2 - 1)| ≤
          Cfk * M₈ * (h ^ (3 / 2 : ℝ) + h ^ 2 / s₀ + s₀ * h ^ 4))
    (hpack_all : ∀ z ∈ Budget.good Ω (2 + diam Ω) s₀ L (t ^ (-β)),
      ∀ ρ ∈ Icc (1 / 2 : ℝ) (3 / 2), ∀ s : ℝ, |s| ≤ Budget.duration Ω L (t ^ (-β)) z →
        ‖corr h hS (weightedPacketLp hΩ h hφ z.1 (ρ • z.2.val)) s -
          freeDensityCorr (profileDens hΩ φ h z.1) h (ρ • z.2.val) s‖ ≤ Cpkt * h ^ 4)
    (hB : ∃ B : ℝ, 0 < B ∧ ∀ r : ℝ, 0 ≤ r → count S.μ .closed 1 r ≤ B * (1 + r) ^ (n + 1))
    {u : ℝ} (hu : u ∈ Icc (7 / (8 * h)) (9 / (8 * h))) :
    weightedRestConvK Ω S h φ s₀ G u ≤
      h ^ (1 - ((n + 1 : ℕ) : ℝ)) *
        (((2 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) * (1 / 2) * M_φ *
            (9 / 8 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) + 1) * (liouville Ω).real Gᶜ +
         (Cshort + (2 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) * (liouville Ω).real (univ : Set (State (n + 1))) *
            ((1 / 2) * C_diff * (9 / 8 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) +
             Cfk * M₈ * (1 + 1 / s₀ + s₀) + 2 ^ (n + 1) * s₀ * Cpkt) + 1) * Real.sqrt h) := by
  have : IsFiniteMeasure (dx Ω) := finite_dx hΩ.2.2.2.1
  have : IsFiniteMeasure (liouville Ω) := finite_liouville hΩ.2.2.2.1
  have : IsFiniteMeasure (directions (n + 1)) := by unfold directions; infer_instance
  let E : ℝ := h * u
  have hE_mem : E ∈ Icc (7 / 8 : ℝ) (9 / 8) := by
    have h1 := hu.1; have h2 := hu.2
    rw [div_le_iff₀ (by positivity)] at h1; rw [le_div_iff₀ (by positivity)] at h2
    exact ⟨by dsimp only [E]; linarith, by dsimp only [E]; linarith⟩
  have hu_eq : u = E / h := by dsimp only [E]; field_simp [hh.ne']
  have hu_nn : 0 ≤ u := le_trans (by positivity) hu.1
  obtain ⟨B, hB_pos, hgrowth⟩ := hB
  obtain ⟨_, _, hstail⟩ := summable_and_tail_of_growth (n + 1) hΩ.1
  have hinv : Summable (fun j => (1 : ℝ) / (1 + s₀ * |u - h * S.μ j|) ^ ((n + 1) + 2)) :=
    (hstail hB_pos zero_le_one hs₀ hh hh1 hS.2.2.2 hgrowth (fun _ => ⟨zero_le_one, le_rfl⟩)).1 u hu_nn
  obtain ⟨Kker, hKker, hker_dec⟩ := ker_decay ((n + 1) + 2)
  have hk_summ : Summable (fun j => kT s₀ (u - h * S.μ j)) := by
    refine (hinv.mul_left (s₀ * Kker)).of_nonneg_of_le (fun _ => kT_nonneg hs₀.le _) fun j => ?_
    unfold kT; have hk := hker_dec (s₀ * (u - h * S.μ j)); rw [abs_mul, abs_of_pos hs₀] at hk
    calc s₀ * ker (s₀ * (u - h * S.μ j))
        ≤ s₀ * (Kker / (1 + s₀ * |u - h * S.μ j|) ^ ((n + 1) + 2)) := mul_le_mul_of_nonneg_left hk hs₀.le
      _ = s₀ * Kker * (1 / (1 + s₀ * |u - h * S.μ j|) ^ ((n + 1) + 2)) := by ring
  obtain ⟨hint_pk, hsub_eq⟩ := weighted_positive_subtraction_general hΩ hS hφ hh hG
    (fun j => kT_nonneg hs₀.le (u - h * S.μ j)) hk_summ
  have hrest_eq : weightedRestConvK Ω S h φ s₀ G u =
      weightedTotalConvK Ω S φ h s₀ u -
      (2 * Real.pi * h) ^ (-((n + 1 : ℕ) : ℝ)) * ∫ z in G, weightedPacketConvK Ω h φ S s₀ z u ∂liouville Ω := by
    unfold weightedRestConvK weightedTotalConvK weightedPacketConvK; linarith
  -- Upper bound on `weightedTotalConvK`:
  have htot_ub : weightedTotalConvK Ω S φ h s₀ u ≤
      (((n + 1 : ℕ) : ℝ) / 2) * a (n + 1) * E ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) *
        h ^ (1 - ((n + 1 : ℕ) : ℝ)) * (∫ x, ‖φ x‖ ^ 2 ∂dx Ω) +
      Cshort * h ^ (1 - ((n + 1 : ℕ) : ℝ)) * Real.sqrt h := by
    have hs1 := hshort_k E hE_mem
    rw [← hu_eq, ← weightedTotalConvK_eq_complex hΩ hS hφ] at hs1
    have hvol_eq : weightedVol Ω (fun y => ((‖φ y‖ ^ 2 : ℝ) : ℂ)) = ((∫ x, ‖φ x‖ ^ 2 ∂dx Ω : ℝ) : ℂ) := by
      unfold weightedVol; exact integral_complex_ofReal
    rw [hvol_eq, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hs1
    exact (abs_le.mp hs1).2 |> fun h1 => by linarith
  -- Pointwise lower bound on `weightedPacketConvK z u` for `z ∈ G`:
  have hE_pow_le : E ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) ≤ (9 / 8 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) := by
    have hexp : 0 ≤ ((n + 1 : ℕ) : ℝ) / 2 - 1 := by
      have hd2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hΩ.1
      linarith
    exact Real.rpow_le_rpow (by linarith [hE_mem.1]) hE_mem.2 hexp
  have hsqrt_le1 : h ^ (3 / 2 : ℝ) = h * Real.sqrt h := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hh, Real.rpow_one, Real.sqrt_eq_rpow]
  have hh2_le : h ^ 2 ≤ h * Real.sqrt h := by
    rw [← hsqrt_le1, ← Real.rpow_natCast h 2]
    exact Real.rpow_le_rpow_of_exponent_ge hh hh1 (by norm_num)
  have hh4_le : h ^ 4 ≤ h * Real.sqrt h := by
    rw [← hsqrt_le1, ← Real.rpow_natCast h 4]
    exact Real.rpow_le_rpow_of_exponent_ge hh hh1 (by norm_num)
  let err_pt : ℝ := ((1 / 2) * C_diff * (9 / 8 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) +
    Cfk * M₈ * (1 + 1 / s₀ + s₀) + 2 ^ (n + 1) * s₀ * Cpkt) * (h * Real.sqrt h)
  have hpk_lb : ∀ z ∈ G, (h / 2) * ‖φ z.1‖ ^ 2 * E ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) - err_pt ≤
      weightedPacketConvK Ω h φ S s₀ z u := fun z hz => by
    have hz_good : z ∈ Budget.good Ω (2 + diam Ω) s₀ L (t ^ (-β)) := hG_eq ▸ hz
    obtain ⟨_, hreg, hT_ge, _, _, _, _, _⟩ := Budget.safe hΩ hs₀ hz_good
    obtain ⟨hmom8, hM₈_le, hdiff_z⟩ := hprof z.1 hreg.1
    let w := profileDens hΩ φ h z.1
    have hw_cont : Continuous w := profileDens_continuous hΩ φ h z.1
    have hw0 : ∀ ζ, 0 ≤ w ζ := profileDens_nonneg hΩ φ h z.1
    have hwi : Integrable w volume := hmom8.mono' hw_cont.aestronglyMeasurable (Eventually.of_forall fun ζ => by
      rw [Real.norm_of_nonneg (hw0 ζ)]
      exact le_mul_of_one_le_left (hw0 ζ) (one_le_pow₀ (by linarith [norm_nonneg ζ])))
    have hfc := weightedPacketConvK_sub_freeDensityConvK_le hΩ hS hφ hh hs₀ (by positivity) z u
      hw_cont hw0 hwi (fun ρ hρ s hs => hpack_all z hz_good ρ hρ s (hs.trans hT_ge))
    have hfk_z := hfk hw_cont hw0 hmom8 hM₈_le z.2 E hE_mem
    rw [← hu_eq] at hfk_z
    have hE_nn : 0 ≤ E ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) := Real.rpow_nonneg (by linarith [hE_mem.1]) _
    have h1 := (abs_le.mp hfc).1
    have h2 := (abs_le.mp hfk_z).1
    have h3 := (abs_le.mp hdiff_z).1
    have hdiff_E : (h / 2) * ((∫ ζ, w ζ) - ‖φ z.1‖ ^ 2) * E ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) ≥
        -((1 / 2) * C_diff * (9 / 8 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) * (h * Real.sqrt h)) := by
      have hA : -((C_diff * Real.sqrt h) * E ^ (((n + 1 : ℕ) : ℝ) / 2 - 1)) ≤
          ((∫ ζ, w ζ) - ‖φ z.1‖ ^ 2) * E ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) := by
        nlinarith [mul_le_mul_of_nonneg_right h3 hE_nn]
      have hB' : C_diff * Real.sqrt h * E ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) ≤
          C_diff * Real.sqrt h * (9 / 8 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) :=
        mul_le_mul_of_nonneg_left hE_pow_le (by positivity)
      nlinarith [hh]
    have hfk_err : Cfk * M₈ * (h ^ (3 / 2 : ℝ) + h ^ 2 / s₀ + s₀ * h ^ 4) ≤
        Cfk * M₈ * (1 + 1 / s₀ + s₀) * (h * Real.sqrt h) := by
      have hsum : h ^ (3 / 2 : ℝ) + h ^ 2 / s₀ + s₀ * h ^ 4 ≤ (1 + 1 / s₀ + s₀) * (h * Real.sqrt h) := by
        have hdiv : h ^ 2 / s₀ ≤ (1 / s₀) * (h * Real.sqrt h) := by
          rw [div_eq_mul_inv, one_div, mul_comm (s₀⁻¹)]; exact mul_le_mul_of_nonneg_right hh2_le (inv_nonneg.mpr hs₀.le)
        nlinarith [hsqrt_le1, hh4_le, hs₀]
      have := mul_le_mul_of_nonneg_left hsum (mul_nonneg hCfk0 hM₈)
      linarith
    have hpk_err : 2 ^ (n + 1) * s₀ * (Cpkt * h ^ 4) ≤ 2 ^ (n + 1) * s₀ * Cpkt * (h * Real.sqrt h) := by
      have := mul_le_mul_of_nonneg_left hh4_le (show 0 ≤ 2 ^ (n + 1) * s₀ * Cpkt by positivity)
      linarith
    dsimp only [err_pt]; linarith
  -- Integrate `hpk_lb` over `G` and use exact leading-term cancellation over `univ = G ∪ Gᶜ`!
  have hae_liou : ∀ᵐ z : State (n + 1) ∂liouville Ω, z.1 ∈ Ω := by
    unfold liouville dx
    exact (Measure.ae_prod_iff_ae_ae (hΩ.2.2.1.measurableSet.preimage measurable_fst)).mpr
      ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun x hx => Eventually.of_forall fun _ => hx)
  have hphi_int_L : Integrable (fun z : State (n + 1) => ‖φ z.1‖ ^ 2) (liouville Ω) :=
    (integrable_const M_φ).mono' ((hφ.continuous.comp continuous_fst).norm.pow 2).aestronglyMeasurable
      (hae_liou.mono fun z hz => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hbd_φ z.1 (subset_closure hz))
  have hphi_univ : (∫ z : State (n + 1), ‖φ z.1‖ ^ 2 ∂liouville Ω) =
      (((n + 1 : ℕ) : ℝ) * omega (n + 1)) * ∫ x, ‖φ x‖ ^ 2 ∂dx Ω := by
    unfold liouville
    rw [MeasureTheory.integral_prod _ hphi_int_L]
    have hdir_val : (directions (n + 1) univ).toReal = ((n + 1 : ℕ) : ℝ) * omega (n + 1) := by
      simpa only [Measure.real] using directions_real_univ (n + 1)
    simp_rw [integral_const, smul_eq_mul, Measure.real, hdir_val, integral_const_mul]
  have hphi_split : (∫ z in G, ‖φ z.1‖ ^ 2 ∂liouville Ω) =
      (((n + 1 : ℕ) : ℝ) * omega (n + 1)) * (∫ x, ‖φ x‖ ^ 2 ∂dx Ω) -
      ∫ z in Gᶜ, ‖φ z.1‖ ^ 2 ∂liouville Ω := by
    have := integral_add_compl hG hphi_int_L; rw [hphi_univ] at this; linarith
  have hphi_Gc : (∫ z in Gᶜ, ‖φ z.1‖ ^ 2 ∂liouville Ω) ≤ M_φ * (liouville Ω).real Gᶜ := by
    calc (∫ z in Gᶜ, ‖φ z.1‖ ^ 2 ∂liouville Ω)
        ≤ ∫ _ in Gᶜ, M_φ ∂liouville Ω := integral_mono_ae hphi_int_L.integrableOn (integrable_const M_φ)
          ((ae_restrict_of_ae hae_liou).mono fun z hz => hbd_φ z.1 (subset_closure hz))
      _ = M_φ * (liouville Ω).real Gᶜ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hint_lb : ((h / 2) * E ^ (((n + 1 : ℕ) : ℝ) / 2 - 1)) * (∫ z in G, ‖φ z.1‖ ^ 2 ∂liouville Ω) -
      err_pt * (liouville Ω).real G ≤ ∫ z in G, weightedPacketConvK Ω h φ S s₀ z u ∂liouville Ω := by
    have hlhs_int : IntegrableOn (fun z : State (n + 1) =>
        (h / 2) * ‖φ z.1‖ ^ 2 * E ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) - err_pt) G (liouville Ω) :=
      ((hphi_int_L.integrableOn.const_mul (h / 2)).mul_const _).sub (integrable_const err_pt)
    have hmono := setIntegral_mono_on hlhs_int hint_pk hG hpk_lb
    rw [integral_sub ((hphi_int_L.integrableOn.const_mul (h / 2)).mul_const _) (integrable_const err_pt),
      integral_mul_const, integral_const_mul, setIntegral_const, smul_eq_mul] at hmono
    calc ((h / 2) * E ^ (((n + 1 : ℕ) : ℝ) / 2 - 1)) * (∫ z in G, ‖φ z.1‖ ^ 2 ∂liouville Ω) -
            err_pt * (liouville Ω).real G
        = (h / 2) * (∫ z in G, ‖φ z.1‖ ^ 2 ∂liouville Ω) * E ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) -
            (liouville Ω).real G * err_pt := by ring
      _ ≤ ∫ z in G, weightedPacketConvK Ω h φ S s₀ z u ∂liouville Ω := hmono
  have h2pih_h : (2 * Real.pi * h) ^ (-((n + 1 : ℕ) : ℝ)) * h =
      (2 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) * h ^ (1 - ((n + 1 : ℕ) : ℝ)) := by
    rw [Real.mul_rpow (by positivity) hh.le, mul_assoc]; congr 1
    rw [show (1 - ((n + 1 : ℕ) : ℝ)) = -((n + 1 : ℕ) : ℝ) + 1 by ring, Real.rpow_add hh, Real.rpow_one]
  have hcancel_lead : (2 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) *
      ((1 / 2) * (((n + 1 : ℕ) : ℝ) * omega (n + 1))) = (((n + 1 : ℕ) : ℝ) / 2) * a (n + 1) := by
    unfold a; rw [Real.rpow_neg (by positivity), Real.rpow_natCast]; ring
  have hG_le_univ : (liouville Ω).real G ≤ (liouville Ω).real (univ : Set (State (n + 1))) :=
    measureReal_mono (subset_univ G) (measure_ne_top _ _)
  have hE_nn : 0 ≤ E ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) := Real.rpow_nonneg (by linarith [hE_mem.1]) _
  have hmul_lb := mul_le_mul_of_nonneg_left hint_lb (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi * h) (-((n + 1 : ℕ) : ℝ)))
  have hlead_eq : (2 * Real.pi * h) ^ (-((n + 1 : ℕ) : ℝ)) *
      ((h / 2) * E ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) * (∫ z in G, ‖φ z.1‖ ^ 2 ∂liouville Ω)) =
      (((n + 1 : ℕ) : ℝ) / 2) * a (n + 1) * E ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) *
        h ^ (1 - ((n + 1 : ℕ) : ℝ)) * (∫ x, ‖φ x‖ ^ 2 ∂dx Ω) -
      (2 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) * (1 / 2) * E ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) *
        h ^ (1 - ((n + 1 : ℕ) : ℝ)) * (∫ z in Gᶜ, ‖φ z.1‖ ^ 2 ∂liouville Ω) := by
    rw [hphi_split, show (2 * Real.pi * h) ^ (-((n + 1 : ℕ) : ℝ)) *
        ((h / 2) * E ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) *
          ((((n + 1 : ℕ) : ℝ) * omega (n + 1)) * (∫ x, ‖φ x‖ ^ 2 ∂dx Ω) - ∫ z in Gᶜ, ‖φ z.1‖ ^ 2 ∂liouville Ω)) =
        ((2 * Real.pi * h) ^ (-((n + 1 : ℕ) : ℝ)) * h) * (1 / 2) * E ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) *
          ((((n + 1 : ℕ) : ℝ) * omega (n + 1)) * (∫ x, ‖φ x‖ ^ 2 ∂dx Ω) - ∫ z in Gᶜ, ‖φ z.1‖ ^ 2 ∂liouville Ω) by ring,
      h2pih_h]
    calc (2 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) * h ^ (1 - ((n + 1 : ℕ) : ℝ)) * (1 / 2) * E ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) *
          ((((n + 1 : ℕ) : ℝ) * omega (n + 1)) * (∫ x, ‖φ x‖ ^ 2 ∂dx Ω) - ∫ z in Gᶜ, ‖φ z.1‖ ^ 2 ∂liouville Ω)
        = ((2 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) * ((1 / 2) * (((n + 1 : ℕ) : ℝ) * omega (n + 1)))) *
            E ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) * h ^ (1 - ((n + 1 : ℕ) : ℝ)) * (∫ x, ‖φ x‖ ^ 2 ∂dx Ω) -
          (2 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) * (1 / 2) * E ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) *
            h ^ (1 - ((n + 1 : ℕ) : ℝ)) * (∫ z in Gᶜ, ‖φ z.1‖ ^ 2 ∂liouville Ω) := by ring
      _ = _ := by rw [hcancel_lead]
  have herr_eq : (2 * Real.pi * h) ^ (-((n + 1 : ℕ) : ℝ)) * (err_pt * (liouville Ω).real G) ≤
      h ^ (1 - ((n + 1 : ℕ) : ℝ)) * ((2 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) *
        (liouville Ω).real (univ : Set (State (n + 1))) *
        ((1 / 2) * C_diff * (9 / 8 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) +
         Cfk * M₈ * (1 + 1 / s₀ + s₀) + 2 ^ (n + 1) * s₀ * Cpkt) * Real.sqrt h) := by
    have hrew : (2 * Real.pi * h) ^ (-((n + 1 : ℕ) : ℝ)) * (err_pt * (liouville Ω).real G) =
        ((2 * Real.pi * h) ^ (-((n + 1 : ℕ) : ℝ)) * h) * (liouville Ω).real G *
          ((1 / 2) * C_diff * (9 / 8 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) +
           Cfk * M₈ * (1 + 1 / s₀ + s₀) + 2 ^ (n + 1) * s₀ * Cpkt) * Real.sqrt h := by
      dsimp only [err_pt]; ring
    rw [hrew, h2pih_h]
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hG_le_univ (show 0 ≤ (2 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) * h ^ (1 - ((n + 1 : ℕ) : ℝ)) by positivity))
      (show 0 ≤ ((1 / 2) * C_diff * (9 / 8 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) +
        Cfk * M₈ * (1 + 1 / s₀ + s₀) + 2 ^ (n + 1) * s₀ * Cpkt) * Real.sqrt h by positivity)
    linarith
  have hGc_term : (2 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) * (1 / 2) * E ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) *
      h ^ (1 - ((n + 1 : ℕ) : ℝ)) * (∫ z in Gᶜ, ‖φ z.1‖ ^ 2 ∂liouville Ω) ≤
      h ^ (1 - ((n + 1 : ℕ) : ℝ)) * (((2 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) * (1 / 2) * M_φ *
        (9 / 8 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2 - 1)) * (liouville Ω).real Gᶜ) := by
    have hprod := mul_le_mul hE_pow_le hphi_Gc (integral_nonneg fun _ => sq_nonneg _) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hprod (show 0 ≤ (2 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) * (1 / 2) * h ^ (1 - ((n + 1 : ℕ) : ℝ)) by positivity)
    linarith
  have hrest_step : weightedRestConvK Ω S h φ s₀ G u ≤
      h ^ (1 - ((n + 1 : ℕ) : ℝ)) * (((2 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) * (1 / 2) * M_φ *
        (9 / 8 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2 - 1)) * (liouville Ω).real Gᶜ) +
      Cshort * h ^ (1 - ((n + 1 : ℕ) : ℝ)) * Real.sqrt h +
      h ^ (1 - ((n + 1 : ℕ) : ℝ)) * ((2 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) *
        (liouville Ω).real (univ : Set (State (n + 1))) *
        ((1 / 2) * C_diff * (9 / 8 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) +
         Cfk * M₈ * (1 + 1 / s₀ + s₀) + 2 ^ (n + 1) * s₀ * Cpkt) * Real.sqrt h) := by
    rw [hrest_eq]; rw [mul_sub] at hmul_lb; rw [hlead_eq] at hmul_lb
    linarith [htot_ub, hmul_lb, herr_eq, hGc_term]
  refine hrest_step.trans ?_
  have h1 : 0 ≤ h ^ (1 - ((n + 1 : ℕ) : ℝ)) * (liouville Ω).real Gᶜ := mul_nonneg (by positivity) measureReal_nonneg
  have h2 : 0 ≤ h ^ (1 - ((n + 1 : ℕ) : ℝ)) * Real.sqrt h := by positivity
  linarith

set_option maxHeartbeats 800000 in
/-- **Weighted `PacketEstimate` for `ψ = |φ|²`** (`main.tex §13.3`), BOTH cutoffs `c : Cut`,
ANY `Partition Ω D` and `BasisFor Ω D 0 S`! -/
theorem weighted_packetEstimate_sq {Ω D : Set (V (n + 1))} (hΩ : Domain Ω)
    (hD : Partition Ω D) {S : Spectrum (n + 1)} (hS : BasisFor Ω D 0 S)
    {φ : Func (n + 1)} (hφ : ContDiff ℝ ∞ φ) {β : ℝ} (_hβ : 0 < β)
    (hshort : WeightedShortTimeExpansion hΩ hD hS (contDiff_norm_sq_complex hφ))
    (hpack : WeightedPacketComparison hΩ hD hS φ hφ β) (c : Cut) :
    Budget.PacketEstimate Ω β (fun t => ‖weightedRemainder Ω D S c (fun y => ((‖φ y‖ ^ 2 : ℝ) : ℂ)) t‖) := by
  have hd : 2 ≤ n + 1 := hΩ.1
  have : IsFiniteMeasure (liouville Ω) := finite_liouville hΩ.2.2.2.1
  obtain ⟨s₀, h₀, Cshort, hs₀, hh₀, hCshort0, hshort_ev⟩ := hshort
  obtain ⟨a_p, Cpkt, h₁, m_p, ha_p, hCpkt0, hh₁, hpack_ev⟩ := hpack s₀ hs₀
  obtain ⟨_, _, hbudg_ev⟩ := Budget.observation_budget hΩ (D := 2 + diam Ω)
    (add_nonneg (by norm_num) (diam_nonneg (s := Ω))) hs₀
  obtain ⟨m_b, hm_b⟩ := eventually_atTop.mp hbudg_ev
  obtain ⟨B, hB, hgrowth⟩ := count_growth_global_partition hΩ hD hS
  obtain ⟨Ctaub, hCtaub, htaub⟩ := tauberian_step_of_band_growth (n + 1) hd
  obtain ⟨Cfk, hCfk0, hfk⟩ := freeDensityConvK_asymp (n + 1) hd
  obtain ⟨Cfd, hCfd0, hfd⟩ := freeDensityConvDiff_bound (n + 1) hd
  obtain ⟨Cfd_c, hCfd_c0, hfd_c⟩ := weightedPacketConvF_sub_freeDensityConvDiff_le hΩ hS hφ
  obtain ⟨M₈, C_diff, hM₈, hC_diff, hprof_all⟩ := exists_profileDens_bounds hΩ hφ
  obtain ⟨M, hM⟩ := hΩ.2.2.2.1.isCompact_closure.exists_bound_of_continuousOn hφ.continuous.continuousOn
  let M_φ : ℝ := (max M 0) ^ 2
  have hM_φ : 0 ≤ M_φ := sq_nonneg _
  have hbd_φ : ∀ y ∈ closure Ω, ‖φ y‖ ^ 2 ≤ M_φ := fun y hy =>
    pow_le_pow_left₀ (norm_nonneg _) ((hM y hy).trans (le_max_left M 0)) 2
  have hmod_le : ∀ j : ℕ, modalSqWeight Ω S φ j ≤ M_φ := fun j => by
    unfold modalSqWeight
    have hnorm1 : (∫ y, ‖(S.φ j).f y‖ ^ 2 ∂dx Ω) = 1 := by
      have h1 := hS.2.1 j j; simp only [↓reduceIte] at h1
      have h2 := congrArg Complex.re h1; unfold pair at h2
      have heq : (fun y => (S.φ j).f y * conj ((S.φ j).f y)) = fun y => ((‖(S.φ j).f y‖ ^ 2 : ℝ) : ℂ) := by
        ext y; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [heq, integral_complex_ofReal, Complex.ofReal_re, Complex.one_re] at h2; exact h2
    have hmode := (hS.1 j).1.1.1.norm.integrable_sq
    calc (∫ y, ‖φ y‖ ^ 2 * ‖(S.φ j).f y‖ ^ 2 ∂dx Ω)
        ≤ ∫ y, M_φ * ‖(S.φ j).f y‖ ^ 2 ∂dx Ω := by
          refine integral_mono_ae ?_ (hmode.const_mul M_φ) ?_
          · refine (hmode.const_mul M_φ).mono' ((hφ.continuous.norm.pow 2).aestronglyMeasurable.mul hmode.aestronglyMeasurable) ?_
            filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with y hy
            rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
            exact mul_le_mul_of_nonneg_right (hbd_φ y (subset_closure hy)) (sq_nonneg _)
          · filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with y hy
            exact mul_le_mul_of_nonneg_right (hbd_φ y (subset_closure hy)) (sq_nonneg _)
      _ = M_φ := by rw [integral_const_mul, hnorm1, mul_one]
  let m : ℕ := max m_p m_b
  let Vtot : ℝ := (liouville Ω).real (univ : Set (State (n + 1)))
  have hVtot0 : 0 ≤ Vtot := measureReal_nonneg
  let Mpkt : ℝ := (1 / 2) * M₈ * (9 / 8 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) +
    Cfk * M₈ * (1 + 1 / s₀ + 1) + 2 ^ (n + 1) * Cpkt + 1
  let Cgood1 : ℝ := Ctaub * Mpkt
  let Cgood2 : ℝ := Ctaub * B * (2 ^ ((n + 1) - 1) * M_φ) / s₀ ^ ((n + 1) + 2) +
    Cfd * M₈ * (1 / s₀ ^ 2 + 1) + Cfd_c * (1 + 1 / s₀) * Cpkt + 1
  let Crest0 : ℝ := (2 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) * (1 / 2) * M_φ *
    (9 / 8 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) + 1
  let Crest_loss : ℝ := Cshort + (2 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) * Vtot *
    ((1 / 2) * C_diff * (9 / 8 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) +
     Cfk * M₈ * (1 + 1 / s₀ + s₀) + 2 ^ (n + 1) * s₀ * Cpkt) + 1
  let A₁ : ℝ := Ctaub * Crest0 / s₀ + 1
  let A₂ : ℝ := (2 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) * Cgood1 + 1
  let A₃ : ℝ := (2 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) * Vtot * Cgood2 +
    Ctaub * (Crest_loss / s₀ + B * M_φ / s₀ ^ ((n + 1) + 2)) + Cshort + 1
  apply AuxBridge.TauberianStep.packetEstimate_of_tauberian_decomp
  refine ⟨s₀, A₁, A₂, A₃, a_p, m, hs₀, by positivity, by positivity, by positivity, ha_p, ?_⟩
  have ht_log : ∀ᶠ t : ℝ in atTop, a_p * Real.log t * (t⁻¹) ^ 2 ≤ 1 := by
    filter_upwards [eventually_ge_atTop (max 2 ((2 * a_p + 1) ^ 2))] with t ht
    have ht2 : 2 ≤ t := le_trans (le_max_left _ _) ht
    have ht_pos : 0 < t := by linarith
    have hsqrt_t : 2 * a_p + 1 ≤ Real.sqrt t := by
      rw [Real.le_sqrt (by positivity) ht_pos.le]; exact le_trans (le_max_right _ _) ht
    have hlog_le : Real.log t ≤ 2 * Real.sqrt t := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ht_pos)
      rw [Real.log_sqrt ht_pos.le] at h1; linarith
    have hprod1 : a_p * Real.log t * t⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ ht_pos, one_mul]
      have h1 : a_p * Real.log t ≤ 2 * a_p * Real.sqrt t := by nlinarith
      have h2 : 2 * a_p * Real.sqrt t ≤ Real.sqrt t * Real.sqrt t := by nlinarith [Real.sqrt_nonneg t]
      rw [Real.mul_self_sqrt ht_pos.le] at h2; linarith
    have ht1 : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    calc a_p * Real.log t * (t⁻¹) ^ 2 = (a_p * Real.log t * t⁻¹) * t⁻¹ := by ring
      _ ≤ 1 * 1 := mul_le_mul hprod1 ht1 (by positivity) zero_le_one
      _ = 1 := one_mul 1
  filter_upwards [ht_log, eventually_ge_atTop (max 32 (max h₀⁻¹ (max h₁⁻¹ (1 + s₀))))] with t ht_log2 ht_big
  intro L hmL hL_log
  have ht32 : 32 ≤ t := le_trans (le_max_left _ _) ht_big
  have ht_pos : 0 < t := by linarith
  let h : ℝ := t⁻¹
  have hh : 0 < h := inv_pos.mpr ht_pos
  have hh32 : h ≤ 1 / 32 := by dsimp only [h]; rw [one_div]; exact inv_anti₀ (by norm_num) ht32
  have hh16 : h < 1 / 16 := by linarith
  have hh1 : h ≤ 1 := by linarith
  have hhh₀ : h ≤ h₀ := by
    have : h₀⁻¹ ≤ t := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) ht_big)
    simpa [h] using inv_anti₀ (inv_pos.mpr hh₀) this
  have hhh₁ : h ≤ h₁ := by
    have : h₁⁻¹ ≤ t := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _ |>.trans ht_big))
    simpa [h] using inv_anti₀ (inv_pos.mpr hh₁) this
  have hinv_h : h⁻¹ = t := inv_inv t
  have h1divh : 1 / h = t := by rw [one_div, hinv_h]
  have hpow_β : h ^ β = t ^ (-β) := by dsimp only [h]; rw [Real.inv_rpow ht_pos.le, Real.rpow_neg ht_pos.le]
  let G : Set (State (n + 1)) := Budget.good Ω (2 + diam Ω) s₀ L (t ^ (-β))
  have hG : MeasurableSet G := (hm_b L (le_trans (le_max_right _ _) hmL) (t ^ (-β))).1
  have hL_h : (L : ℝ) ≤ a_p * Real.log h⁻¹ := by rw [hinv_h]; exact hL_log
  have hshort_h := hshort_ev h hh hhh₀
  have hhd_eq : h ^ (1 - ((n + 1 : ℕ) : ℝ)) = t ^ ((n + 1) - 1) := by
    have hsub : (1 - ((n + 1 : ℕ) : ℝ)) = -(((n + 1) - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n + 1), Nat.cast_one]; ring
    rw [hsub, Real.rpow_neg hh.le, Real.rpow_natCast, show h = t⁻¹ from rfl, inv_pow, inv_inv]
  have hhd_full : h ^ (-((n + 1 : ℕ) : ℝ)) = t ^ (n + 1) := by
    rw [Real.rpow_neg hh.le, Real.rpow_natCast, show h = t⁻¹ from rfl, inv_pow, inv_inv]
  have h2pih_h : (2 * Real.pi * h) ^ (-((n + 1 : ℕ) : ℝ)) * h =
      (2 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) * h ^ (1 - ((n + 1 : ℕ) : ℝ)) := by
    rw [Real.mul_rpow (by positivity) hh.le, mul_assoc]; congr 1
    rw [show (1 - ((n + 1 : ℕ) : ℝ)) = -((n + 1 : ℕ) : ℝ) + 1 by ring, Real.rpow_add hh, Real.rpow_one]
  -- Check `hwt_le` with our `M_φ`:
  have hwt_le : ∀ z j, 0 ≤ weightedPacketWeight Ω h φ S thetaCut z j ∧
      weightedPacketWeight Ω h φ S thetaCut z j ≤ 2 ^ ((n + 1) - 1) * M_φ := fun z j => by
    refine ⟨weightedPacketWeight_nonneg Ω h φ S thetaCut_nonneg z j, ?_⟩
    have hpt : ∀ ρ ∈ Ioi (0 : ℝ),
        thetaCut ρ * ρ ^ ((n + 1) - 1) * ‖pair Ω (S.φ j).f (weightedPacket h φ z.1 (ρ • z.2.val))‖ ^ 2 ≤
          (Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => (2 ^ ((n + 1) - 1) * M_φ : ℝ)) ρ := fun ρ hρ => by
      by_cases hmem : ρ ∈ Icc (1 / 2 : ℝ) (3 / 2)
      · rw [indicator_of_mem hmem]
        have h1 : thetaCut ρ * ρ ^ ((n + 1) - 1) ≤ 2 ^ ((n + 1) - 1) := by
          have := mul_le_mul (thetaCut_le_one ρ)
            (pow_le_pow_left₀ (by linarith [hmem.1]) (by linarith [hmem.2] : ρ ≤ 2) ((n + 1) - 1))
            (pow_nonneg (by linarith [hmem.1]) _) zero_le_one
          linarith
        have h2 : ‖pair Ω (S.φ j).f (weightedPacket h φ z.1 (ρ • z.2.val))‖ ^ 2 ≤ M_φ := by
          have hpeq : pair Ω (S.φ j).f (weightedPacket h φ z.1 (ρ • z.2.val)) =
              ⟪packetLp hΩ h z.1 (ρ • z.2.val), mulConjLp hΩ hφ (modeVec hS j)⟫ := by
            rw [← inner_weightedPacketLp_eq_mulConj, inner_weightedPacketLp]
            exact pair_congr (modeVec_ae hS j).symm EventuallyEq.rfl
          rw [hpeq]
          have hcs := norm_inner_le_norm (𝕜 := ℂ) (packetLp hΩ h z.1 (ρ • z.2.val)) (mulConjLp hΩ hφ (modeVec hS j))
          have hp1 := packetLp_norm_le_one hΩ hh z.1 (ρ • z.2.val)
          have hu_le : ‖mulConjLp hΩ hφ (modeVec hS j)‖ ^ 2 ≤ M_φ := by
            rw [norm_sq_mulConjLp_mode hΩ hS hφ j]; exact hmod_le j
          calc ‖⟪packetLp hΩ h z.1 (ρ • z.2.val), mulConjLp hΩ hφ (modeVec hS j)⟫‖ ^ 2
              ≤ (1 * ‖mulConjLp hΩ hφ (modeVec hS j)‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (hcs.trans (mul_le_mul_of_nonneg_right hp1 (norm_nonneg _))) 2
            _ ≤ M_φ := by rwa [one_mul]
        exact mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
      · rw [indicator_of_notMem hmem, thetaCut_eq_zero_of_notMem_Ioo (fun hm => hmem ⟨hm.1.le, hm.2.le⟩), zero_mul, zero_mul]
    have hintR : IntegrableOn ((Icc (1 / 2 : ℝ) (3 / 2)).indicator fun _ => (2 ^ ((n + 1) - 1) * M_φ : ℝ)) (Ioi 0) volume :=
      ((integrableOn_const (by simp : volume (Icc (1 / 2 : ℝ) (3 / 2)) ≠ ⊤)).integrable_indicator measurableSet_Icc).integrableOn
    have hintL : IntegrableOn (fun ρ => thetaCut ρ * ρ ^ ((n + 1) - 1) *
        ‖pair Ω (S.φ j).f (weightedPacket h φ z.1 (ρ • z.2.val))‖ ^ 2) (Ioi 0) volume := by
      let u := mulConjLp hΩ hφ (modeVec hS j)
      have hpeq : ∀ ρ : ℝ, pair Ω (S.φ j).f (weightedPacket h φ z.1 (ρ • z.2.val)) = pair Ω u (packet h z.1 (ρ • z.2.val)) := fun ρ => by
        rw [← inner_packetLp hΩ, ← inner_weightedPacketLp_eq_mulConj, inner_weightedPacketLp]
        exact pair_congr (modeVec_ae hS j).symm EventuallyEq.rfl
      have hc : Continuous (fun ρ : ℝ => ‖pair Ω (S.φ j).f (weightedPacket h φ z.1 (ρ • z.2.val))‖ ^ 2) := by
        simp_rw [hpeq]
        have hδ : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
        have hCg : ∀ y : V (n + 1), gauss y ≤ Real.pi ^ (-((n + 1 : ℕ) : ℝ) / 4) := fun y => by
          unfold gauss; exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ‖y‖]))
        refine (continuous_of_dominated
          (bound := fun y => ‖(u : Func (n + 1)) y‖ * (Real.sqrt h ^ (-((n + 1 : ℕ) : ℝ) / 2) * Real.pi ^ (-((n + 1 : ℕ) : ℝ) / 4)))
          ?_ ?_ ?_ ?_).norm.pow 2
        · intro ρ
          exact ((Lp.aestronglyMeasurable u).mul
            (Complex.continuous_conj.comp (packet_contDiff h z.1 (ρ • z.2.val)).continuous).aestronglyMeasurable)
        · intro ρ; refine Eventually.of_forall fun y => ?_
          rw [norm_mul, RCLike.norm_conj]; unfold packet
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hδ.le _),
            show Complex.I * ((inner ℝ (ρ • z.2.val) (y - z.1) / h : ℝ) : ℂ) =
              ((inner ℝ (ρ • z.2.val) (y - z.1) / h : ℝ) : ℂ) * Complex.I by ring,
            Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (gauss_pos _).le]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hCg _) (by positivity)) (norm_nonneg _)
        · have : IsFiniteMeasure (dx Ω) := finite_dx hΩ.2.2.2.1
          exact ((Lp.memLp u).integrable one_le_two).norm.mul_const _
        · refine Eventually.of_forall fun y => ?_
          unfold packet
          have hin : Continuous (fun ρ : ℝ => inner ℝ (ρ • z.2.val) (y - z.1) / h) :=
            ((continuous_id.smul continuous_const).inner continuous_const).div_const h
          exact continuous_const.mul (Complex.continuous_conj.comp
            ((continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hin)))).mul continuous_const))
      exact (((thetaCut_contDiff.continuous.mul (continuous_id.pow _)).mul hc).integrable_of_hasCompactSupport
        ((thetaCut_hasCompactSupport.mul_right).mul_right)).integrableOn
    calc weightedPacketWeight Ω h φ S thetaCut z j
        ≤ ∫ ρ in Ioi (0 : ℝ), (Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => (2 ^ ((n + 1) - 1) * M_φ : ℝ)) ρ :=
          setIntegral_mono_on hintL hintR measurableSet_Ioi hpt
      _ ≤ ∫ ρ : ℝ, (Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => (2 ^ ((n + 1) - 1) * M_φ : ℝ)) ρ :=
          setIntegral_le_integral
            ((integrableOn_const (by simp : volume (Icc (1 / 2 : ℝ) (3 / 2)) ≠ ⊤)).integrable_indicator measurableSet_Icc)
            (Eventually.of_forall fun _ => indicator_nonneg (fun _ _ => by positivity) _)
      _ = 2 ^ ((n + 1) - 1) * M_φ := by
          rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
            Real.volume_real_Icc_of_le (by norm_num)]; norm_num
  have hpack_t : ∀ z ∈ Budget.good Ω (2 + diam Ω) s₀ L (t ^ (-β)),
      ∀ ρ ∈ Icc (1 / 2 : ℝ) (3 / 2), ∀ s : ℝ, |s| ≤ Budget.duration Ω L (t ^ (-β)) z →
        ‖corr h hS (weightedPacketLp hΩ h hφ z.1 (ρ • z.2.val)) s -
          freeDensityCorr (profileDens hΩ φ h z.1) h (ρ • z.2.val) s‖ ≤ Cpkt * h ^ 4 := fun z hz => by
    have hz' : z ∈ Budget.good Ω (2 + diam Ω) s₀ L (h ^ β) := by rwa [hpow_β]
    have hdur : Budget.duration Ω L (t ^ (-β)) z = Budget.duration Ω L (h ^ β) z := by rw [hpow_β]
    intro ρ hρ s hs; rw [hdur] at hs
    exact hpack_ev h hh hhh₁ L (le_trans (le_max_left _ _) hmL) hL_h z hz' ρ hρ s hs
  -- STEP 1: Good-set pointwise bound
  have hgood_pt : ∀ z ∈ G,
      |weightedPacketSharp Ω h φ S c z - weightedPacketConvF Ω h φ S s₀ z (1 / h)| ≤
        Cgood1 * (h / Budget.duration Ω L (t ^ (-β)) z) + Cgood2 * h ^ 2 := fun z hz =>
    weighted_good_pt hΩ hS hφ hs₀ hh hh32 hh16 hh1 hB hM_φ hM₈ hCtaub hCfk0 hCfd0 hCfd_c0 hCpkt0
      ht_pos rfl ht_log2 hL_log c hgrowth hwt_le
      (fun x hx => ⟨(hprof_all hh hh1 x hx).1, (hprof_all hh hh1 x hx).2.1⟩)
      (fun hW' hT' hM' hw' hd' => htaub c hB hW' hT' hh hh1 hM' hS.2.2.2 hgrowth hw' hd')
      (fun hw_c hw0 h8 hm8 T hT v E hE => hfk hw_c hw0 hM₈ h8 hm8 s₀ h T hs₀ hh hh16 hT v E hE)
      (fun hw_c hw0 h8 hm8 T hT v => hfd hw_c hw0 hM₈ h8 hm8 s₀ h T hs₀ hh hh16 hT v)
      (fun hT hδ z' u _ hw_c hw0 hwi hc => hfd_c hh hs₀ hT hδ z' u hw_c hw0 hwi hc)
      hz (hpack_t z hz)
  -- STEP 2: Remainder density upper bound
  have hrest_dens : ∀ u ∈ Icc (7 / (8 * h)) (9 / (8 * h)),
      weightedRestConvK Ω S h φ s₀ G u ≤
        h ^ (1 - ((n + 1 : ℕ) : ℝ)) * (Crest0 * (liouville Ω).real Gᶜ + Crest_loss * Real.sqrt h) := fun u hu =>
    weighted_rest_dens hΩ hS hφ hs₀ hh hh16 hh1 hM_φ hM₈ hC_diff hCfk0 hCpkt0 ht_pos rfl hG rfl
      hbd_φ (fun x hx => hprof_all hh hh1 x hx) hshort_h.1
      (fun hw_c hw0 h8 hm8 v E hE => hfk hw_c hw0 hM₈ h8 hm8 s₀ h s₀ hs₀ hh hh16 le_rfl v E hE)
      hpack_t ⟨B, hB, hgrowth⟩ hu
  -- STEP 3: Remainder Tauberian bound at `T = s₀`
  have hrest_bd : ∀ j, 0 ≤ weightedRestWeight Ω h φ S thetaCut G j ∧
      weightedRestWeight Ω h φ S thetaCut G j ≤ M_φ := fun j =>
    ⟨(weightedRestWeight_bounds hΩ hS hφ hh hG j).1,
     (weightedRestWeight_bounds hΩ hS hφ hh hG j).2.trans (hmod_le j)⟩
  let Mrest : ℝ := h ^ (1 - ((n + 1 : ℕ) : ℝ)) * (Crest0 * (liouville Ω).real Gᶜ + Crest_loss * Real.sqrt h)
  have hMrest0 : 0 ≤ Mrest := mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by positivity) measureReal_nonneg) (by positivity))
  obtain ⟨_, htaub_rest⟩ := htaub c hB hM_φ hs₀ hh hh1 hMrest0 hS.2.2.2 hgrowth hrest_bd hrest_dens
  have hstep_summ : Summable (fun j => stepFn c (1 / h - h * S.μ j)) := by
    have hfin : ({j : ℕ | S.μ j ≤ (1 / h) ^ 2} : Set ℕ).Finite := by
      obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp hS.2.2.2 ((1 / h) ^ 2 + 1))
      refine (Set.finite_lt_nat N).subset fun j hj => ?_
      by_contra hlt; have := hN j (Nat.not_lt.mp hlt); simp only [Set.mem_ofPred_eq] at hj; linarith
    refine summable_of_ne_finset_zero (s := hfin.toFinset) fun j hj => ?_
    have hnot : ¬ S.μ j ≤ (1 / h) ^ 2 := fun hm => hj (hfin.mem_toFinset.mpr hm)
    have hlt : 1 / h - h * S.μ j < 0 := by
      have hsq : (1 / h) ^ 2 = (1 / h) / h := by field_simp [hh.ne']
      rw [hsq, le_div_iff₀ hh, mul_comm] at hnot; push Not at hnot; linarith
    have hlt' : h⁻¹ < h * S.μ j := by rw [← one_div]; linarith
    unfold stepFn
    cases c with
    | closed => simp [not_le.mpr hlt']
    | strict => simp [not_lt.mpr hlt'.le]
  have hFT_s₀_summ : Summable (fun j => FT s₀ (1 / h - h * S.μ j)) := by
    obtain ⟨_, _, hstail⟩ := summable_and_tail_of_growth (n + 1) hd
    have hinv := (hstail hB zero_le_one hs₀ hh hh1 hS.2.2.2 hgrowth (fun _ => ⟨zero_le_one, le_rfl⟩)).1 (1 / h) (by positivity)
    obtain ⟨Kft, hKft, hft_dec⟩ := step_sub_FT_decay ((n + 1) + 2)
    have hdiff_s : Summable (fun j => |stepFn c (1 / h - h * S.μ j) - FT s₀ (1 / h - h * S.μ j)|) :=
      (hinv.mul_left Kft).of_nonneg_of_le (fun _ => abs_nonneg _) fun j => by
        simpa [div_eq_mul_inv] using hft_dec c hs₀ (1 / h - h * S.μ j)
    refine (hstep_summ.add hdiff_s).of_nonneg_of_le (fun _ => FT_nonneg hs₀.le _) fun j => ?_
    have h1 := le_abs_self (FT s₀ (1 / h - h * S.μ j) - stepFn c (1 / h - h * S.μ j))
    rw [abs_sub_comm] at h1; linarith
  have hrest_err : |weightedRestSharp Ω S h φ c G - weightedRestConvF Ω S h φ s₀ G (1 / h)| ≤
      Ctaub * (Mrest / s₀ + B * M_φ * h ^ 2 / s₀ ^ ((n + 1) + 2)) := by
    have hs1 : Summable (fun j => stepFn c (1 / h - h * S.μ j) * weightedRestWeight Ω h φ S thetaCut G j) :=
      (hstep_summ.mul_right M_φ).of_nonneg_of_le
        (fun j => mul_nonneg (by unfold stepFn; cases c <;> split_ifs <;> norm_num) (hrest_bd j).1)
        (fun j => mul_le_mul_of_nonneg_left (hrest_bd j).2 (by unfold stepFn; cases c <;> split_ifs <;> norm_num))
    have hs2 : Summable (fun j => FT s₀ (1 / h - h * S.μ j) * weightedRestWeight Ω h φ S thetaCut G j) :=
      (hFT_s₀_summ.mul_right M_φ).of_nonneg_of_le
        (fun j => mul_nonneg (FT_nonneg hs₀.le _) (hrest_bd j).1)
        (fun j => mul_le_mul_of_nonneg_left (hrest_bd j).2 (FT_nonneg hs₀.le _))
    unfold weightedRestSharp weightedRestConvF
    rw [← hs1.tsum_sub hs2]
    have hnorm := norm_tsum_le_tsum_norm (hs1.sub hs2).norm
    simp only [Real.norm_eq_abs] at hnorm
    refine hnorm.trans ?_
    have heq : (fun j => |stepFn c (1 / h - h * S.μ j) * weightedRestWeight Ω h φ S thetaCut G j -
          FT s₀ (1 / h - h * S.μ j) * weightedRestWeight Ω h φ S thetaCut G j|) =
        fun j => |stepFn c (1 / h - h * S.μ j) - FT s₀ (1 / h - h * S.μ j)| * weightedRestWeight Ω h φ S thetaCut G j := by
      ext j; rw [← sub_mul, abs_mul, abs_of_nonneg (hrest_bd j).1]
    rw [heq]; exact htaub_rest
  -- STEP 4: Combine via positive subtraction + short-time primitive expansion
  obtain ⟨hint_sharp, hsub_sharp⟩ := weighted_positive_subtraction_general hΩ hS hφ hh hG
    (fun j => by unfold stepFn; cases c <;> split_ifs <;> norm_num) hstep_summ
  obtain ⟨hint_F, hsub_F⟩ := weighted_positive_subtraction_general hΩ hS hφ hh hG
    (fun j => FT_nonneg hs₀.le _) hFT_s₀_summ
  have hrem_real : ‖weightedRemainder Ω D S c (fun y => ((‖φ y‖ ^ 2 : ℝ) : ℂ)) t‖ =
      |(∑' j, stepFn c (1 / h - h * S.μ j) * modalSqWeight Ω S φ j) -
        (a (n + 1) * h ^ (-((n + 1 : ℕ) : ℝ)) * (∫ x, ‖φ x‖ ^ 2 ∂dx Ω) +
         b (n + 1) * h ^ (1 - ((n + 1 : ℕ) : ℝ)) *
           ((∫ y in frontier Ω \ D, ‖φ y‖ ^ 2 ∂area Ω) - ∫ y in D, ‖φ y‖ ^ 2 ∂area Ω))| := by
    have hdiag := weighted_diagonal_eq_tsum hΩ hS (contDiff_norm_sq_complex hφ) c hh
    conv_lhs at hdiag => rw [h1divh]
    have htsum_c : (∑' j : ℕ, (stepFn c (1 / h - h * S.μ j) : ℂ) *
          (∫ x, ((‖φ x‖ ^ 2 : ℝ) : ℂ) * ((‖(S.φ j).f x‖ ^ 2 : ℝ) : ℂ) ∂dx Ω)) =
        ((∑' j, stepFn c (1 / h - h * S.μ j) * modalSqWeight Ω S φ j : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun j => ?_
      rw [Complex.ofReal_mul]; congr 1
      unfold modalSqWeight; rw [← integral_complex_ofReal]
      exact integral_congr_ae (Eventually.of_forall fun x => by push_cast; ring)
    have hvol_c : (∫ x, ((‖φ x‖ ^ 2 : ℝ) : ℂ) ∂dx Ω) = ((∫ x, ‖φ x‖ ^ 2 ∂dx Ω : ℝ) : ℂ) := integral_complex_ofReal
    have harea1 : (∫ y in frontier Ω \ D, ((‖φ y‖ ^ 2 : ℝ) : ℂ) ∂area Ω) = ((∫ y in frontier Ω \ D, ‖φ y‖ ^ 2 ∂area Ω : ℝ) : ℂ) :=
      integral_complex_ofReal
    have harea2 : (∫ y in D, ((‖φ y‖ ^ 2 : ℝ) : ℂ) ∂area Ω) = ((∫ y in D, ‖φ y‖ ^ 2 ∂area Ω : ℝ) : ℂ) :=
      integral_complex_ofReal
    have hrem_eq_c : weightedRemainder Ω D S c (fun y => ((‖φ y‖ ^ 2 : ℝ) : ℂ)) t =
        (((∑' j, stepFn c (1 / h - h * S.μ j) * modalSqWeight Ω S φ j) -
          (a (n + 1) * h ^ (-((n + 1 : ℕ) : ℝ)) * (∫ x, ‖φ x‖ ^ 2 ∂dx Ω) +
           b (n + 1) * h ^ (1 - ((n + 1 : ℕ) : ℝ)) *
             ((∫ y in frontier Ω \ D, ‖φ y‖ ^ 2 ∂area Ω) - ∫ y in D, ‖φ y‖ ^ 2 ∂area Ω)) : ℝ) : ℂ) := by
      unfold weightedRemainder
      rw [hdiag, htsum_c, hvol_c, harea1, harea2, hhd_full, hhd_eq]
      push_cast; ring
    rw [hrem_eq_c, Complex.norm_real, Real.norm_eq_abs]
  have hshort_prim : |weightedTotalConvF Ω S φ h s₀ (1 / h) -
      (a (n + 1) * h ^ (-((n + 1 : ℕ) : ℝ)) * (∫ x, ‖φ x‖ ^ 2 ∂dx Ω) +
       b (n + 1) * h ^ (1 - ((n + 1 : ℕ) : ℝ)) *
         ((∫ y in frontier Ω \ D, ‖φ y‖ ^ 2 ∂area Ω) - ∫ y in D, ‖φ y‖ ^ 2 ∂area Ω))| ≤
      Cshort * h ^ (1 - ((n + 1 : ℕ) : ℝ)) * Real.sqrt h := by
    have hp := hshort_h.2
    rw [← weightedTotalConvF_eq_complex hΩ hS hφ] at hp
    have hvol_c : weightedVol Ω (fun y => ((‖φ y‖ ^ 2 : ℝ) : ℂ)) = ((∫ x, ‖φ x‖ ^ 2 ∂dx Ω : ℝ) : ℂ) := by
      unfold weightedVol; exact integral_complex_ofReal
    have hsurf_c : weightedSurf Ω D (fun y => ((‖φ y‖ ^ 2 : ℝ) : ℂ)) =
        (((∫ y in frontier Ω \ D, ‖φ y‖ ^ 2 ∂area Ω) - ∫ y in D, ‖φ y‖ ^ 2 ∂area Ω : ℝ) : ℂ) := by
      unfold weightedSurf; rw [integral_complex_ofReal, integral_complex_ofReal, Complex.ofReal_sub]
    rw [hvol_c, hsurf_c, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hp
    exact hp
  have hloss_eq : Budget.loss t = Real.sqrt h + h * (1 + |Real.log h|) := by
    unfold Budget.loss; rfl
  have hsqrt_le_loss : Real.sqrt h ≤ Budget.loss t := by
    rw [hloss_eq]; linarith [mul_nonneg hh.le (show 0 ≤ 1 + |Real.log h| by positivity)]
  have hh_le_loss : h ≤ Budget.loss t := by
    have hsq : h ≤ Real.sqrt h := by
      have : h = Real.sqrt h * Real.sqrt h := (Real.mul_self_sqrt hh.le).symm
      have hle1 : Real.sqrt h ≤ 1 := by rw [Real.sqrt_le_one]; exact hh1
      nlinarith [Real.sqrt_nonneg h]
    exact hsq.trans hsqrt_le_loss
  have hgood_int_bound : (2 * Real.pi * h) ^ (-((n + 1 : ℕ) : ℝ)) *
      |∫ z in G, (weightedPacketSharp Ω h φ S c z - weightedPacketConvF Ω h φ S s₀ z (1 / h)) ∂liouville Ω| ≤
      t ^ ((n + 1) - 1) * ((2 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) * Cgood1 *
        (∫ z in G, 1 / Budget.duration Ω L (t ^ (-β)) z ∂liouville Ω) +
        (2 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) * Vtot * Cgood2 * h) := by
    have hdur_meas : Measurable (Budget.duration Ω L (t ^ (-β))) := Budget.duration_measurable hΩ L (t ^ (-β))
    have hinv_dur_int : IntegrableOn (fun z => 1 / Budget.duration Ω L (t ^ (-β)) z) G (liouville Ω) := by
      refine (integrable_const (1 / s₀)).mono' (measurable_const.div hdur_meas).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hG] with z hz
      obtain ⟨_, _, hTz_ge, _, _, _, _, _⟩ := Budget.safe hΩ hs₀ hz
      rw [Real.norm_of_nonneg (one_div_nonneg.mpr (hs₀.le.trans hTz_ge))]
      exact one_div_le_one_div_of_le hs₀ hTz_ge
    have hdom_int : IntegrableOn (fun z => Cgood1 * (h / Budget.duration Ω L (t ^ (-β)) z) + Cgood2 * h ^ 2) G (liouville Ω) :=
      ((hinv_dur_int.const_mul (Cgood1 * h)).congr (Eventually.of_forall fun z => by ring)).add (integrable_const _)
    have h1 : |∫ z in G, (weightedPacketSharp Ω h φ S c z - weightedPacketConvF Ω h φ S s₀ z (1 / h)) ∂liouville Ω| ≤
        Cgood1 * h * (∫ z in G, 1 / Budget.duration Ω L (t ^ (-β)) z ∂liouville Ω) +
        Cgood2 * h ^ 2 * (liouville Ω).real G := by
      calc _ ≤ ∫ z in G, |weightedPacketSharp Ω h φ S c z - weightedPacketConvF Ω h φ S s₀ z (1 / h)| ∂liouville Ω :=
            abs_integral_le_integral_abs
        _ ≤ ∫ z in G, (Cgood1 * (h / Budget.duration Ω L (t ^ (-β)) z) + Cgood2 * h ^ 2) ∂liouville Ω :=
            setIntegral_mono_on (hint_sharp.sub hint_F).abs hdom_int hG hgood_pt
        _ = (∫ z in G, (Cgood1 * h) * (1 / Budget.duration Ω L (t ^ (-β)) z) ∂liouville Ω) +
            ∫ _ in G, (Cgood2 * h ^ 2) ∂liouville Ω := by
            rw [integral_add ((hinv_dur_int.const_mul (Cgood1 * h)).congr (Eventually.of_forall fun z => by ring)) (integrable_const _)]
            congr 1; exact setIntegral_congr_fun hG fun z _ => by ring
        _ = Cgood1 * h * (∫ z in G, 1 / Budget.duration Ω L (t ^ (-β)) z ∂liouville Ω) +
            Cgood2 * h ^ 2 * (liouville Ω).real G := by rw [integral_const_mul, setIntegral_const, smul_eq_mul]; ring
    have hG_le : (liouville Ω).real G ≤ Vtot := measureReal_mono (subset_univ G) (measure_ne_top _ _)
    calc (2 * Real.pi * h) ^ (-((n + 1 : ℕ) : ℝ)) *
          |∫ z in G, (weightedPacketSharp Ω h φ S c z - weightedPacketConvF Ω h φ S s₀ z (1 / h)) ∂liouville Ω|
        ≤ (2 * Real.pi * h) ^ (-((n + 1 : ℕ) : ℝ)) *
          (Cgood1 * h * (∫ z in G, 1 / Budget.duration Ω L (t ^ (-β)) z ∂liouville Ω) +
           Cgood2 * h ^ 2 * Vtot) := by
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity)
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hG_le (by positivity))
      _ = ((2 * Real.pi * h) ^ (-((n + 1 : ℕ) : ℝ)) * h) *
          (Cgood1 * (∫ z in G, 1 / Budget.duration Ω L (t ^ (-β)) z ∂liouville Ω) + Cgood2 * h * Vtot) := by ring
      _ = t ^ ((n + 1) - 1) * ((2 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) * Cgood1 *
          (∫ z in G, 1 / Budget.duration Ω L (t ^ (-β)) z ∂liouville Ω) +
          (2 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) * Vtot * Cgood2 * h) := by rw [h2pih_h, hhd_eq]; ring
  have hh2_le_td : h ^ 2 ≤ t ^ ((n + 1) - 1) * Budget.loss t := by
    have htd1 : (1 : ℝ) ≤ t ^ ((n + 1) - 1) := one_le_pow₀ (by linarith)
    calc h ^ 2 ≤ 1 * h := by nlinarith
      _ ≤ t ^ ((n + 1) - 1) * Budget.loss t := mul_le_mul htd1 hh_le_loss hh.le (by positivity)
  have hrest_final : |weightedRestSharp Ω S h φ c G - weightedRestConvF Ω S h φ s₀ G (1 / h)| ≤
      t ^ ((n + 1) - 1) * ((Ctaub * Crest0 / s₀) * (liouville Ω).real Gᶜ +
        Ctaub * (Crest_loss / s₀ + B * M_φ / s₀ ^ ((n + 1) + 2)) * Budget.loss t) := by
    refine hrest_err.trans ?_
    have hM_eq : Mrest / s₀ = t ^ ((n + 1) - 1) * ((Crest0 / s₀) * (liouville Ω).real Gᶜ + (Crest_loss / s₀) * Real.sqrt h) := by
      dsimp only [Mrest]; rw [hhd_eq]; ring
    rw [mul_add, hM_eq]
    have h1 : Ctaub * (t ^ ((n + 1) - 1) * ((Crest0 / s₀) * (liouville Ω).real Gᶜ + (Crest_loss / s₀) * Real.sqrt h)) ≤
        Ctaub * (t ^ ((n + 1) - 1) * ((Crest0 / s₀) * (liouville Ω).real Gᶜ + (Crest_loss / s₀) * Budget.loss t)) := by
      gcongr
    have h2 : Ctaub * (B * M_φ * h ^ 2 / s₀ ^ ((n + 1) + 2)) ≤
        Ctaub * (B * M_φ / s₀ ^ ((n + 1) + 2)) * (t ^ ((n + 1) - 1) * Budget.loss t) := by
      have := mul_le_mul_of_nonneg_left hh2_le_td (show 0 ≤ Ctaub * (B * M_φ / s₀ ^ ((n + 1) + 2)) by positivity)
      linarith [show Ctaub * (B * M_φ * h ^ 2 / s₀ ^ ((n + 1) + 2)) =
        Ctaub * (B * M_φ / s₀ ^ ((n + 1) + 2)) * h ^ 2 by ring]
    calc Ctaub * (t ^ ((n + 1) - 1) * ((Crest0 / s₀) * (liouville Ω).real Gᶜ + (Crest_loss / s₀) * Real.sqrt h)) +
          Ctaub * (B * M_φ * h ^ 2 / s₀ ^ ((n + 1) + 2))
        ≤ Ctaub * (t ^ ((n + 1) - 1) * ((Crest0 / s₀) * (liouville Ω).real Gᶜ + (Crest_loss / s₀) * Budget.loss t)) +
          Ctaub * (B * M_φ / s₀ ^ ((n + 1) + 2)) * (t ^ ((n + 1) - 1) * Budget.loss t) := add_le_add h1 h2
      _ = t ^ ((n + 1) - 1) * ((Ctaub * Crest0 / s₀) * (liouville Ω).real Gᶜ +
          Ctaub * (Crest_loss / s₀ + B * M_φ / s₀ ^ ((n + 1) + 2)) * Budget.loss t) := by ring
  have hshort_final : |weightedTotalConvF Ω S φ h s₀ (1 / h) -
      (a (n + 1) * h ^ (-((n + 1 : ℕ) : ℝ)) * (∫ x, ‖φ x‖ ^ 2 ∂dx Ω) +
       b (n + 1) * h ^ (1 - ((n + 1 : ℕ) : ℝ)) *
         ((∫ y in frontier Ω \ D, ‖φ y‖ ^ 2 ∂area Ω) - ∫ y in D, ‖φ y‖ ^ 2 ∂area Ω))| ≤
      t ^ ((n + 1) - 1) * (Cshort * Budget.loss t) := by
    refine hshort_prim.trans ?_; rw [hhd_eq]
    calc Cshort * t ^ ((n + 1) - 1) * Real.sqrt h
        ≤ Cshort * t ^ ((n + 1) - 1) * Budget.loss t := by gcongr
      _ = t ^ ((n + 1) - 1) * (Cshort * Budget.loss t) := by ring
  -- Combine the 3 terms cleanly
  have hdecomp : (∑' j, stepFn c (1 / h - h * S.μ j) * modalSqWeight Ω S φ j) -
      (a (n + 1) * h ^ (-((n + 1 : ℕ) : ℝ)) * (∫ x, ‖φ x‖ ^ 2 ∂dx Ω) +
       b (n + 1) * h ^ (1 - ((n + 1 : ℕ) : ℝ)) *
         ((∫ y in frontier Ω \ D, ‖φ y‖ ^ 2 ∂area Ω) - ∫ y in D, ‖φ y‖ ^ 2 ∂area Ω)) =
      (2 * Real.pi * h) ^ (-((n + 1 : ℕ) : ℝ)) *
        (∫ z in G, (weightedPacketSharp Ω h φ S c z - weightedPacketConvF Ω h φ S s₀ z (1 / h)) ∂liouville Ω) +
      (weightedRestSharp Ω S h φ c G - weightedRestConvF Ω S h φ s₀ G (1 / h)) +
      (weightedTotalConvF Ω S φ h s₀ (1 / h) -
        (a (n + 1) * h ^ (-((n + 1 : ℕ) : ℝ)) * (∫ x, ‖φ x‖ ^ 2 ∂dx Ω) +
         b (n + 1) * h ^ (1 - ((n + 1 : ℕ) : ℝ)) *
           ((∫ y in frontier Ω \ D, ‖φ y‖ ^ 2 ∂area Ω) - ∫ y in D, ‖φ y‖ ^ 2 ∂area Ω))) := by
    unfold weightedTotalConvF weightedPacketSharp weightedPacketConvF weightedRestSharp weightedRestConvF
    rw [integral_sub hint_sharp hint_F]
    linarith [hsub_sharp, hsub_F]
  rw [abs_of_nonneg (norm_nonneg _), hrem_real, hdecomp]
  have htri : |(2 * Real.pi * h) ^ (-((n + 1 : ℕ) : ℝ)) *
        (∫ z in G, (weightedPacketSharp Ω h φ S c z - weightedPacketConvF Ω h φ S s₀ z (1 / h)) ∂liouville Ω) +
      (weightedRestSharp Ω S h φ c G - weightedRestConvF Ω S h φ s₀ G (1 / h)) +
      (weightedTotalConvF Ω S φ h s₀ (1 / h) -
        (a (n + 1) * h ^ (-((n + 1 : ℕ) : ℝ)) * (∫ x, ‖φ x‖ ^ 2 ∂dx Ω) +
         b (n + 1) * h ^ (1 - ((n + 1 : ℕ) : ℝ)) *
           ((∫ y in frontier Ω \ D, ‖φ y‖ ^ 2 ∂area Ω) - ∫ y in D, ‖φ y‖ ^ 2 ∂area Ω)))| ≤
      (2 * Real.pi * h) ^ (-((n + 1 : ℕ) : ℝ)) *
        |∫ z in G, (weightedPacketSharp Ω h φ S c z - weightedPacketConvF Ω h φ S s₀ z (1 / h)) ∂liouville Ω| +
      |weightedRestSharp Ω S h φ c G - weightedRestConvF Ω S h φ s₀ G (1 / h)| +
      |weightedTotalConvF Ω S φ h s₀ (1 / h) -
        (a (n + 1) * h ^ (-((n + 1 : ℕ) : ℝ)) * (∫ x, ‖φ x‖ ^ 2 ∂dx Ω) +
         b (n + 1) * h ^ (1 - ((n + 1 : ℕ) : ℝ)) *
           ((∫ y in frontier Ω \ D, ‖φ y‖ ^ 2 ∂area Ω) - ∫ y in D, ‖φ y‖ ^ 2 ∂area Ω))| := by
    have h1 := abs_add_le
      ((2 * Real.pi * h) ^ (-((n + 1 : ℕ) : ℝ)) *
        (∫ z in G, (weightedPacketSharp Ω h φ S c z - weightedPacketConvF Ω h φ S s₀ z (1 / h)) ∂liouville Ω) +
        (weightedRestSharp Ω S h φ c G - weightedRestConvF Ω S h φ s₀ G (1 / h)))
      (weightedTotalConvF Ω S φ h s₀ (1 / h) -
        (a (n + 1) * h ^ (-((n + 1 : ℕ) : ℝ)) * (∫ x, ‖φ x‖ ^ 2 ∂dx Ω) +
         b (n + 1) * h ^ (1 - ((n + 1 : ℕ) : ℝ)) *
           ((∫ y in frontier Ω \ D, ‖φ y‖ ^ 2 ∂area Ω) - ∫ y in D, ‖φ y‖ ^ 2 ∂area Ω)))
    have h2 := abs_add_le
      ((2 * Real.pi * h) ^ (-((n + 1 : ℕ) : ℝ)) *
        (∫ z in G, (weightedPacketSharp Ω h φ S c z - weightedPacketConvF Ω h φ S s₀ z (1 / h)) ∂liouville Ω))
      (weightedRestSharp Ω S h φ c G - weightedRestConvF Ω S h φ s₀ G (1 / h))
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)] at h2
    linarith only [h1, h2]
  refine (htri.trans (add_le_add (add_le_add hgood_int_bound hrest_final) hshort_final)).trans ?_
  have h1 : 0 ≤ (liouville Ω).real Gᶜ := measureReal_nonneg
  have h2 : 0 ≤ ∫ z in G, 1 / Budget.duration Ω L (t ^ (-β)) z ∂liouville Ω :=
    integral_nonneg fun z => one_div_nonneg.mpr (Budget.duration_nonneg Ω L (t ^ (-β)) z)
  have h3 : 0 ≤ Budget.loss t := hh.le.trans hh_le_loss
  have htd0 : 0 ≤ t ^ ((n + 1) - 1) := by positivity
  have hgood_loss : (2 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) * Vtot * Cgood2 * h ≤
      (2 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) * Vtot * Cgood2 * Budget.loss t :=
    mul_le_mul_of_nonneg_left hh_le_loss (by positivity)
  have hA1 : Ctaub * Crest0 / s₀ ≤ A₁ := by dsimp only [A₁]; linarith
  have hA2 : (2 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) * Cgood1 ≤ A₂ := by dsimp only [A₂]; linarith
  have hA3 : (2 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) * Vtot * Cgood2 +
      Ctaub * (Crest_loss / s₀ + B * M_φ / s₀ ^ ((n + 1) + 2)) + Cshort ≤ A₃ := by dsimp only [A₃]; linarith
  have hinner : ((2 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) * Cgood1 *
        (∫ z in G, 1 / Budget.duration Ω L (t ^ (-β)) z ∂liouville Ω) +
        (2 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) * Vtot * Cgood2 * h) +
      ((Ctaub * Crest0 / s₀) * (liouville Ω).real Gᶜ +
        Ctaub * (Crest_loss / s₀ + B * M_φ / s₀ ^ ((n + 1) + 2)) * Budget.loss t) +
      (Cshort * Budget.loss t) ≤
      A₁ * (liouville Ω).real Gᶜ +
      A₂ * (∫ z in G, 1 / Budget.duration Ω L (t ^ (-β)) z ∂liouville Ω) +
      A₃ * Budget.loss t := by
    have ha1 := mul_le_mul_of_nonneg_right hA1 h1
    have ha2 := mul_le_mul_of_nonneg_right hA2 h2
    have ha3 := mul_le_mul_of_nonneg_right hA3 h3
    nlinarith only [hgood_loss, ha1, ha2, ha3]
  have hmul := mul_le_mul_of_nonneg_left hinner htd0
  linarith only [hmul]

/-- **Weighted `Theorem C` for `ψ = |φ|²`** (`main.tex §13.3`):
`InfimumBound (n + 1) (fun t => ‖weightedRemainder Ω D S c (|φ|²) t‖) (dynamicCost Ω β)`. -/
theorem weighted_theoremC_sq {Ω D : Set (V (n + 1))} (hΩ : Domain Ω)
    (hD : Partition Ω D) {S : Spectrum (n + 1)} (hS : BasisFor Ω D 0 S)
    {φ : Func (n + 1)} (hφ : ContDiff ℝ ∞ φ) {β : ℝ} (hβ : 0 < β)
    (hshort : WeightedShortTimeExpansion hΩ hD hS (contDiff_norm_sq_complex hφ))
    (hpack : WeightedPacketComparison hΩ hD hS φ hφ β) (c : Cut) :
    InfimumBound (n + 1) (fun t => ‖weightedRemainder Ω D S c (fun y => ((‖φ y‖ ^ 2 : ℝ) : ℂ)) t‖)
      (dynamicCost Ω β) :=
  extend_observation hΩ (fun L ε _ => measurable_W hΩ.2.2.1 L ε)
    (Budget.restricted_of_packets hΩ (weighted_packetEstimate_sq hΩ hD hS hφ hβ hshort hpack c))

/-- Subadditivity of `InfimumBound` under triangle inequality. -/
theorem infimumBound_of_le_sum {d : ℕ} {cost : ℝ → ℕ → ℝ} {R R₁ R₂ : ℝ → ℝ}
    (h₁ : InfimumBound d R₁ cost) (h₂ : InfimumBound d R₂ cost)
    (hle : ∀ᶠ t in atTop, |R t| ≤ |R₁ t| + |R₂ t|) :
    InfimumBound d R cost := by
  obtain ⟨C₁, hC₁, he₁⟩ := h₁
  obtain ⟨C₂, hC₂, he₂⟩ := h₂
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  filter_upwards [he₁, he₂, hle, eventually_gt_atTop (0 : ℝ)] with t ht₁ ht₂ hlt htp
  unfold normalized at ht₁ ht₂ ⊢
  calc |R t| / t ^ (d - 1) ≤ (|R₁ t| + |R₂ t|) / t ^ (d - 1) :=
        div_le_div_of_nonneg_right hlt (by positivity)
    _ = |R₁ t| / t ^ (d - 1) + |R₂ t| / t ^ (d - 1) := add_div _ _ _
    _ ≤ C₁ * sInf (cost t '' admissibleTimes t) + C₂ * sInf (cost t '' admissibleTimes t) := add_le_add ht₁ ht₂
    _ = (C₁ + C₂) * sInf (cost t '' admissibleTimes t) := by ring

/-- Scaling of `InfimumBound` under constant factor. -/
theorem infimumBound_of_le_const_mul {d : ℕ} {cost : ℝ → ℕ → ℝ} {R R₁ : ℝ → ℝ} {K : ℝ}
    (hK : 0 < K) (h₁ : InfimumBound d R₁ cost) (hle : ∀ᶠ t in atTop, |R t| ≤ K * |R₁ t|) :
    InfimumBound d R cost := by
  obtain ⟨C₁, hC₁, he₁⟩ := h₁
  refine ⟨K * C₁, mul_pos hK hC₁, ?_⟩
  filter_upwards [he₁, hle, eventually_gt_atTop (0 : ℝ)] with t ht₁ hlt htp
  unfold normalized at ht₁ ⊢
  calc |R t| / t ^ (d - 1) ≤ (K * |R₁ t|) / t ^ (d - 1) := div_le_div_of_nonneg_right hlt (by positivity)
    _ = K * (|R₁ t| / t ^ (d - 1)) := mul_div_assoc _ _ _
    _ ≤ K * (C₁ * sInf (cost t '' admissibleTimes t)) := mul_le_mul_of_nonneg_left ht₁ hK.le
    _ = (K * C₁) * sInf (cost t '' admissibleTimes t) := by ring

/-- **Full Weighted `Theorem C` for ALL Smooth Complex Weights `ψ : Func (n + 1)`** (`main.tex §13.3`):
Uses real/imaginary decomposition + `4 f = (f + 1)² - (f - 1)²` polarization to pass from
`ψ = |φ|²` to EVERY smooth complex weight `ψ`, EVERY `Partition Ω D`, EVERY `BasisFor Ω D 0 S`,
EVERY `0 < β < 1/2`, and BOTH cutoffs `c : Cut` (ZERO nonperiodicity required!). -/
theorem weighted_theoremC_complex {Ω D : Set (V (n + 1))} (hΩ : Domain Ω)
    (hD : Partition Ω D) {S : Spectrum (n + 1)} (hS : BasisFor Ω D 0 S)
    {ψ : Func (n + 1)} (hψ : ContDiff ℝ ∞ ψ) {β : ℝ} (hβ : 0 < β)
    (hpunc : ShortTimePuncturedWaveDecay)
    (hpack : ∀ (φ : Func (n + 1)) (hφ : ContDiff ℝ ∞ φ), WeightedPacketComparison hΩ hD hS φ hφ β)
    (c : Cut) :
    InfimumBound (n + 1) (fun t => ‖weightedRemainder Ω D S c ψ t‖) (dynamicCost Ω β) := by
  -- Real-part polarization helper: for any smooth real `f : V (n + 1) → ℝ`,
  -- `((f y : ℂ)) = (1/4) * |f y + 1|² - (1/4) * |f y - 1|²`.
  have hreal : ∀ (f : V (n + 1) → ℝ), ContDiff ℝ ∞ f →
      InfimumBound (n + 1) (fun t => ‖weightedRemainder Ω D S c (fun y => (f y : ℂ)) t‖) (dynamicCost Ω β) := fun f hf => by
    let φ₁ : Func (n + 1) := fun y => ((f y + 1 : ℝ) : ℂ)
    let φ₂ : Func (n + 1) := fun y => ((f y - 1 : ℝ) : ℂ)
    have hφ₁ : ContDiff ℝ ∞ φ₁ := Complex.ofRealCLM.contDiff.comp (hf.add contDiff_const)
    have hφ₂ : ContDiff ℝ ∞ φ₂ := Complex.ofRealCLM.contDiff.comp (hf.sub contDiff_const)
    have hb₁ := weighted_theoremC_sq hΩ hD hS hφ₁ hβ
      (weighted_shortTimeExpansion_of_punctured_wave_decay hpunc hΩ hD hS (contDiff_norm_sq_complex hφ₁))
      (hpack φ₁ hφ₁) c
    have hb₂ := weighted_theoremC_sq hΩ hD hS hφ₂ hβ
      (weighted_shortTimeExpansion_of_punctured_wave_decay hpunc hΩ hD hS (contDiff_norm_sq_complex hφ₂))
      (hpack φ₂ hφ₂) c
    have heq_f : (fun y => (f y : ℂ)) =
        fun y => ((1 / 4 : ℂ) * ((‖φ₁ y‖ ^ 2 : ℝ) : ℂ)) + ((-(1 / 4 : ℂ)) * ((‖φ₂ y‖ ^ 2 : ℝ) : ℂ)) := by
      ext y; dsimp only [φ₁, φ₂]
      rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      push_cast; ring
    have hle : ∀ t : ℝ, |‖weightedRemainder Ω D S c (fun y => (f y : ℂ)) t‖| ≤
        |‖weightedRemainder Ω D S c (fun y => ((‖φ₁ y‖ ^ 2 : ℝ) : ℂ)) t‖| +
        |‖weightedRemainder Ω D S c (fun y => ((‖φ₂ y‖ ^ 2 : ℝ) : ℂ)) t‖| := fun t => by
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _),
        heq_f, weightedRemainder_add Ω D S c hΩ hS
          (contDiff_const.mul (contDiff_norm_sq_complex hφ₁))
          (contDiff_const.mul (contDiff_norm_sq_complex hφ₂)) t,
        weightedRemainder_const_mul, weightedRemainder_const_mul]
      have h14 : ‖(1 / 4 : ℂ)‖ ≤ 1 := by norm_num
      have hn14 : ‖-(1 / 4 : ℂ)‖ ≤ 1 := by rw [norm_neg]; norm_num
      calc ‖(1 / 4 : ℂ) * weightedRemainder Ω D S c (fun y => ((‖φ₁ y‖ ^ 2 : ℝ) : ℂ)) t +
            -(1 / 4 : ℂ) * weightedRemainder Ω D S c (fun y => ((‖φ₂ y‖ ^ 2 : ℝ) : ℂ)) t‖
          ≤ ‖(1 / 4 : ℂ) * weightedRemainder Ω D S c (fun y => ((‖φ₁ y‖ ^ 2 : ℝ) : ℂ)) t‖ +
            ‖-(1 / 4 : ℂ) * weightedRemainder Ω D S c (fun y => ((‖φ₂ y‖ ^ 2 : ℝ) : ℂ)) t‖ := norm_add_le _ _
        _ = ‖(1 / 4 : ℂ)‖ * ‖weightedRemainder Ω D S c (fun y => ((‖φ₁ y‖ ^ 2 : ℝ) : ℂ)) t‖ +
            ‖-(1 / 4 : ℂ)‖ * ‖weightedRemainder Ω D S c (fun y => ((‖φ₂ y‖ ^ 2 : ℝ) : ℂ)) t‖ := by rw [norm_mul, norm_mul]
        _ ≤ 1 * ‖weightedRemainder Ω D S c (fun y => ((‖φ₁ y‖ ^ 2 : ℝ) : ℂ)) t‖ +
            1 * ‖weightedRemainder Ω D S c (fun y => ((‖φ₂ y‖ ^ 2 : ℝ) : ℂ)) t‖ :=
            add_le_add (mul_le_mul_of_nonneg_right h14 (norm_nonneg _)) (mul_le_mul_of_nonneg_right hn14 (norm_nonneg _))
        _ = _ := by ring
    exact infimumBound_of_le_sum hb₁ hb₂ (Eventually.of_forall hle)
  have hre_cd : ContDiff ℝ ∞ (fun y => (ψ y).re) := Complex.reCLM.contDiff.comp hψ
  have him_cd : ContDiff ℝ ∞ (fun y => (ψ y).im) := Complex.imCLM.contDiff.comp hψ
  have h1 := hreal (fun y => (ψ y).re) hre_cd
  have h2 := hreal (fun y => (ψ y).im) him_cd
  have hψ_split : ψ = fun y => ((ψ y).re : ℂ) + Complex.I * ((ψ y).im : ℂ) := by
    ext y; exact (Complex.re_add_im (ψ y)).symm.trans (by ring)
  refine infimumBound_of_le_sum h1 h2 (Eventually.of_forall fun t => ?_)
  rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
  conv_lhs => rw [hψ_split]
  have hre_c : ContDiff ℝ ∞ (fun y : V (n + 1) => ((ψ y).re : ℂ)) := Complex.ofRealCLM.contDiff.comp hre_cd
  have him_c : ContDiff ℝ ∞ (fun y : V (n + 1) => Complex.I * ((ψ y).im : ℂ)) :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp him_cd)
  rw [weightedRemainder_add Ω D S c hΩ hS hre_c him_c t, weightedRemainder_const_mul]
  calc ‖weightedRemainder Ω D S c (fun y => ((ψ y).re : ℂ)) t +
        Complex.I * weightedRemainder Ω D S c (fun y => ((ψ y).im : ℂ)) t‖
      ≤ ‖weightedRemainder Ω D S c (fun y => ((ψ y).re : ℂ)) t‖ +
        ‖Complex.I * weightedRemainder Ω D S c (fun y => ((ψ y).im : ℂ)) t‖ := norm_add_le _ _
    _ = ‖weightedRemainder Ω D S c (fun y => ((ψ y).re : ℂ)) t‖ +
        ‖weightedRemainder Ω D S c (fun y => ((ψ y).im : ℂ)) t‖ := by rw [norm_mul, Complex.norm_I, one_mul]

/-- Dimension-polymorphic interface for `WeightedPacketComparison` across all `d ≥ 2`. -/
def AllWeightedPacketComparison : Prop :=
  ∀ (d : ℕ) (Ω : Set (V d)) (hΩ : Domain Ω) (D : Set (V d)) (hD : Partition Ω D)
    (S : Spectrum d) (hS : BasisFor Ω D 0 S) (φ : Func d) (hφ : ContDiff ℝ ∞ φ)
    (β : ℝ), 0 < β → β < 1 / 2 → WeightedPacketComparison hΩ hD hS φ hφ β

/-- **Dimension-Polymorphic Full Weighted `Theorem C` (`σ = 0`)**:
Derives `InfimumBound d (fun t => ‖weightedRemainder Ω D S c ψ t‖) (dynamicCost Ω β)`
for EVERY `d ≥ 2`, `Domain Ω`, `Partition Ω D`, `BasisFor Ω D 0 S`, smooth complex `ψ : Func d`,
`0 < β < 1/2`, and BOTH cutoffs `c : Cut` from `ShortTimePuncturedWaveDecay` + `AllWeightedPacketComparison`! -/
theorem weighted_theoremC_all {Ω D : Set (V d)} (hΩ : Domain Ω) (hD : Partition Ω D)
    {S : Spectrum d} (hS : BasisFor Ω D 0 S) {ψ : Func d} (hψ : ContDiff ℝ ∞ ψ)
    {β : ℝ} (hβ : 0 < β) (hβ' : β < 1 / 2)
    (hpunc : ShortTimePuncturedWaveDecay) (hpack : AllWeightedPacketComparison) (c : Cut) :
    InfimumBound d (fun t => ‖weightedRemainder Ω D S c ψ t‖) (dynamicCost Ω β) := by
  cases d with
  | zero => exact absurd hΩ.1 (by omega)
  | succ n =>
    exact weighted_theoremC_complex hΩ hD hS hψ hβ hpunc
      (fun φ hφ => hpack (n + 1) Ω hΩ D hD S hS φ hφ β hβ hβ') c

end Weyl.ShortTime
