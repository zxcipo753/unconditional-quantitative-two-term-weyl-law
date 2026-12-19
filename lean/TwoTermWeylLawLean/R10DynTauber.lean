module

public import TwoTermWeylLawLean.R10DynFree
public import TwoTermWeylLawLean.AuxBridge.TauberianStep
public import TwoTermWeylLawLean.AuxBridge.HigherOrderAndHodge
public import TwoTermWeylLawLean.Upgrade58.CountGrowth
public import TwoTermWeylLawLean.PolarVolume
public import TwoTermWeylLawLean.ClosedObservation
public import TwoTermWeylLawLean.R7ReflectedGrid
public import TwoTermWeylLawLean.R5Adaptive

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric BigOperators
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate RealInnerProductSpace Pointwise

namespace Weyl.Dyn

open Dirichlet Boundary Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d}

/-! ## Section 1: Phase-space volumes and coherent-state packet weight bounds -/

/-- Exact total surface measure of the unit sphere under `directions d = volume.toSphere`:
`(directions d).real univ = d * omega d`. -/
theorem directions_real_univ (d : ℕ) :
    (directions d).real (univ : Set (Dir d)) = (d : ℝ) * omega d := by
  cases d with
  | zero =>
    have hempty : (univ : Set (Dir 0)) = ∅ := by
      ext v
      simp only [mem_univ, mem_empty_iff_false, iff_false]
      have hv1 : ‖v.val‖ = 1 := by simp
      have hv0 : v.val = 0 := Subsingleton.elim v.val 0
      rw [hv0, norm_zero] at hv1
      norm_num at hv1
    rw [hempty, measureReal_empty]
    simp
  | succ n =>
    have hto := Measure.toSphere_apply' (volume : Measure (V (n + 1))) MeasurableSet.univ
    have hcone : (Ioo (0 : ℝ) 1) • (Subtype.val '' (univ : Set (Dir (n + 1)))) =
        ball (0 : V (n + 1)) 1 \ {0} := by
      ext x
      simp only [Set.mem_smul, mem_Ioo, mem_image, mem_univ, true_and, Set.mem_sdiff,
        mem_ball_zero_iff, mem_singleton_iff]
      constructor
      · rintro ⟨r, ⟨hr0, hr1⟩, y, ⟨v, rfl⟩, rfl⟩
        have hv1 : ‖v.val‖ = 1 := by simp
        rw [norm_smul, Real.norm_of_nonneg hr0.le, hv1, mul_one]
        refine ⟨hr1, fun h0 => ?_⟩
        have hnr : r = 0 := by
          have := congrArg norm h0
          rw [norm_smul, Real.norm_of_nonneg hr0.le, hv1, mul_one, norm_zero] at this
          exact this
        linarith
      · rintro ⟨hx1, hx0⟩
        have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        refine ⟨‖x‖, ⟨hpos, hx1⟩, ‖x‖⁻¹ • x, ⟨⟨‖x‖⁻¹ • x, ?_⟩, rfl⟩, ?_⟩
        · simp [norm_smul, inv_mul_cancel₀ hpos.ne']
        · rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    rw [Measure.real, directions, hto, hcone]
    have hfin : Module.finrank ℝ (V (n + 1)) = n + 1 := finrank_euclideanSpace_fin
    rw [hfin]
    have hnull : volume ({0} : Set (V (n + 1))) = 0 := measure_singleton 0
    have hdiff : volume (ball (0 : V (n + 1)) 1 \ {0}) = volume (ball (0 : V (n + 1)) 1) :=
      measure_sdiff_null hnull
    rw [hdiff, ENNReal.toReal_mul, ENNReal.toReal_natCast]
    exact congrArg (((n + 1 : ℕ) : ℝ) * ·)
      (AuxBridge.HigherOrderAndHodge.volume_unit_ball_eq_omega (n + 1))

/-- Exact Liouville volume `(liouville Ω).real univ = d * omega d * vol Ω`. -/
theorem liouville_real_univ (Ω : Set (V d)) :
    (liouville Ω).real (univ : Set (State d)) = (d : ℝ) * omega d * vol Ω := by
  have : IsFiniteMeasure (directions d) := by unfold directions; infer_instance
  rw [Measure.real, liouville, ← univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul]
  have hdx : (dx Ω univ).toReal = vol Ω := by
    rw [vol, Measure.real, dx, Measure.restrict_apply_univ]
  rw [hdx, ← Measure.real, directions_real_univ]
  ring

/-- Exact Section 13.3 phase-space leading-term cancellation identity:
`(2π)^(-d) * (1/2) * (d * omega d * vol Ω) = (d / 2) * a d * vol Ω`. -/
theorem phase_factor_eq (d : ℕ) (Ω : Set (V d)) :
    (2 * Real.pi) ^ (-(d : ℝ)) * ((1 / 2 : ℝ) * ((d : ℝ) * omega d * vol Ω)) =
      ((d : ℝ) / 2) * a d * vol Ω := by
  unfold a
  rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * Real.pi), Real.rpow_natCast]
  ring

/-- Every restricted Gaussian coherent state has `L²(Ω)` norm at most `1`. -/
theorem packetLp_norm_le_one (hΩ : Domain Ω) {h : ℝ} (hh : 0 < h) (x p : V d) :
    ‖packetLp hΩ h x p‖ ≤ 1 := by
  have hsq : ‖packetLp hΩ h x p‖ ^ 2 ≤ 1 := by
    have hnorm : ‖packetLp hΩ h x p‖ ^ 2 = ∫ y in Ω, ‖packet h x p y‖ ^ 2 := by
      have h1 : ‖packetLp hΩ h x p‖ ^ 2 = (inner ℂ (packetLp hΩ h x p) (packetLp hΩ h x p)).re := by
        rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
          Complex.ofReal_re]
      rw [h1, inner_pair, pair_congr (packetLp_ae hΩ h x p) (packetLp_ae hΩ h x p)]
      unfold pair dx
      have hint : Integrable (fun y => packet h x p y * conj (packet h x p y)) (volume.restrict Ω) :=
        (packet_memLp hΩ h x p).integrable_mul (packet_memLp hΩ h x p).star
      rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [Complex.reCLM_apply, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hnorm]
    have hpt : ∀ y : V d, ‖packet h x p y‖ ^ 2 =
        (Real.sqrt h) ^ (-(d : ℝ)) * gauss ((Real.sqrt h)⁻¹ • (y - x)) ^ 2 := by
      intro y
      unfold packet
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        show Complex.I * ((inner ℝ p (y - x) / h : ℝ) : ℂ) =
          ((inner ℝ p (y - x) / h : ℝ) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, mul_one,
        Real.norm_of_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg h) _),
        Real.norm_of_nonneg (gauss_pos _).le, mul_pow,
        ← Real.rpow_natCast (Real.sqrt h ^ _), ← Real.rpow_mul (Real.sqrt_nonneg h)]
      congr 1
      ring_nf
    simp_rw [hpt]
    have hδ : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
    have hint_all : Integrable (fun y : V d =>
        (Real.sqrt h) ^ (-(d : ℝ)) * gauss ((Real.sqrt h)⁻¹ • (y - x)) ^ 2) := by
      have hsub : Integrable (fun z : V d => gauss ((Real.sqrt h)⁻¹ • z) ^ 2) :=
        (integrable_gauss_sq d).comp_smul (inv_ne_zero hδ.ne')
      exact (hsub.comp_sub_right x).const_mul _
    calc
      (∫ y in Ω, (Real.sqrt h) ^ (-(d : ℝ)) * gauss ((Real.sqrt h)⁻¹ • (y - x)) ^ 2)
          ≤ ∫ y : V d, (Real.sqrt h) ^ (-(d : ℝ)) * gauss ((Real.sqrt h)⁻¹ • (y - x)) ^ 2 :=
            setIntegral_le_integral hint_all (Eventually.of_forall fun _ => by positivity)
      _ = (Real.sqrt h) ^ (-(d : ℝ)) * ∫ y : V d, gauss ((Real.sqrt h)⁻¹ • (y - x)) ^ 2 :=
            integral_const_mul _ _
      _ = (Real.sqrt h) ^ (-(d : ℝ)) * (Real.sqrt h) ^ d := by
            have hshift : (∫ y : V d, gauss ((Real.sqrt h)⁻¹ • (y - x)) ^ 2) =
                ∫ y : V d, gauss ((Real.sqrt h)⁻¹ • (x - y)) ^ 2 := by
              have h1 := integral_sub_right_eq_self (μ := volume) (fun z : V d => gauss ((Real.sqrt h)⁻¹ • z) ^ 2) x
              have h2 := integral_sub_left_eq_self (fun z : V d => gauss ((Real.sqrt h)⁻¹ • z) ^ 2) volume x
              exact h1.trans h2.symm
            rw [hshift, integral_gauss_shift hδ x]
      _ = 1 := by
            rw [← Real.rpow_natCast (Real.sqrt h), ← Real.rpow_add hδ, neg_add_cancel, Real.rpow_zero]
  nlinarith [norm_nonneg (packetLp hΩ h x p)]

/-- Symmetry of `‖pair Ω f g‖`: `‖pair Ω f g‖ = ‖pair Ω g f‖`. -/
theorem norm_pair_symm (Ω : Set (V d)) (f g : Func d) :
    ‖pair Ω f g‖ = ‖pair Ω g f‖ := by
  have hconj : pair Ω g f = conj (pair Ω f g) := by
    unfold pair
    rw [← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [mul_comm]
  rw [hconj, Complex.norm_conj]

/-- Squared spectral coefficient equals the squared pairing in `packetWeight`. -/
theorem norm_coeff_packetLp_sq (hΩ : Domain Ω) (hS : BasisFor Ω D σ S) (h : ℝ)
    (x p : V d) (j : ℕ) :
    ‖coeff hS (packetLp hΩ h x p) j‖ ^ 2 = ‖pair Ω (S.φ j).f (packet h x p)‖ ^ 2 := by
  rw [coeff_eq_pair, pair_congr (packetLp_ae hΩ h x p) EventuallyEq.rfl, norm_pair_symm]

/-- Continuous dependence of `pair Ω (S.φ j).f (packet h z.1 (ρ • z.2.val))` on `(z, ρ)`. -/
private theorem continuous_pair_packet (hΩ : Domain Ω) (hS : BasisFor Ω D σ S)
    (h : ℝ) (j : ℕ) :
    Continuous (fun q : State d × ℝ => pair Ω (S.φ j).f (packet h q.1.1 (q.2 • q.1.2.val))) := by
  let u : Space Ω := modeVec hS j
  have heq : (fun q : State d × ℝ => pair Ω (S.φ j).f (packet h q.1.1 (q.2 • q.1.2.val))) =
      fun q => pair Ω u (packet h q.1.1 (q.2 • q.1.2.val)) :=
    funext fun q => (pair_congr (modeVec_ae hS j) EventuallyEq.rfl).symm
  rw [heq]
  refine continuous_of_dominated
    (bound := fun y => ‖u y‖ * (Real.sqrt h ^ (-(d : ℝ) / 2) * Real.pi ^ (-(d : ℝ) / 4)))
    ?_ ?_ ?_ ?_
  · intro q
    exact ((Lp.stronglyMeasurable u).mul
      (Complex.continuous_conj.comp
        (packet_contDiff h q.1.1 (q.2 • q.1.2.val)).continuous).stronglyMeasurable).aestronglyMeasurable
  · intro q
    refine Eventually.of_forall fun y => ?_
    unfold packet gauss
    rw [norm_mul, map_mul, map_mul, norm_mul, norm_mul, Complex.norm_conj,
      Complex.norm_conj, Complex.norm_conj,
      show Complex.I * ((inner ℝ (q.2 • q.1.2.val) (y - q.1.1) / h : ℝ) : ℂ) =
        ((inner ℝ (q.2 • q.1.2.val) (y - q.1.1) / h : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg h) _),
      Real.norm_of_nonneg (by positivity)]
    have hexp : Real.exp (-‖(Real.sqrt h)⁻¹ • (y - q.1.1)‖ ^ 2 / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ‖(Real.sqrt h)⁻¹ • (y - q.1.1)‖])
    have h1 : Real.pi ^ (-(d : ℝ) / 4) * Real.exp (-‖(Real.sqrt h)⁻¹ • (y - q.1.1)‖ ^ 2 / 2) ≤
        Real.pi ^ (-(d : ℝ) / 4) := by
      simpa using mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg Real.pi_pos.le _)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (Real.sqrt_nonneg h) _)) (norm_nonneg _)
  · have := finite_dx hΩ.2.2.2.1
    exact ((Lp.memLp u).integrable (by norm_num)).norm.mul_const _
  · refine Eventually.of_forall fun y => ?_
    unfold packet gauss
    have hdir : Continuous (fun q : State d × ℝ => q.2 • q.1.2.val) := by fun_prop
    have hin : Continuous (fun q : State d × ℝ => inner ℝ (q.2 • q.1.2.val) (y - q.1.1) / h) :=
      (hdir.inner (by fun_prop)).div_const h
    have hg : Continuous (fun q : State d × ℝ =>
        Real.pi ^ (-(d : ℝ) / 4) * Real.exp (-‖(Real.sqrt h)⁻¹ • (y - q.1.1)‖ ^ 2 / 2)) := by
      fun_prop
    exact continuous_const.mul
      (Complex.continuous_conj.comp
        ((continuous_const.mul ((continuous_const.mul
          (Complex.continuous_ofReal.comp hin)).cexp)).mul
          (Complex.continuous_ofReal.comp hg)))

/-- Measurability of `z ↦ packetWeight Ω h S thetaCut z j`. -/
theorem measurable_packetWeight_thetaCut (hΩ : Domain Ω) (hS : BasisFor Ω D σ S)
    (h : ℝ) (j : ℕ) :
    Measurable (fun z : State d => packetWeight Ω h S thetaCut z j) := by
  unfold packetWeight
  refine StronglyMeasurable.measurable ?_
  refine StronglyMeasurable.integral_prod_right ?_
  have hm : Measurable (fun q : State d × ℝ =>
      thetaCut q.2 * q.2 ^ (d - 1) *
        ‖pair Ω (S.φ j).f (packet h q.1.1 (q.2 • q.1.2.val))‖ ^ 2) :=
    ((thetaCut_contDiff.continuous.measurable.comp measurable_snd).mul
      (measurable_snd.pow_const _)).mul
      ((continuous_pair_packet hΩ hS h j).norm.pow 2).measurable
  exact hm.stronglyMeasurable

/-- Summability and uniform upper bound `≤ 2^(d - 1)` for `packetWeight Ω h S thetaCut z`. -/
theorem summable_packetWeight_thetaCut (hΩ : Domain Ω) (hS : BasisFor Ω D σ S)
    {h : ℝ} (hh : 0 < h) (z : State d) :
    Summable (packetWeight Ω h S thetaCut z) ∧
      (∑' j, packetWeight Ω h S thetaCut z j) ≤ 2 ^ (d - 1) := by
  have hterm_nonneg : ∀ (j : ℕ) (ρ : ℝ), 0 < ρ →
      0 ≤ thetaCut ρ * ρ ^ (d - 1) * ‖pair Ω (S.φ j).f (packet h z.1 (ρ • z.2.val))‖ ^ 2 :=
    fun j ρ hρ => mul_nonneg (mul_nonneg (thetaCut_nonneg ρ) (pow_nonneg hρ.le _)) (sq_nonneg _)
  have hcont_j : ∀ j : ℕ, Continuous (fun ρ : ℝ =>
      thetaCut ρ * ρ ^ (d - 1) * ‖pair Ω (S.φ j).f (packet h z.1 (ρ • z.2.val))‖ ^ 2) := fun j =>
    (thetaCut_contDiff.continuous.mul (continuous_id.pow _)).mul
      (((continuous_pair_packet hΩ hS h j).comp (continuous_const.prodMk continuous_id)).norm.pow 2)
  have hint_j : ∀ j : ℕ, IntegrableOn (fun ρ : ℝ =>
      thetaCut ρ * ρ ^ (d - 1) * ‖pair Ω (S.φ j).f (packet h z.1 (ρ • z.2.val))‖ ^ 2)
      (Ioi (0 : ℝ)) volume := fun j => by
    have hcs : HasCompactSupport (fun ρ : ℝ =>
        thetaCut ρ * ρ ^ (d - 1) * ‖pair Ω (S.φ j).f (packet h z.1 (ρ • z.2.val))‖ ^ 2) :=
      (thetaCut_hasCompactSupport.mul_right).mul_right
    exact ((hcont_j j).integrable_of_hasCompactSupport hcs).integrableOn
  have htsum_pt : ∀ ρ : ℝ, 0 < ρ →
      (∑' j, ENNReal.ofReal (thetaCut ρ * ρ ^ (d - 1) *
        ‖pair Ω (S.φ j).f (packet h z.1 (ρ • z.2.val))‖ ^ 2)) ≤
      ENNReal.ofReal ((Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => (2 ^ (d - 1) : ℝ)) ρ) := by
    intro ρ hρ
    have hpars : Summable (fun j => ‖pair Ω (S.φ j).f (packet h z.1 (ρ • z.2.val))‖ ^ 2) ∧
        (∑' j, ‖pair Ω (S.φ j).f (packet h z.1 (ρ • z.2.val))‖ ^ 2) ≤ 1 := by
      have heq : (fun j => ‖pair Ω (S.φ j).f (packet h z.1 (ρ • z.2.val))‖ ^ 2) =
          fun j => ‖coeff hS (packetLp hΩ h z.1 (ρ • z.2.val)) j‖ ^ 2 :=
        funext fun j => (norm_coeff_packetLp_sq hΩ hS h z.1 (ρ • z.2.val) j).symm
      rw [heq]
      refine ⟨summable_coeff_sq hS _, ?_⟩
      rw [tsum_coeff_sq hS]
      have hle1 := packetLp_norm_le_one hΩ hh z.1 (ρ • z.2.val)
      nlinarith [norm_nonneg (packetLp hΩ h z.1 (ρ • z.2.val))]
    have hsumm_c : Summable (fun j =>
        thetaCut ρ * ρ ^ (d - 1) * ‖pair Ω (S.φ j).f (packet h z.1 (ρ • z.2.val))‖ ^ 2) :=
      hpars.1.mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => hterm_nonneg j ρ hρ) hsumm_c, tsum_mul_left]
    apply ENNReal.ofReal_le_ofReal
    by_cases hmem : ρ ∈ Icc (1 / 2 : ℝ) (3 / 2)
    · rw [indicator_of_mem hmem]
      have h1 : thetaCut ρ * ρ ^ (d - 1) ≤ 2 ^ (d - 1) := by
        have := mul_le_mul (thetaCut_le_one ρ)
          (pow_le_pow_left₀ (by linarith [hmem.1]) (by linarith [hmem.2] : ρ ≤ 2) (d - 1))
          (pow_nonneg (by linarith [hmem.1]) _) zero_le_one
        linarith
      exact (mul_le_mul_of_nonneg_left hpars.2 (mul_nonneg (thetaCut_nonneg ρ) (pow_nonneg hρ.le _))).trans
        (by linarith)
    · rw [indicator_of_notMem hmem,
        thetaCut_eq_zero_of_notMem_Ioo (fun hm => hmem ⟨hm.1.le, hm.2.le⟩), zero_mul, zero_mul]
  have hlint_sum : (∑' j, ENNReal.ofReal (packetWeight Ω h S thetaCut z j)) ≤
      ENNReal.ofReal (2 ^ (d - 1)) := by
    have hpw_eq : ∀ j, ENNReal.ofReal (packetWeight Ω h S thetaCut z j) =
        ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (thetaCut ρ * ρ ^ (d - 1) *
          ‖pair Ω (S.φ j).f (packet h z.1 (ρ • z.2.val))‖ ^ 2) := fun j =>
      ofReal_integral_eq_lintegral_ofReal (hint_j j)
        ((ae_restrict_mem measurableSet_Ioi).mono fun ρ hρ => hterm_nonneg j ρ hρ)
    simp_rw [hpw_eq]
    rw [← lintegral_tsum fun j => (hcont_j j).measurable.ennreal_ofReal.aemeasurable]
    calc
      (∫⁻ ρ in Ioi (0 : ℝ), ∑' j, ENNReal.ofReal (thetaCut ρ * ρ ^ (d - 1) *
          ‖pair Ω (S.φ j).f (packet h z.1 (ρ • z.2.val))‖ ^ 2))
          ≤ ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal
              ((Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => (2 ^ (d - 1) : ℝ)) ρ) :=
            setLIntegral_mono_ae' measurableSet_Ioi
              (Eventually.of_forall fun ρ hρ => htsum_pt ρ hρ)
      _ ≤ ∫⁻ ρ : ℝ, ENNReal.ofReal
            ((Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => (2 ^ (d - 1) : ℝ)) ρ) :=
            setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (∫ ρ : ℝ,
            (Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => (2 ^ (d - 1) : ℝ)) ρ) :=
            (ofReal_integral_eq_lintegral_ofReal
              ((integrableOn_const (C := (2 ^ (d - 1) : ℝ))
                (by simp : volume (Icc (1 / 2 : ℝ) (3 / 2)) ≠ ⊤)).integrable_indicator measurableSet_Icc)
              (Eventually.of_forall fun ρ => indicator_nonneg (fun _ _ => by positivity) ρ)).symm
      _ = ENNReal.ofReal (2 ^ (d - 1)) := by
            rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc_of_le (by norm_num)]
            norm_num
  have hpw_nonneg : ∀ j, 0 ≤ packetWeight Ω h S thetaCut z j := fun j =>
    setIntegral_nonneg measurableSet_Ioi fun ρ hρ => hterm_nonneg j ρ hρ
  have hne_top : (∑' j, ENNReal.ofReal (packetWeight Ω h S thetaCut z j)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlint_sum
  have hsumm : Summable (packetWeight Ω h S thetaCut z) :=
    ENNReal.summable_toReal hne_top |>.congr fun j => ENNReal.toReal_ofReal (hpw_nonneg j)
  refine ⟨hsumm, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg hpw_nonneg hsumm] at hlint_sum
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint_sum

theorem packetWeight_thetaCut_le (hΩ : Domain Ω) (hS : BasisFor Ω D σ S)
    {h : ℝ} (hh : 0 < h) (z : State d) (j : ℕ) :
    0 ≤ packetWeight Ω h S thetaCut z j ∧ packetWeight Ω h S thetaCut z j ≤ 2 ^ (d - 1) := by
  obtain ⟨hsumm, hsum_le⟩ := summable_packetWeight_thetaCut hΩ hS hh z
  have hnn : ∀ i, 0 ≤ packetWeight Ω h S thetaCut z i := fun i =>
    setIntegral_nonneg measurableSet_Ioi fun ρ hρ =>
      mul_nonneg (mul_nonneg (thetaCut_nonneg ρ) (pow_nonneg hρ.le _)) (sq_nonneg _)
  exact ⟨hnn j, (hsumm.le_tsum j fun i _ => hnn i).trans hsum_le⟩

/-! ## Section 2: Eigenvalue nonnegativity, global polynomial growth & universal Tauberian lemma -/

/-- Every pure Dirichlet or Neumann eigenvalue is nonnegative. -/
theorem eigenvalue_nonneg {w : Wall} (hS : BasisFor Ω (w.D Ω) 0 S) (j : ℕ) :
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

/-- Global polynomial eigenvalue counting bound `count S.μ .closed 1 r ≤ B * (1 + r)^d`
for all `r ≥ 0` and any pure Dirichlet or Neumann eigenbasis `S`. -/
theorem count_growth_global (hΩ : Domain Ω) (w : Wall) (hS : BasisFor Ω (w.D Ω) 0 S) :
    ∃ B : ℝ, 0 < B ∧ ∀ r : ℝ, 0 ≤ r → count S.μ .closed 1 r ≤ B * (1 + r) ^ d := by
  have hD_meas : MeasurableSet (w.D Ω) := by
    cases w
    · exact isClosed_frontier.measurableSet
    · exact MeasurableSet.empty
  have hreal : Realization Ω (w.D Ω) (constantOp Ω 0) S := by
    refine (multiplier_iff hD_meas (σ := 0) ?_).mpr hS
    intro x
    have h0 : constantOp Ω (0 : ℝ) x = 0 := by
      unfold constantOp
      simp
    rw [h0]
    exact (Lp.coeFn_zero _ _ _).trans (Eventually.of_forall fun _ => by simp)
  obtain ⟨B₀, hB₀, hev⟩ := count_growth hΩ hD_meas (constantOp_symm Ω 0) hreal
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hev
  let R₁ : ℝ := max R₀ 1
  let B : ℝ := B₀ + count S.μ .closed 1 R₁ + 1
  have hB : 0 < B := by
    have hc0 : 0 ≤ count S.μ .closed 1 R₁ := Nat.cast_nonneg _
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
      have ht := hS.2.2.2
      obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (eventually_gt_atTop (R₁ ^ 2)))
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

/-- Helper: finite sublevel sets `{j | μ j ≤ M}` whenever `Tendsto μ atTop atTop`. -/
private theorem finite_sublevel_of_tendsto {μ : ℕ → ℝ} (ht : Tendsto μ atTop atTop) (M : ℝ) :
    ({j : ℕ | μ j ≤ M} : Set ℕ).Finite := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (eventually_gt_atTop M))
  exact (Set.finite_lt_nat N).subset fun j hj => by
    by_contra hge
    have hgt := hN j (Nat.le_of_not_lt hge)
    exact not_lt_of_ge hj hgt

/-- Helper: every finite set of naturals is covered by `{h μ_j ≤ R0}` together with
finitely many base-4 shells `{4^k R0 < h μ_j ≤ 4^(k+1) R0}`. -/
private theorem finset_cover_base4 {μ : ℕ → ℝ} {h R0 : ℝ} (hR0 : 0 < R0) (F : Finset ℕ) :
    ∃ K : ℕ, ∀ j ∈ F, h * μ j ≤ R0 ∨
      ∃ k ∈ Finset.range (K + 1), (4 : ℝ) ^ k * R0 < h * μ j ∧ h * μ j ≤ 4 ^ (k + 1) * R0 := by
  have hex : ∀ j ∈ F, ∃ k : ℕ, h * μ j ≤ 4 ^ (k + 1) * R0 := by
    intro j _
    obtain ⟨k, hk⟩ := exists_nat_gt (h * μ j / R0)
    refine ⟨k, ?_⟩
    have hpow : (k : ℝ) ≤ 4 ^ (k + 1) := by
      have h1 : k ≤ 4 ^ (k + 1) := by
        calc k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
          _ ≤ 4 ^ k := Nat.pow_le_pow_left (by omega) k
          _ ≤ 4 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ k)
      exact_mod_cast h1
    have hlt : h * μ j / R0 < 4 ^ (k + 1) := hk.trans_le hpow
    exact ((div_lt_iff₀ hR0).mp hlt).le
  classical
  let K : ℕ := F.sup fun j => if hj : j ∈ F then Nat.find (hex j hj) else 0
  refine ⟨K, fun j hj => ?_⟩
  by_cases hle0 : h * μ j ≤ R0
  · exact Or.inl hle0
  · push Not at hle0
    right
    let k0 : ℕ := Nat.find (hex j hj)
    have hk0_spec : h * μ j ≤ 4 ^ (k0 + 1) * R0 := Nat.find_spec (hex j hj)
    have hk0_le : k0 ≤ K := by
      have h1 := Finset.le_sup (f := fun j => if hj : j ∈ F then Nat.find (hex j hj) else 0) hj
      simpa [hj, k0] using h1
    have hk0_lo : (4 : ℝ) ^ k0 * R0 < h * μ j := by
      cases hk : k0 with
      | zero => simpa using hle0
      | succ m =>
        have hmin : ¬ (h * μ j ≤ 4 ^ (m + 1) * R0) :=
          Nat.find_min (hex j hj) (show m < k0 by omega)
        push Not at hmin
        exact hmin
    exact ⟨k0, Finset.mem_range.mpr (by omega), hk0_lo, hk0_spec⟩

/-- Helper: finite geometric sum `∑ k ∈ range n, (1/2)^k ≤ 2`. -/
private theorem sum_half_pow_le_two (n : ℕ) :
    (∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k) ≤ 2 := by
  rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
  have hdiv : ((1 / 2 : ℝ) ^ n - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ n) := by ring
  rw [hdiv]
  linarith

/-- Summability and explicit outside-band tail bound for `w j / (1 + T * |u - h * μ j|)^(d + 2)`
under polynomial eigenvalue growth `count μ .closed 1 r ≤ B * (1 + r)^d`. -/
theorem summable_and_tail_of_growth (d : ℕ) (_hd : 2 ≤ d) :
    ∃ C_tail : ℝ, 0 < C_tail ∧
      ∀ {μ w : ℕ → ℝ} {B Wmax T h : ℝ},
        0 < B → 0 ≤ Wmax → 0 < T → 0 < h → h ≤ 1 →
        Tendsto μ atTop atTop →
        (∀ r : ℝ, 0 ≤ r → count μ .closed 1 r ≤ B * (1 + r) ^ d) →
        (∀ j, 0 ≤ w j ∧ w j ≤ Wmax) →
        (∀ u : ℝ, 0 ≤ u → Summable (fun j => w j / (1 + T * |u - h * μ j|) ^ (d + 2))) ∧
        (∑' j : ℕ, if 1 / (8 * h) < |1 / h - h * μ j| then
            w j / (1 + T * |1 / h - h * μ j|) ^ (d + 2) else 0) ≤
          C_tail * B * Wmax * h ^ 2 / T ^ (d + 2) := by
  let C_tail : ℝ := 3 ^ d * 8 ^ (d + 2) + 2 * 5 ^ d + 1
  refine ⟨C_tail, by positivity, fun {μ w B Wmax T h} hB hW hT hh hh1 hμ_tend hgrowth hw => ?_⟩
  -- Core base-4 shell bound valid for any u ≥ 0 and R0 ≥ max (2 * u) (2 / h)
  have hcore : ∀ (u R0 : ℝ), 0 ≤ u → 2 * u ≤ R0 → 2 / h ≤ R0 →
      let fin0 : Finset ℕ := (finite_sublevel_of_tendsto hμ_tend (R0 / h)).toFinset
      let Ku : ℝ := B * Wmax * (1 + 2 * Real.sqrt (R0 / h)) ^ d / (T * (R0 / 2)) ^ (d + 2)
      ∀ (f : ℕ → ℝ), (∀ j, 0 ≤ f j ∧ f j ≤ w j / (1 + T * |u - h * μ j|) ^ (d + 2)) →
        Summable f ∧ (∑' j, f j) ≤ (∑ j ∈ fin0, f j) + 2 * Ku := by
    intro u R0 hu h2u h2h fin0 Ku f hf
    have hR0_pos : 0 < R0 := lt_of_lt_of_le (by positivity) h2h
    let shell (k : ℕ) : Set ℕ := {j : ℕ | (4 : ℝ) ^ k * R0 < h * μ j ∧ h * μ j ≤ 4 ^ (k + 1) * R0}
    have hshell_fin : ∀ k : ℕ, (shell k).Finite := fun k =>
      (finite_sublevel_of_tendsto hμ_tend (4 ^ (k + 1) * R0 / h)).subset fun j hj => by
        change μ j ≤ 4 ^ (k + 1) * R0 / h
        exact (le_div_iff₀' hh).mpr hj.2
    have hshell_card : ∀ k : ℕ, ((hshell_fin k).toFinset.card : ℝ) ≤
        B * (1 + 2 ^ (k + 1) * Real.sqrt (R0 / h)) ^ d := fun k => by
      let rk : ℝ := 2 ^ (k + 1) * Real.sqrt (R0 / h)
      have hrk0 : 0 ≤ rk := by positivity
      have hrk_sq : rk ^ 2 = 4 ^ (k + 1) * R0 / h := by
        dsimp only [rk]
        rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm (k + 1) 2, pow_mul]
        norm_num
        ring
      have hsub : shell k ⊆ {j : ℕ | μ j ^ 1 ≤ rk ^ (2 * 1)} := fun j hj => by
        simp only [mem_ofPred_eq, pow_one, mul_one, hrk_sq]
        exact (le_div_iff₀' hh).mpr hj.2
      have hfin_rk := finite_sublevel_of_tendsto hμ_tend (rk ^ 2)
      have hcard : ((hshell_fin k).toFinset.card : ℝ) ≤ count μ .closed 1 rk := by
        rw [← Set.ncard_eq_toFinset_card _ (hshell_fin k)]
        unfold count Cut.test
        exact_mod_cast Set.ncard_le_ncard hsub (by simpa using hfin_rk)
      exact hcard.trans (hgrowth rk hrk0)
    have hshell_sum : ∀ k : ℕ,
        (∑ j ∈ (hshell_fin k).toFinset, f j) ≤ Ku * (1 / 2 : ℝ) ^ k := fun k => by
      have hpt : ∀ j ∈ (hshell_fin k).toFinset,
          f j ≤ Wmax / (T * (4 ^ k * R0 / 2)) ^ (d + 2) := by
        intro j hj
        have hjm : j ∈ shell k := (Set.Finite.mem_toFinset _).mp hj
        have hge : 4 ^ k * R0 / 2 ≤ |u - h * μ j| := by
          have h4k : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
          have hlt : u < h * μ j := by nlinarith [hjm.1]
          rw [abs_of_neg (by linarith), neg_sub]
          nlinarith [hjm.1]
        have hden : (T * (4 ^ k * R0 / 2)) ^ (d + 2) ≤ (1 + T * |u - h * μ j|) ^ (d + 2) :=
          pow_le_pow_left₀ (by positivity) (by nlinarith) _
        exact (hf j).2.trans (div_le_div₀ hW (hw j).2 (by positivity) hden)
      have h1 : (∑ j ∈ (hshell_fin k).toFinset, f j) ≤
          B * (1 + 2 ^ (k + 1) * Real.sqrt (R0 / h)) ^ d * (Wmax / (T * (4 ^ k * R0 / 2)) ^ (d + 2)) :=
        (Finset.sum_le_sum hpt).trans (by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hshell_card k) (by positivity))
      have hpow1 : (1 + 2 ^ (k + 1) * Real.sqrt (R0 / h)) ^ d ≤
          (2 ^ k : ℝ) ^ d * (1 + 2 * Real.sqrt (R0 / h)) ^ d := by
        rw [← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ d
        have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
        rw [pow_succ']
        nlinarith [Real.sqrt_nonneg (R0 / h)]
      have hden_eq : (T * (4 ^ k * R0 / 2)) ^ (d + 2) =
          ((4 ^ k : ℝ) ^ (d + 2)) * (T * (R0 / 2)) ^ (d + 2) := by
        rw [← mul_pow]; congr 1; ring
      have hratio : (2 ^ k : ℝ) ^ d / (4 ^ k : ℝ) ^ (d + 2) ≤ (1 / 2 : ℝ) ^ k := by
        have h4 : ((4 ^ k : ℝ) ^ (d + 2)) = (2 : ℝ) ^ (2 * (k * (d + 2))) := by
          rw [← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
        rw [h4, ← pow_mul, one_div, inv_pow, div_le_iff₀ (by positivity), inv_mul_eq_div,
          le_div_iff₀ (by positivity), ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
      calc
        (∑ j ∈ (hshell_fin k).toFinset, f j)
            ≤ B * ((2 ^ k : ℝ) ^ d * (1 + 2 * Real.sqrt (R0 / h)) ^ d) *
                (Wmax / (((4 ^ k : ℝ) ^ (d + 2)) * (T * (R0 / 2)) ^ (d + 2))) := by
              refine h1.trans ?_
              rw [hden_eq]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow1 hB.le) (by positivity)
        _ = Ku * ((2 ^ k : ℝ) ^ d / (4 ^ k : ℝ) ^ (d + 2)) := by
              dsimp only [Ku]; ring
        _ ≤ Ku * (1 / 2 : ℝ) ^ k :=
              mul_le_mul_of_nonneg_left hratio (by positivity)
    have hfin_bound : ∀ F : Finset ℕ, (∑ j ∈ F, f j) ≤ (∑ j ∈ fin0, f j) + 2 * Ku := by
      intro F
      obtain ⟨K, hK⟩ := finset_cover_base4 (μ := μ) (h := h) hR0_pos F
      classical
      have hsub : F ⊆ fin0 ∪ (Finset.range (K + 1)).biUnion (fun k => (hshell_fin k).toFinset) := by
        intro j hj
        rw [Finset.mem_union, Finset.mem_biUnion]
        rcases hK j hj with hle0 | ⟨k, hk, hlo, hhi⟩
        · left
          exact (Set.Finite.mem_toFinset _).mpr ((le_div_iff₀' hh).mpr hle0)
        · right
          exact ⟨k, hk, (Set.Finite.mem_toFinset _).mpr ⟨hlo, hhi⟩⟩
      have hunion_le : ∀ A B : Finset ℕ, (∑ j ∈ A ∪ B, f j) ≤ (∑ j ∈ A, f j) + ∑ j ∈ B, f j := fun A B => by
        have h1 := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
        have h2 : 0 ≤ ∑ j ∈ A ∩ B, f j := Finset.sum_nonneg fun j _ => (hf j).1
        linarith
      have hbi_le : ∀ N : ℕ, (∑ j ∈ (Finset.range N).biUnion (fun k => (hshell_fin k).toFinset), f j) ≤
          ∑ k ∈ Finset.range N, ∑ j ∈ (hshell_fin k).toFinset, f j := by
        intro N
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.range_add_one, Finset.biUnion_insert, Finset.sum_insert Finset.notMem_range_self]
          exact (hunion_le _ _).trans (add_le_add le_rfl ih)
      calc
        (∑ j ∈ F, f j)
            ≤ ∑ j ∈ fin0 ∪ (Finset.range (K + 1)).biUnion (fun k => (hshell_fin k).toFinset), f j :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => (hf j).1
        _ ≤ (∑ j ∈ fin0, f j) +
              ∑ j ∈ (Finset.range (K + 1)).biUnion (fun k => (hshell_fin k).toFinset), f j :=
              hunion_le _ _
        _ ≤ (∑ j ∈ fin0, f j) + ∑ k ∈ Finset.range (K + 1), ∑ j ∈ (hshell_fin k).toFinset, f j :=
              add_le_add le_rfl (hbi_le (K + 1))
        _ ≤ (∑ j ∈ fin0, f j) + ∑ k ∈ Finset.range (K + 1), Ku * (1 / 2 : ℝ) ^ k :=
              add_le_add le_rfl (Finset.sum_le_sum fun k _ => hshell_sum k)
        _ = (∑ j ∈ fin0, f j) + Ku * ∑ k ∈ Finset.range (K + 1), (1 / 2 : ℝ) ^ k := by
              rw [← Finset.mul_sum]
        _ ≤ (∑ j ∈ fin0, f j) + Ku * 2 :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_half_pow_le_two (K + 1)) (show 0 ≤ Ku by positivity))
        _ = (∑ j ∈ fin0, f j) + 2 * Ku := by ring
    have hsumm : Summable f := summable_of_sum_le (fun j => (hf j).1) hfin_bound
    exact ⟨hsumm, hsumm.tsum_le_of_sum_le hfin_bound⟩
  constructor
  · intro u hu
    exact (hcore u (max (2 * u) (2 / h)) hu (le_max_left _ _) (le_max_right _ _)
      (fun j => w j / (1 + T * |u - h * μ j|) ^ (d + 2))
      (fun j => ⟨div_nonneg (hw j).1 (by positivity), le_rfl⟩)).1
  · -- Tail at u = 1 / h with R0 = 2 / h
    let f_out : ℕ → ℝ := fun j =>
      if 1 / (8 * h) < |1 / h - h * μ j| then w j / (1 + T * |1 / h - h * μ j|) ^ (d + 2) else 0
    have hf_out : ∀ j, 0 ≤ f_out j ∧ f_out j ≤ w j / (1 + T * |1 / h - h * μ j|) ^ (d + 2) := by
      intro j
      dsimp only [f_out]
      split_ifs
      · exact ⟨div_nonneg (hw j).1 (by positivity), le_rfl⟩
      · exact ⟨le_rfl, div_nonneg (hw j).1 (by positivity)⟩
    have hmain := (hcore (1 / h) (2 / h) (by positivity) (by ring_nf; rfl) le_rfl f_out hf_out).2
    -- Bound fin0 sum: fin0 = {μ j ≤ 2 / h^2} ⊆ {μ j ≤ (2 / h)^2}
    let fin0 : Finset ℕ := (finite_sublevel_of_tendsto hμ_tend ((2 / h) / h)).toFinset
    have hfin0_card : (fin0.card : ℝ) ≤ B * (3 / h) ^ d := by
      have hsub : {j : ℕ | μ j ≤ (2 / h) / h} ⊆ {j : ℕ | μ j ^ 1 ≤ (2 / h) ^ (2 * 1)} := by
        intro j hj
        simp only [mem_ofPred_eq, pow_one, mul_one] at hj ⊢
        have hle : (2 / h) / h ≤ (2 / h) ^ 2 := by
          rw [div_div, div_pow, ← sq h]
          exact div_le_div_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 2 ^ 2) (sq_nonneg h)
        exact hj.trans hle
      have hfin_2h := finite_sublevel_of_tendsto hμ_tend ((2 / h) ^ 2)
      have h1 : (fin0.card : ℝ) ≤ count μ .closed 1 (2 / h) := by
        dsimp only [fin0]
        rw [← Set.ncard_eq_toFinset_card _ (finite_sublevel_of_tendsto hμ_tend ((2 / h) / h))]
        unfold count Cut.test
        exact_mod_cast Set.ncard_le_ncard hsub (by simpa using hfin_2h)
      have h2 := h1.trans (hgrowth (2 / h) (by positivity))
      have h3 : (1 + 2 / h) ^ d ≤ (3 / h) ^ d := by
        refine pow_le_pow_left₀ (by positivity) ?_ d
        have h1h : 1 ≤ 1 / h := (one_le_div hh).mpr hh1
        have hrew2 : 2 / h = 2 * (1 / h) := by ring
        have hrew3 : 3 / h = 3 * (1 / h) := by ring
        linarith
      exact h2.trans (mul_le_mul_of_nonneg_left h3 hB.le)
    have hfin0_sum : (∑ j ∈ fin0, f_out j) ≤
        3 ^ d * 8 ^ (d + 2) * B * Wmax * h ^ 2 / T ^ (d + 2) := by
      have hpt : ∀ j ∈ fin0, f_out j ≤ Wmax * (8 * h / T) ^ (d + 2) := by
        intro j _
        dsimp only [f_out]
        split_ifs with hgt
        · have hden : (T / (8 * h)) ^ (d + 2) ≤ (1 + T * |1 / h - h * μ j|) ^ (d + 2) := by
            refine pow_le_pow_left₀ (by positivity) ?_ _
            have h1 : T / (8 * h) ≤ T * |1 / h - h * μ j| := by
              rw [show T / (8 * h) = T * (1 / (8 * h)) by ring]
              exact mul_le_mul_of_nonneg_left hgt.le hT.le
            linarith
          calc
            w j / (1 + T * |1 / h - h * μ j|) ^ (d + 2)
                ≤ Wmax / (T / (8 * h)) ^ (d + 2) := div_le_div₀ hW (hw j).2 (by positivity) hden
            _ = Wmax * (8 * h / T) ^ (d + 2) := by
                  rw [div_pow, div_pow, div_div_eq_mul_div, mul_div_assoc]
        · positivity
      calc
        (∑ j ∈ fin0, f_out j)
            ≤ (fin0.card : ℝ) * (Wmax * (8 * h / T) ^ (d + 2)) := by
              refine (Finset.sum_le_sum hpt).trans ?_
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (B * (3 / h) ^ d) * (Wmax * (8 * h / T) ^ (d + 2)) :=
              mul_le_mul_of_nonneg_right hfin0_card (by positivity)
        _ = 3 ^ d * 8 ^ (d + 2) * B * Wmax * h ^ 2 / T ^ (d + 2) := by
              rw [div_pow, div_pow, mul_pow, pow_add h d 2]
              field_simp [hh.ne', hT.ne']
    -- Bound 2 * Ku
    have hKu_le : 2 * (B * Wmax * (1 + 2 * Real.sqrt ((2 / h) / h)) ^ d / (T * ((2 / h) / 2)) ^ (d + 2)) ≤
        2 * 5 ^ d * B * Wmax * h ^ 2 / T ^ (d + 2) := by
      have hsqrt : Real.sqrt ((2 / h) / h) ≤ 2 / h := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        rw [div_div, div_pow, ← sq h]
        exact div_le_div_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 2 ^ 2) (sq_nonneg h)
      have h15 : (1 + 2 * Real.sqrt ((2 / h) / h)) ^ d ≤ (5 / h) ^ d := by
        refine pow_le_pow_left₀ (by positivity) ?_ d
        have h1h : 1 ≤ 1 / h := (one_le_div hh).mpr hh1
        have hrew2 : 2 / h = 2 * (1 / h) := by ring
        have hrew5 : 5 / h = 5 * (1 / h) := by ring
        linarith
      have hbase : T * ((2 / h) / 2) = T / h := by ring
      rw [hbase]
      calc
        2 * (B * Wmax * (1 + 2 * Real.sqrt ((2 / h) / h)) ^ d / (T / h) ^ (d + 2))
            ≤ 2 * (B * Wmax * (5 / h) ^ d / (T / h) ^ (d + 2)) := by
              gcongr
        _ = 2 * 5 ^ d * B * Wmax * h ^ 2 / T ^ (d + 2) := by
              rw [div_pow, div_pow, pow_add h d 2]
              field_simp [hh.ne', hT.ne']
    refine hmain.trans ((add_le_add hfin0_sum hKu_le).trans ?_)
    have hcoeff : (3 ^ d * 8 ^ (d + 2) + 2 * 5 ^ d : ℝ) ≤ C_tail := by dsimp only [C_tail]; linarith
    have hfac : 0 ≤ B * Wmax * h ^ 2 / T ^ (d + 2) := by positivity
    calc
      3 ^ d * 8 ^ (d + 2) * B * Wmax * h ^ 2 / T ^ (d + 2) +
          2 * 5 ^ d * B * Wmax * h ^ 2 / T ^ (d + 2)
          = (3 ^ d * 8 ^ (d + 2) + 2 * 5 ^ d) * (B * Wmax * h ^ 2 / T ^ (d + 2)) := by ring
      _ ≤ C_tail * (B * Wmax * h ^ 2 / T ^ (d + 2)) :=
            mul_le_mul_of_nonneg_right hcoeff hfac
      _ = C_tail * B * Wmax * h ^ 2 / T ^ (d + 2) := by ring

/-- Universal sharp-vs-smoothed Tauberian step bound on the exact band `u ∈ [7/(8h), 9/(8h)]`
for arbitrary bounded nonnegative spectral weights `0 ≤ w j ≤ Wmax` and polynomial eigenvalue
growth `count μ .closed 1 r ≤ B * (1 + r)^d` (handles BOTH `packetWeight` AND `restWeight`). -/
theorem tauberian_step_of_band_growth (d : ℕ) (hd : 2 ≤ d) :
    ∃ C_taub : ℝ, 0 < C_taub ∧
      ∀ {μ w : ℕ → ℝ} {B Wmax T h M : ℝ} (c : Cut),
        0 < B → 0 ≤ Wmax → 0 < T → 0 < h → h ≤ 1 → 0 ≤ M →
        Tendsto μ atTop atTop →
        (∀ r : ℝ, 0 ≤ r → count μ .closed 1 r ≤ B * (1 + r) ^ d) →
        (∀ j, 0 ≤ w j ∧ w j ≤ Wmax) →
        (∀ u ∈ Icc (7 / (8 * h)) (9 / (8 * h)), (∑' j, kT T (u - h * μ j) * w j) ≤ M) →
        Summable (fun j => |stepFn c (1 / h - h * μ j) - FT T (1 / h - h * μ j)| * w j) ∧
        (∑' j, |stepFn c (1 / h - h * μ j) - FT T (1 / h - h * μ j)| * w j) ≤
          C_taub * (M / T + B * Wmax * h ^ 2 / T ^ (d + 2)) := by
  obtain ⟨c₀, c₁, hc₀, hc₁, hker_pos⟩ := ker_pos_on_ball
  obtain ⟨K2, hK2, hdec2⟩ := step_sub_FT_decay 2
  obtain ⟨Kd, hKd, hdecd⟩ := step_sub_FT_decay (d + 2)
  obtain ⟨C_tail, hCtail, htail_thm⟩ := summable_and_tail_of_growth d hd
  obtain ⟨Kker, hKker, hker_dec⟩ := ker_decay (d + 2)
  have hsum_nat : Summable (fun n : ℕ => (1 : ℝ) / (1 + c₁ * (n : ℝ)) ^ 2) := by
    have h1 : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-2 : ℝ)) := by
      have := (Real.summable_nat_rpow_inv.mpr (show (1 : ℝ) < 2 by norm_num))
      refine (this.comp_injective Nat.succ_injective).congr fun n => ?_
      simp [Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
    refine (h1.mul_left (max 1 c₁⁻¹ ^ 2)).of_nonneg_of_le (fun _ => by positivity) fun n => ?_
    have hm : 0 < max 1 c₁⁻¹ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hbase : (max 1 c₁⁻¹)⁻¹ * ((n : ℝ) + 1) ≤ 1 + c₁ * (n : ℝ) := by
      have h1' : (max 1 c₁⁻¹)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_max_left _ _)
      have h2' : (max 1 c₁⁻¹)⁻¹ ≤ c₁ := by rw [inv_le_comm₀ hm hc₁]; exact le_max_right _ _
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hpow := pow_le_pow_left₀ (by positivity) hbase 2
    rw [mul_pow, inv_pow] at hpow
    rw [div_le_iff₀ (by positivity)]
    have hrpow : ((n : ℝ) + 1) ^ (-2 : ℝ) = (((n : ℝ) + 1) ^ 2)⁻¹ := by
      rw [Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hrpow]
    have hpos2 : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
    calc
      (1 : ℝ) = (max 1 c₁⁻¹ ^ 2 * (((n : ℝ) + 1) ^ 2)⁻¹) *
            ((max 1 c₁⁻¹ ^ 2)⁻¹ * ((n : ℝ) + 1) ^ 2) := by
            field_simp [hm.ne', hpos2.ne']
      _ ≤ (max 1 c₁⁻¹ ^ 2 * (((n : ℝ) + 1) ^ 2)⁻¹) * (1 + c₁ * (n : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
  let Snat : ℝ := ∑' n : ℕ, (1 : ℝ) / (1 + c₁ * (n : ℝ)) ^ 2
  have hSnat0 : 0 ≤ Snat := tsum_nonneg fun _ => by positivity
  let C_taub : ℝ := max (2 * (K2 / c₀) * Snat) (Kd * C_tail) + 1
  refine ⟨C_taub, by positivity, fun {μ w B Wmax T h M} c hB hW hT hh hh1 hM hμ_tend hgrowth hw hdens => ?_⟩
  obtain ⟨hsumm_inv, htail_le⟩ := htail_thm hB hW hT hh hh1 hμ_tend hgrowth hw
  let f : ℕ → ℝ := fun j => |stepFn c (1 / h - h * μ j) - FT T (1 / h - h * μ j)| * w j
  have hf_le : ∀ j, f j ≤ Kd * (w j / (1 + T * |1 / h - h * μ j|) ^ (d + 2)) := fun j => by
    dsimp only [f]
    have h1 := mul_le_mul_of_nonneg_right (hdecd c hT (1 / h - h * μ j)) (hw j).1
    linarith [show Kd / (1 + T * |1 / h - h * μ j|) ^ (d + 2) * w j =
        Kd * (w j / (1 + T * |1 / h - h * μ j|) ^ (d + 2)) by ring]
  have hsumm_f : Summable f :=
    ((hsumm_inv (1 / h) (by positivity)).mul_left Kd).of_nonneg_of_le
      (fun j => mul_nonneg (abs_nonneg _) (hw j).1) hf_le
  refine ⟨hsumm_f, ?_⟩
  -- Summability of kT T (u - h μ j) * w j for any u ≥ 0
  have hsumm_kT : ∀ u : ℝ, 0 ≤ u → Summable (fun j => kT T (u - h * μ j) * w j) := fun u hu => by
    refine ((hsumm_inv u hu).mul_left (T * Kker)).of_nonneg_of_le
      (fun j => mul_nonneg (kT_nonneg hT.le _) (hw j).1) fun j => ?_
    have h1 : kT T (u - h * μ j) ≤ T * Kker / (1 + T * |u - h * μ j|) ^ (d + 2) := by
      unfold kT
      have hk := hker_dec (T * (u - h * μ j))
      rw [abs_mul, abs_of_pos hT] at hk
      calc T * ker (T * (u - h * μ j))
          ≤ T * (Kker / (1 + T * |u - h * μ j|) ^ (d + 2)) := mul_le_mul_of_nonneg_left hk hT.le
        _ = T * Kker / (1 + T * |u - h * μ j|) ^ (d + 2) := by ring
    calc kT T (u - h * μ j) * w j
        ≤ (T * Kker / (1 + T * |u - h * μ j|) ^ (d + 2)) * w j :=
          mul_le_mul_of_nonneg_right h1 (hw j).1
      _ = T * Kker * (w j / (1 + T * |u - h * μ j|) ^ (d + 2)) := by ring
  -- Split f = f_in + f_out
  let f_in : ℕ → ℝ := fun j => if |1 / h - h * μ j| ≤ 1 / (8 * h) then f j else 0
  let f_out : ℕ → ℝ := fun j => if 1 / (8 * h) < |1 / h - h * μ j| then f j else 0
  have hf_split : ∀ j, f j = f_in j + f_out j := fun j => by
    dsimp only [f_in, f_out]
    by_cases hle : |1 / h - h * μ j| ≤ 1 / (8 * h)
    · simp only [hle, ite_true, not_lt.mpr hle, ite_false, add_zero]
    · simp only [hle, ite_false, lt_of_not_ge hle, ite_true, zero_add]
  have hsumm_in : Summable f_in :=
    hsumm_f.of_nonneg_of_le (fun j => by dsimp only [f_in]; split_ifs; exact mul_nonneg (abs_nonneg _) (hw j).1; exact le_rfl)
      (fun j => by dsimp only [f_in]; split_ifs; exact le_rfl; exact mul_nonneg (abs_nonneg _) (hw j).1)
  have hsumm_out : Summable f_out :=
    hsumm_f.of_nonneg_of_le (fun j => by dsimp only [f_out]; split_ifs; exact mul_nonneg (abs_nonneg _) (hw j).1; exact le_rfl)
      (fun j => by dsimp only [f_out]; split_ifs; exact le_rfl; exact mul_nonneg (abs_nonneg _) (hw j).1)
  have htsum_split : (∑' j, f j) = (∑' j, f_in j) + (∑' j, f_out j) := by
    rw [show f = fun j => f_in j + f_out j from funext hf_split]
    exact hsumm_in.tsum_add hsumm_out
  -- Bound f_out via htail_le
  have hout_bound : (∑' j, f_out j) ≤ Kd * C_tail * B * Wmax * h ^ 2 / T ^ (d + 2) := by
    have hsumm_rhs : Summable (fun j : ℕ => if 1 / (8 * h) < |1 / h - h * μ j| then
        w j / (1 + T * |1 / h - h * μ j|) ^ (d + 2) else 0) :=
      (hsumm_inv (1 / h) (by positivity)).of_nonneg_of_le
        (fun j => by split_ifs; exact div_nonneg (hw j).1 (by positivity); exact le_rfl)
        (fun j => by split_ifs; exact le_rfl; exact div_nonneg (hw j).1 (by positivity))
    have hle_pt : ∀ j, f_out j ≤ Kd * (if 1 / (8 * h) < |1 / h - h * μ j| then
        w j / (1 + T * |1 / h - h * μ j|) ^ (d + 2) else 0) := fun j => by
      dsimp only [f_out]
      split_ifs
      · exact hf_le j
      · simp
    calc
      (∑' j, f_out j)
          ≤ ∑' j, Kd * (if 1 / (8 * h) < |1 / h - h * μ j| then
              w j / (1 + T * |1 / h - h * μ j|) ^ (d + 2) else 0) :=
            hsumm_out.tsum_le_tsum hle_pt (hsumm_rhs.mul_left Kd)
      _ = Kd * ∑' j, (if 1 / (8 * h) < |1 / h - h * μ j| then
              w j / (1 + T * |1 / h - h * μ j|) ^ (d + 2) else 0) := tsum_mul_left
      _ ≤ Kd * (C_tail * B * Wmax * h ^ 2 / T ^ (d + 2)) :=
            mul_le_mul_of_nonneg_left htail_le hKd
      _ = Kd * C_tail * B * Wmax * h ^ 2 / T ^ (d + 2) := by ring
  -- Bound f_in over the finite set S_in = {j | |1/h - h μ_j| ≤ 1/(8h)}
  have hSin_fin : ({j : ℕ | |1 / h - h * μ j| ≤ 1 / (8 * h)} : Set ℕ).Finite := by
    refine (finite_sublevel_of_tendsto hμ_tend (9 / (8 * h ^ 2))).subset fun j hj => ?_
    change μ j ≤ 9 / (8 * h ^ 2)
    have hle1 : h * μ j ≤ 9 / (8 * h) := by
      have := (abs_le.mp (show |1 / h - h * μ j| ≤ 1 / (8 * h) from hj)).1
      linarith [show 1 / h + 1 / (8 * h) = 9 / (8 * h) by ring]
    rw [le_div_iff₀ (by positivity : 0 < 8 * h ^ 2)]
    have h1 := mul_le_mul_of_nonneg_left hle1 hh.le
    have h2 : h * (9 / (8 * h)) = 9 / 8 := by field_simp [hh.ne']
    linarith [show μ j * (8 * h ^ 2) = 8 * (h * (h * μ j)) by ring, h1, h2]
  let S_in : Finset ℕ := hSin_fin.toFinset
  have hin_eq_fin : (∑' j, f_in j) = ∑ j ∈ S_in, f j := by
    have hzero : ∀ j ∉ S_in, f_in j = 0 := fun j hj => by
      have hnot : ¬ |1 / h - h * μ j| ≤ 1 / (8 * h) := fun hle =>
        hj ((Set.Finite.mem_toFinset _).mpr hle)
      dsimp only [f_in]
      exact ite_eq_right_iff.mpr fun hle => absurd hle hnot
    rw [tsum_eq_sum hzero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hmem : |1 / h - h * μ j| ≤ 1 / (8 * h) := (Set.Finite.mem_toFinset _).mp hj
    dsimp only [f_in]
    exact ite_eq_left_iff.mpr fun hnot => absurd hmem hnot
  -- Split S_in into upper half S_pos (h μ_j ≥ 1/h) and lower half S_neg (h μ_j < 1/h)
  let S_pos : Finset ℕ := S_in.filter fun j => 1 / h ≤ h * μ j
  let S_neg : Finset ℕ := S_in.filter fun j => ¬ (1 / h ≤ h * μ j)
  have hSin_split : (∑ j ∈ S_in, f j) = (∑ j ∈ S_pos, f j) + (∑ j ∈ S_neg, f j) :=
    (Finset.sum_filter_add_sum_filter_not S_in (fun j => 1 / h ≤ h * μ j) f).symm
  let rT : ℝ := c₁ / T
  have hrT : 0 < rT := div_pos hc₁ hT
  -- Helper: bound any slab B ⊆ ℕ where all j ∈ B have |u₀ - h μ j| ≤ c₁/T and |1/h - h μ j| ≥ n * c₁/T
  have hslab_bound : ∀ (Bset : Finset ℕ) (u₀ : ℝ) (n : ℕ),
      u₀ ∈ Icc (7 / (8 * h)) (9 / (8 * h)) →
      (∀ j ∈ Bset, |u₀ - h * μ j| ≤ rT ∧ (n : ℝ) * rT ≤ |1 / h - h * μ j|) →
      (∑ j ∈ Bset, f j) ≤ (K2 / c₀) * ((1 : ℝ) / (1 + c₁ * (n : ℝ)) ^ 2) * (M / T) := by
    intro Bset u₀ n hu₀ hBset
    have hmass : (∑ j ∈ Bset, w j) ≤ M / (c₀ * T) := by
      have hker_lb : ∀ j ∈ Bset, c₀ * T * w j ≤ kT T (u₀ - h * μ j) * w j := fun j hj => by
        have habs : |T * (u₀ - h * μ j)| ≤ c₁ := by
          rw [abs_mul, abs_of_pos hT]
          have := mul_le_mul_of_nonneg_left (hBset j hj).1 hT.le
          rwa [show T * rT = c₁ by dsimp only [rT]; field_simp [hT.ne']] at this
        have hk : c₀ * T ≤ kT T (u₀ - h * μ j) := by
          unfold kT
          linarith [mul_le_mul_of_nonneg_left (hker_pos _ habs) hT.le]
        exact mul_le_mul_of_nonneg_right hk (hw j).1
      have h1 : c₀ * T * (∑ j ∈ Bset, w j) ≤ ∑ j ∈ Bset, kT T (u₀ - h * μ j) * w j := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hker_lb
      have hu₀_nn : 0 ≤ u₀ := le_trans (by positivity) hu₀.1
      have h2 : (∑ j ∈ Bset, kT T (u₀ - h * μ j) * w j) ≤ ∑' j, kT T (u₀ - h * μ j) * w j :=
        (hsumm_kT u₀ hu₀_nn).sum_le_tsum Bset (fun j _ => mul_nonneg (kT_nonneg hT.le _) (hw j).1)
      have h3 : (∑' j, kT T (u₀ - h * μ j) * w j) ≤ M := hdens u₀ hu₀
      rw [le_div_iff₀' (mul_pos hc₀ hT)]
      exact h1.trans (h2.trans h3)
    have hpt : ∀ j ∈ Bset, f j ≤ (K2 / (1 + c₁ * (n : ℝ)) ^ 2) * w j := fun j hj => by
      dsimp only [f]
      refine mul_le_mul_of_nonneg_right ((hdec2 c hT (1 / h - h * μ j)).trans ?_) (hw j).1
      refine div_le_div_of_nonneg_left hK2 (by positivity) (pow_le_pow_left₀ (by positivity) ?_ 2)
      have h1 := mul_le_mul_of_nonneg_left (hBset j hj).2 hT.le
      rw [show T * ((n : ℝ) * rT) = c₁ * (n : ℝ) by dsimp only [rT]; field_simp [hT.ne']] at h1
      linarith
    calc
      (∑ j ∈ Bset, f j)
          ≤ ∑ j ∈ Bset, (K2 / (1 + c₁ * (n : ℝ)) ^ 2) * w j := Finset.sum_le_sum hpt
      _ = (K2 / (1 + c₁ * (n : ℝ)) ^ 2) * ∑ j ∈ Bset, w j := (Finset.mul_sum _ _ _).symm
      _ ≤ (K2 / (1 + c₁ * (n : ℝ)) ^ 2) * (M / (c₀ * T)) :=
            mul_le_mul_of_nonneg_left hmass (by positivity)
      _ = (K2 / c₀) * ((1 : ℝ) / (1 + c₁ * (n : ℝ)) ^ 2) * (M / T) := by ring
  let Nmax : ℕ := ⌊(1 / (8 * h)) / rT⌋₊ + 1
  -- Bound S_pos
  have hSpos_le : (∑ j ∈ S_pos, f j) ≤ (K2 / c₀) * Snat * (M / T) := by
    let idx : ℕ → ℕ := fun j => ⌊(h * μ j - 1 / h) / rT⌋₊
    have hmaps : ∀ j ∈ S_pos, idx j ∈ Finset.range (Nmax + 1) := by
      intro j hj
      rw [Finset.mem_range]
      have hmem : |1 / h - h * μ j| ≤ 1 / (8 * h) :=
        (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hj).1
      have hge : 1 / h ≤ h * μ j := (Finset.mem_filter.mp hj).2
      have hle : h * μ j - 1 / h ≤ 1 / (8 * h) := by linarith [(abs_le.mp hmem).1]
      have hdiv : (h * μ j - 1 / h) / rT ≤ (1 / (8 * h)) / rT := div_le_div_of_nonneg_right hle hrT.le
      have hfl : idx j ≤ ⌊(1 / (8 * h)) / rT⌋₊ := Nat.floor_mono hdiv
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    calc
      (∑ n ∈ Finset.range (Nmax + 1), ∑ j ∈ S_pos.filter (fun j => idx j = n), f j)
          ≤ ∑ n ∈ Finset.range (Nmax + 1), (K2 / c₀) * ((1 : ℝ) / (1 + c₁ * (n : ℝ)) ^ 2) * (M / T) := by
            refine Finset.sum_le_sum fun n _ => ?_
            by_cases hemp : (S_pos.filter (fun j => idx j = n)).Nonempty
            · obtain ⟨j₀, hj₀⟩ := hemp
              have hj₀_pos := (Finset.mem_filter.mp hj₀).1
              have hj₀_n : idx j₀ = n := (Finset.mem_filter.mp hj₀).2
              have hj₀_ge : 1 / h ≤ h * μ j₀ := (Finset.mem_filter.mp hj₀_pos).2
              have hj₀_mem : |1 / h - h * μ j₀| ≤ 1 / (8 * h) :=
                (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hj₀_pos).1
              have hj₀_hi : h * μ j₀ ≤ 9 / (8 * h) := by
                linarith [(abs_le.mp hj₀_mem).1, show 1 / h + 1 / (8 * h) = 9 / (8 * h) by ring]
              have hn_le : (n : ℝ) * rT ≤ h * μ j₀ - 1 / h := by
                have hfl : (n : ℝ) ≤ (h * μ j₀ - 1 / h) / rT := by
                  rw [← hj₀_n]; exact Nat.floor_le (div_nonneg (by linarith) hrT.le)
                exact (le_div_iff₀ hrT).mp hfl
              have hu₀_mem : 1 / h + (n : ℝ) * rT ∈ Icc (7 / (8 * h)) (9 / (8 * h)) := by
                refine ⟨?_, by linarith⟩
                have h78 : 7 / (8 * h) ≤ 1 / h := by
                  rw [show 1 / h = 8 / (8 * h) by ring]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
                nlinarith [Nat.cast_nonneg (α := ℝ) n]
              refine hslab_bound _ (1 / h + (n : ℝ) * rT) n hu₀_mem fun j hj => ?_
              have hj_pos := (Finset.mem_filter.mp hj).1
              have hj_n : idx j = n := (Finset.mem_filter.mp hj).2
              have hj_ge : 1 / h ≤ h * μ j := (Finset.mem_filter.mp hj_pos).2
              have hlo : (n : ℝ) * rT ≤ h * μ j - 1 / h := by
                have hfl : (n : ℝ) ≤ (h * μ j - 1 / h) / rT := by
                  rw [← hj_n]; exact Nat.floor_le (div_nonneg (by linarith) hrT.le)
                exact (le_div_iff₀ hrT).mp hfl
              have hhi : h * μ j - 1 / h < ((n : ℝ) + 1) * rT := by
                have hfl : (h * μ j - 1 / h) / rT < (n : ℝ) + 1 := by
                  rw [← hj_n]; exact Nat.lt_floor_add_one _
                exact (div_lt_iff₀ hrT).mp hfl
              constructor
              · rw [abs_le]; constructor <;> linarith
              · rw [abs_sub_comm, abs_of_nonneg (by linarith)]; exact hlo
            · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty]
              positivity
      _ = (K2 / c₀) * (∑ n ∈ Finset.range (Nmax + 1), (1 : ℝ) / (1 + c₁ * (n : ℝ)) ^ 2) * (M / T) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ (K2 / c₀) * Snat * (M / T) := by
            gcongr
            exact hsum_nat.sum_le_tsum (Finset.range (Nmax + 1)) (fun _ _ => by positivity)
  -- Bound S_neg symmetrically
  have hSneg_le : (∑ j ∈ S_neg, f j) ≤ (K2 / c₀) * Snat * (M / T) := by
    let idx : ℕ → ℕ := fun j => ⌊(1 / h - h * μ j) / rT⌋₊
    have hmaps : ∀ j ∈ S_neg, idx j ∈ Finset.range (Nmax + 1) := by
      intro j hj
      rw [Finset.mem_range]
      have hmem : |1 / h - h * μ j| ≤ 1 / (8 * h) :=
        (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hj).1
      have hle : 1 / h - h * μ j ≤ 1 / (8 * h) := (abs_le.mp hmem).2
      have hdiv : (1 / h - h * μ j) / rT ≤ (1 / (8 * h)) / rT := div_le_div_of_nonneg_right hle hrT.le
      have hfl : idx j ≤ ⌊(1 / (8 * h)) / rT⌋₊ := Nat.floor_mono hdiv
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    calc
      (∑ n ∈ Finset.range (Nmax + 1), ∑ j ∈ S_neg.filter (fun j => idx j = n), f j)
          ≤ ∑ n ∈ Finset.range (Nmax + 1), (K2 / c₀) * ((1 : ℝ) / (1 + c₁ * (n : ℝ)) ^ 2) * (M / T) := by
            refine Finset.sum_le_sum fun n _ => ?_
            by_cases hemp : (S_neg.filter (fun j => idx j = n)).Nonempty
            · obtain ⟨j₀, hj₀⟩ := hemp
              have hj₀_neg := (Finset.mem_filter.mp hj₀).1
              have hj₀_n : idx j₀ = n := (Finset.mem_filter.mp hj₀).2
              have hj₀_lt : h * μ j₀ < 1 / h := lt_of_not_ge (Finset.mem_filter.mp hj₀_neg).2
              have hj₀_mem : |1 / h - h * μ j₀| ≤ 1 / (8 * h) :=
                (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hj₀_neg).1
              have hj₀_lo : 7 / (8 * h) ≤ h * μ j₀ := by
                linarith [(abs_le.mp hj₀_mem).2, show 1 / h - 1 / (8 * h) = 7 / (8 * h) by ring]
              have hn_le : (n : ℝ) * rT ≤ 1 / h - h * μ j₀ := by
                have hfl : (n : ℝ) ≤ (1 / h - h * μ j₀) / rT := by
                  rw [← hj₀_n]; exact Nat.floor_le (div_nonneg (by linarith) hrT.le)
                exact (le_div_iff₀ hrT).mp hfl
              have hu₀_mem : 1 / h - (n : ℝ) * rT ∈ Icc (7 / (8 * h)) (9 / (8 * h)) := by
                refine ⟨by linarith, ?_⟩
                have h89 : 1 / h ≤ 9 / (8 * h) := by
                  rw [show 1 / h = 8 / (8 * h) by ring]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
                nlinarith [Nat.cast_nonneg (α := ℝ) n]
              refine hslab_bound _ (1 / h - (n : ℝ) * rT) n hu₀_mem fun j hj => ?_
              have hj_neg := (Finset.mem_filter.mp hj).1
              have hj_n : idx j = n := (Finset.mem_filter.mp hj).2
              have hj_lt : h * μ j < 1 / h := lt_of_not_ge (Finset.mem_filter.mp hj_neg).2
              have hlo : (n : ℝ) * rT ≤ 1 / h - h * μ j := by
                have hfl : (n : ℝ) ≤ (1 / h - h * μ j) / rT := by
                  rw [← hj_n]; exact Nat.floor_le (div_nonneg (by linarith) hrT.le)
                exact (le_div_iff₀ hrT).mp hfl
              have hhi : 1 / h - h * μ j < ((n : ℝ) + 1) * rT := by
                have hfl : (1 / h - h * μ j) / rT < (n : ℝ) + 1 := by
                  rw [← hj_n]; exact Nat.lt_floor_add_one _
                exact (div_lt_iff₀ hrT).mp hfl
              constructor
              · rw [abs_le]; constructor <;> linarith
              · rw [abs_of_nonneg (by linarith)]; exact hlo
            · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty]
              positivity
      _ = (K2 / c₀) * (∑ n ∈ Finset.range (Nmax + 1), (1 : ℝ) / (1 + c₁ * (n : ℝ)) ^ 2) * (M / T) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ (K2 / c₀) * Snat * (M / T) := by
            gcongr
            exact hsum_nat.sum_le_tsum (Finset.range (Nmax + 1)) (fun _ _ => by positivity)
  rw [htsum_split, hin_eq_fin, hSin_split]
  have h1 : 2 * (K2 / c₀) * Snat ≤ C_taub := by
    dsimp only [C_taub]; linarith [le_max_left (2 * (K2 / c₀) * Snat) (Kd * C_tail)]
  have h2 : Kd * C_tail ≤ C_taub := by
    dsimp only [C_taub]; linarith [le_max_right (2 * (K2 / c₀) * Snat) (Kd * C_tail)]
  have hMT : 0 ≤ M / T := by positivity
  have htail_nn : 0 ≤ B * Wmax * h ^ 2 / T ^ (d + 2) := by positivity
  calc
    (∑ j ∈ S_pos, f j) + (∑ j ∈ S_neg, f j) + ∑' j, f_out j
        ≤ (K2 / c₀) * Snat * (M / T) + (K2 / c₀) * Snat * (M / T) +
            Kd * C_tail * B * Wmax * h ^ 2 / T ^ (d + 2) :=
          add_le_add (add_le_add hSpos_le hSneg_le) hout_bound
    _ = (2 * (K2 / c₀) * Snat) * (M / T) +
          (Kd * C_tail) * (B * Wmax * h ^ 2 / T ^ (d + 2)) := by ring
    _ ≤ C_taub * (M / T) + C_taub * (B * Wmax * h ^ 2 / T ^ (d + 2)) :=
          add_le_add (mul_le_mul_of_nonneg_right h1 hMT) (mul_le_mul_of_nonneg_right h2 htail_nn)
    _ = C_taub * (M / T + B * Wmax * h ^ 2 / T ^ (d + 2)) := by ring

/-! ## Section 3: Spectral convolutions, positive subtraction & Fourier comparison -/

/-- Total smoothed spectral density `(k_T * dϖ_h)(u)`. -/
def totalConvK (h : ℝ) (S : Spectrum d) (T u : ℝ) : ℝ :=
  ∑' j, kT T (u - h * S.μ j)

/-- Total smoothed counting function `(F_T * dϖ_h)(u)`. -/
def totalConvF (h : ℝ) (S : Spectrum d) (T u : ℝ) : ℝ :=
  ∑' j, FT T (u - h * S.μ j)

/-- Packet smoothed spectral density `(k_T * dγ_z)(u)`. -/
def packetConvK (Ω : Set (V d)) (h : ℝ) (S : Spectrum d) (T : ℝ) (z : State d) (u : ℝ) : ℝ :=
  ∑' j, kT T (u - h * S.μ j) * packetWeight Ω h S thetaCut z j

/-- Packet smoothed counting function `(F_T * dγ_z)(u)`. -/
def packetConvF (Ω : Set (V d)) (h : ℝ) (S : Spectrum d) (T : ℝ) (z : State d) (u : ℝ) : ℝ :=
  ∑' j, FT T (u - h * S.μ j) * packetWeight Ω h S thetaCut z j

/-- Packet sharp count `(H * dγ_z)(1/h)`. -/
def packetSharp (Ω : Set (V d)) (h : ℝ) (S : Spectrum d) (z : State d) : ℝ :=
  ∑' j, stepFn .closed (1 / h - h * S.μ j) * packetWeight Ω h S thetaCut z j

/-- Remainder smoothed spectral density `(k_T * dϖ_rest)(u)`. -/
def restConvK (Ω : Set (V d)) (h : ℝ) (S : Spectrum d) (T : ℝ) (G : Set (State d)) (u : ℝ) : ℝ :=
  ∑' j, kT T (u - h * S.μ j) * restWeight Ω h S thetaCut G j

/-- Remainder smoothed counting function `(F_T * dϖ_rest)(u)`. -/
def restConvF (Ω : Set (V d)) (h : ℝ) (S : Spectrum d) (T : ℝ) (G : Set (State d)) (u : ℝ) : ℝ :=
  ∑' j, FT T (u - h * S.μ j) * restWeight Ω h S thetaCut G j

/-- Remainder sharp count `(H * dϖ_rest)(1/h)`. -/
def restSharp (Ω : Set (V d)) (h : ℝ) (S : Spectrum d) (G : Set (State d)) : ℝ :=
  ∑' j, stepFn .closed (1 / h - h * S.μ j) * restWeight Ω h S thetaCut G j

/-- Exact identification of `count S.μ .closed 1 (1/h)` with `∑' j, stepFn .closed (1/h - h * S.μ j)`. -/
theorem count_eq_tsum_stepFn {h : ℝ} (hh : 0 < h) (ht : Tendsto S.μ atTop atTop) :
    count S.μ .closed 1 (1 / h) = ∑' j, stepFn .closed (1 / h - h * S.μ j) := by
  have hfin : ({j : ℕ | S.μ j ≤ (1 / h) ^ 2} : Set ℕ).Finite :=
    finite_sublevel_of_tendsto ht ((1 / h) ^ 2)
  have hiff : ∀ j : ℕ, 0 ≤ 1 / h - h * S.μ j ↔ S.μ j ≤ (1 / h) ^ 2 := fun j => by
    constructor <;> intro h1
    · have h2 : h * S.μ j ≤ 1 / h := by linarith
      have h3 := (le_div_iff₀' hh).mpr h2
      rwa [show (1 / h) / h = (1 / h) ^ 2 by ring] at h3
    · have h2 : h * S.μ j ≤ h * (1 / h) ^ 2 := mul_le_mul_of_nonneg_left h1 hh.le
      rw [show h * (1 / h) ^ 2 = 1 / h by field_simp [hh.ne']] at h2
      linarith
  have hzero : ∀ j ∉ hfin.toFinset, stepFn .closed (1 / h - h * S.μ j) = 0 := fun j hj => by
    have hnot : ¬ S.μ j ≤ (1 / h) ^ 2 := fun hm => hj ((Set.Finite.mem_toFinset _).mpr hm)
    unfold stepFn
    exact ite_eq_right_iff.mpr fun hge => absurd ((hiff j).mp hge) hnot
  rw [tsum_eq_sum hzero]
  have hsum1 : (∑ j ∈ hfin.toFinset, stepFn .closed (1 / h - h * S.μ j)) =
      ∑ _j ∈ hfin.toFinset, (1 : ℝ) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hm : S.μ j ≤ (1 / h) ^ 2 := (Set.Finite.mem_toFinset _).mp hj
    unfold stepFn
    exact ite_eq_left_iff.mpr fun hnot => absurd ((hiff j).mpr hm) hnot
  rw [hsum1, Finset.sum_const, nsmul_eq_mul, mul_one, ← Set.ncard_eq_toFinset_card _ hfin]
  unfold count Cut.test
  simp only [pow_one, mul_one]

/-- Summability of `kT T (u - h * S.μ j)` and `FT T (u - h * S.μ j)` under polynomial growth. -/
theorem summable_kT_and_FT_of_growth (hΩ : Domain Ω) (w : Wall) (hS : BasisFor Ω (w.D Ω) 0 S)
    {T h u : ℝ} (hT : 0 < T) (hh : 0 < h) (hh1 : h ≤ 1) (hu : 0 ≤ u) :
    Summable (fun j => kT T (u - h * S.μ j)) ∧ Summable (fun j => FT T (u - h * S.μ j)) := by
  obtain ⟨B, hB, hgrowth⟩ := count_growth_global hΩ w hS
  obtain ⟨_, _, hthm⟩ := summable_and_tail_of_growth d hΩ.1
  have hinv : Summable (fun j => (1 : ℝ) / (1 + T * |u - h * S.μ j|) ^ (d + 2)) :=
    (hthm hB zero_le_one hT hh hh1 hS.2.2.2 hgrowth (fun _ => ⟨zero_le_one, le_rfl⟩)).1 u hu
  obtain ⟨Kker, hKker, hker_dec⟩ := ker_decay (d + 2)
  obtain ⟨Kft, hKft, hft_dec⟩ := step_sub_FT_decay (d + 2)
  constructor
  · refine (hinv.mul_left (T * Kker)).of_nonneg_of_le (fun _ => kT_nonneg hT.le _) fun j => ?_
    unfold kT
    have hk := hker_dec (T * (u - h * S.μ j))
    rw [abs_mul, abs_of_pos hT] at hk
    calc T * ker (T * (u - h * S.μ j))
        ≤ T * (Kker / (1 + T * |u - h * S.μ j|) ^ (d + 2)) := mul_le_mul_of_nonneg_left hk hT.le
      _ = T * Kker * (1 / (1 + T * |u - h * S.μ j|) ^ (d + 2)) := by ring
  · have hfin : ({j : ℕ | h * S.μ j ≤ u} : Set ℕ).Finite :=
      (finite_sublevel_of_tendsto hS.2.2.2 (u / h)).subset fun j hj => (le_div_iff₀' hh).mpr hj
    have hstep_summ : Summable (fun j => stepFn .closed (u - h * S.μ j)) := by
      refine summable_of_ne_finset_zero (s := hfin.toFinset) fun j hj => ?_
      have hnot : ¬ h * S.μ j ≤ u := fun hle => hj ((Set.Finite.mem_toFinset _).mpr hle)
      unfold stepFn
      exact ite_eq_right_iff.mpr fun hge => (hnot (by linarith)).elim
    have hdiff_summ : Summable (fun j => |stepFn .closed (u - h * S.μ j) - FT T (u - h * S.μ j)|) :=
      (hinv.mul_left Kft).of_nonneg_of_le (fun _ => abs_nonneg _) fun j => by
        simpa [div_eq_mul_inv] using hft_dec .closed hT (u - h * S.μ j)
    refine (hstep_summ.add hdiff_summ).of_nonneg_of_le (fun _ => FT_nonneg hT.le _) fun j => ?_
    have h1 := le_abs_self (FT T (u - h * S.μ j) - stepFn .closed (u - h * S.μ j))
    rw [abs_sub_comm] at h1
    linarith

/-- General positive subtraction identity for any summable nonnegative multiplier `φ : ℕ → ℝ`:
`(2πh)^(-d) * ∫_{z ∈ G} (∑' j, φ j * packetWeight z j) dL + ∑' j, φ j * restWeight G j = ∑' j, φ j`. -/
theorem positive_subtraction_general (hΩ : Domain Ω) (hS : BasisFor Ω D σ S)
    {h : ℝ} (hh : 0 < h) {G : Set (State d)} (hG : MeasurableSet G)
    {φ : ℕ → ℝ} (hφ0 : ∀ j, 0 ≤ φ j) (hφ_summ : Summable φ) :
    IntegrableOn (fun z => ∑' j, φ j * packetWeight Ω h S thetaCut z j) G (liouville Ω) ∧
    (2 * Real.pi * h) ^ (-(d : ℝ)) *
      (∫ z in G, (∑' j, φ j * packetWeight Ω h S thetaCut z j) ∂liouville Ω) +
      (∑' j, φ j * restWeight Ω h S thetaCut G j) = ∑' j, φ j := by
  have : IsFiniteMeasure (liouville Ω) := finite_liouville hΩ.2.2.2.1
  have hθ0 : ∀ ρ, 0 ≤ thetaCut ρ := thetaCut_nonneg
  have hθ1 : ∀ ρ, thetaCut ρ ≤ 1 := thetaCut_le_one
  have hrest_bd : ∀ j, 0 ≤ restWeight Ω h S thetaCut G j ∧ restWeight Ω h S thetaCut G j ≤ 1 :=
    fun j => restWeight_bounds hΩ hh hS thetaCut_contDiff.continuous.measurable hθ0 hθ1 hG j
  have hpw_int : ∀ j, IntegrableOn (fun z => packetWeight Ω h S thetaCut z j) G (liouville Ω) := fun j => by
    refine (integrable_const (2 ^ (d - 1) : ℝ)).mono'
      (measurable_packetWeight_thetaCut hΩ hS h j).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    have hb := packetWeight_thetaCut_le hΩ hS hh z j
    rw [Real.norm_of_nonneg hb.1]; exact hb.2
  have hpw_integral_le : ∀ j, (∫ z in G, packetWeight Ω h S thetaCut z j ∂liouville Ω) ≤
      (2 * Real.pi * h) ^ d := fun j => by
    have h0 := (hrest_bd j).1
    unfold restWeight at h0
    have hcpos : 0 < 2 * Real.pi * h := by positivity
    have h1 : (2 * Real.pi * h) ^ (-(d : ℝ)) *
        (∫ z in G, packetWeight Ω h S thetaCut z j ∂liouville Ω) ≤ 1 := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hcpos.le d)
    rw [mul_one, ← mul_assoc, ← Real.rpow_natCast (2 * Real.pi * h), ← Real.rpow_add hcpos,
      add_neg_cancel, Real.rpow_zero, one_mul] at h2
    simpa only [Real.rpow_natCast] using h2
  have hterm_int : ∀ j, Integrable (fun z => φ j * packetWeight Ω h S thetaCut z j)
      ((liouville Ω).restrict G) := fun j => (hpw_int j).const_mul (φ j)
  have hsumm_int : Summable (fun j => ∫ z in G, ‖φ j * packetWeight Ω h S thetaCut z j‖ ∂liouville Ω) := by
    refine (hφ_summ.mul_right ((2 * Real.pi * h) ^ d)).of_nonneg_of_le
      (fun j => integral_nonneg fun _ => norm_nonneg _) fun j => ?_
    have heq : (∫ z in G, ‖φ j * packetWeight Ω h S thetaCut z j‖ ∂liouville Ω) =
        φ j * ∫ z in G, packetWeight Ω h S thetaCut z j ∂liouville Ω := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hG fun z _ => ?_
      rw [Real.norm_of_nonneg (mul_nonneg (hφ0 j) (packetWeight_thetaCut_le hΩ hS hh z j).1)]
    rw [heq]
    exact mul_le_mul_of_nonneg_left (hpw_integral_le j) (hφ0 j)
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hterm_int hsumm_int
  have hint_sum : IntegrableOn (fun z => ∑' j, φ j * packetWeight Ω h S thetaCut z j) G (liouville Ω) := by
    have hsumm_z : ∀ z : State d, Summable (fun j => φ j * packetWeight Ω h S thetaCut z j) := fun z =>
      (hφ_summ.mul_right (2 ^ (d - 1) : ℝ)).of_nonneg_of_le
        (fun j => mul_nonneg (hφ0 j) (packetWeight_thetaCut_le hΩ hS hh z j).1)
        (fun j => mul_le_mul_of_nonneg_left (packetWeight_thetaCut_le hΩ hS hh z j).2 (hφ0 j))
    have haesm : AEStronglyMeasurable (fun z => ∑' j, φ j * packetWeight Ω h S thetaCut z j)
        ((liouville Ω).restrict G) := by
      refine aestronglyMeasurable_of_tendsto_ae atTop
        (f := fun N z => ∑ j ∈ Finset.range N, φ j * packetWeight Ω h S thetaCut z j)
        (fun N => (Finset.measurable_sum _ fun j _ =>
          measurable_const.mul (measurable_packetWeight_thetaCut hΩ hS h j)).aestronglyMeasurable)
        (Eventually.of_forall fun z => (hsumm_z z).hasSum.tendsto_sum_nat)
    refine (integrable_const ((∑' j, φ j) * (2 ^ (d - 1) : ℝ))).mono' haesm (Eventually.of_forall fun z => ?_)
    have hnn : 0 ≤ ∑' j, φ j * packetWeight Ω h S thetaCut z j :=
      tsum_nonneg fun j => mul_nonneg (hφ0 j) (packetWeight_thetaCut_le hΩ hS hh z j).1
    rw [Real.norm_of_nonneg hnn, ← tsum_mul_right]
    exact (hsumm_z z).tsum_le_tsum
      (fun j => mul_le_mul_of_nonneg_left (packetWeight_thetaCut_le hΩ hS hh z j).2 (hφ0 j))
      (hφ_summ.mul_right _)
  refine ⟨hint_sum, ?_⟩
  rw [← hswap, ← tsum_mul_left]
  have hsumm1 : Summable (fun j => (2 * Real.pi * h) ^ (-(d : ℝ)) *
      ∫ z in G, φ j * packetWeight Ω h S thetaCut z j ∂liouville Ω) := by
    refine hφ_summ.of_nonneg_of_le (fun j => mul_nonneg (by positivity)
      (setIntegral_nonneg hG fun z _ => mul_nonneg (hφ0 j) (packetWeight_thetaCut_le hΩ hS hh z j).1)) fun j => ?_
    rw [integral_const_mul]
    have h0 := (hrest_bd j).1
    unfold restWeight at h0
    have hle1 : (2 * Real.pi * h) ^ (-(d : ℝ)) *
        (∫ z in G, packetWeight Ω h S thetaCut z j ∂liouville Ω) ≤ 1 := by linarith
    calc
      (2 * Real.pi * h) ^ (-(d : ℝ)) * (φ j * ∫ z in G, packetWeight Ω h S thetaCut z j ∂liouville Ω)
          = φ j * ((2 * Real.pi * h) ^ (-(d : ℝ)) *
              ∫ z in G, packetWeight Ω h S thetaCut z j ∂liouville Ω) := by ring
      _ ≤ φ j * 1 := mul_le_mul_of_nonneg_left hle1 (hφ0 j)
      _ = φ j := mul_one _
  have hsumm2 : Summable (fun j => φ j * restWeight Ω h S thetaCut G j) :=
    hφ_summ.of_nonneg_of_le (fun j => mul_nonneg (hφ0 j) (hrest_bd j).1)
      (fun j => by simpa using mul_le_mul_of_nonneg_left (hrest_bd j).2 (hφ0 j))
  rw [← hsumm1.tsum_add hsumm2]
  refine tsum_congr fun j => ?_
  rw [integral_const_mul]
  unfold restWeight
  ring

/-- Joint continuity of `(ρ, t) ↦ corr h hS (packetLp hΩ h z.1 (ρ • z.2.val)) t`. -/
private theorem continuous_corr_packetLp (hΩ : Domain Ω) (hS : BasisFor Ω D σ S)
    {h : ℝ} (hh : 0 < h) (z : State d) :
    Continuous (fun q : ℝ × ℝ => corr h hS (packetLp hΩ h z.1 (q.1 • z.2.val)) q.2) := by
  have hpacket_cont : Continuous (fun ρ : ℝ => packetLp hΩ h z.1 (ρ • z.2.val)) := by
    rw [continuous_iff_continuousAt]
    intro ρ₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hsub_cont : Continuous (fun q : ℝ × V d => packet h z.1 (q.1 • z.2.val) q.2) := by
      unfold packet gauss
      have h1 : Continuous (fun q : ℝ × V d => inner ℝ (q.1 • z.2.val) (q.2 - z.1) / h) :=
        ((continuous_fst.smul continuous_const).inner (continuous_snd.sub continuous_const)).div_const h
      fun_prop
    have hcomp_prod : IsCompact (Icc (ρ₀ - 1) (ρ₀ + 1) ×ˢ closure Ω) :=
      isCompact_Icc.prod hΩ.2.2.2.1.isCompact_closure
    have huc := hcomp_prod.uniformContinuousOn_of_continuous hsub_cont.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ, hmap⟩ := huc (ε / (2 * (Real.sqrt (vol Ω) + 1))) (by positivity)
    refine ⟨min δ 1, lt_min hδ zero_lt_one, fun ρ hρ => ?_⟩
    have hρ1 : |ρ - ρ₀| < 1 := lt_of_lt_of_le (by simpa [Real.dist_eq] using hρ) (min_le_right _ _)
    have hρδ : dist ρ ρ₀ < δ := lt_of_lt_of_le hρ (min_le_left _ _)
    have hρ_mem : ρ ∈ Icc (ρ₀ - 1) (ρ₀ + 1) := by
      rw [mem_Icc]; constructor <;> linarith [(abs_lt.mp hρ1).1, (abs_lt.mp hρ1).2]
    have hρ0_mem : ρ₀ ∈ Icc (ρ₀ - 1) (ρ₀ + 1) := by rw [mem_Icc]; constructor <;> linarith
    have hpt : ∀ y ∈ Ω, ‖packet h z.1 (ρ • z.2.val) y - packet h z.1 (ρ₀ • z.2.val) y‖ ≤
        ε / (2 * (Real.sqrt (vol Ω) + 1)) := fun y hy => by
      have hd : dist (ρ, y) (ρ₀, y) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hρδ
      simpa [dist_eq_norm] using (hmap (ρ, y) ⟨hρ_mem, subset_closure hy⟩ (ρ₀, y) ⟨hρ0_mem, subset_closure hy⟩ hd).le
    rw [dist_eq_norm]
    have hsq : ‖packetLp hΩ h z.1 (ρ • z.2.val) - packetLp hΩ h z.1 (ρ₀ • z.2.val)‖ ^ 2 ≤
        (ε / (2 * (Real.sqrt (vol Ω) + 1))) ^ 2 * vol Ω := by
      have hnorm : ‖packetLp hΩ h z.1 (ρ • z.2.val) - packetLp hΩ h z.1 (ρ₀ • z.2.val)‖ ^ 2 =
          ∫ y in Ω, ‖packet h z.1 (ρ • z.2.val) y - packet h z.1 (ρ₀ • z.2.val) y‖ ^ 2 := by
        let v := packetLp hΩ h z.1 (ρ • z.2.val) - packetLp hΩ h z.1 (ρ₀ • z.2.val)
        have h1 : ‖v‖ ^ 2 = (inner ℂ v v).re := by
          rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
            Complex.ofReal_re]
        have hae : (v : Func d) =ᵐ[dx Ω] fun y =>
            packet h z.1 (ρ • z.2.val) y - packet h z.1 (ρ₀ • z.2.val) y :=
          (Lp.coeFn_sub _ _).trans ((packetLp_ae hΩ h z.1 _).sub (packetLp_ae hΩ h z.1 _))
        rw [h1, inner_pair, pair_congr hae hae]
        unfold pair dx
        have hmem : MemLp (fun y => packet h z.1 (ρ • z.2.val) y - packet h z.1 (ρ₀ • z.2.val) y)
            2 (volume.restrict Ω) :=
          (packet_memLp hΩ h z.1 _).sub (packet_memLp hΩ h z.1 _)
        have hint : Integrable (fun y => (packet h z.1 (ρ • z.2.val) y - packet h z.1 (ρ₀ • z.2.val) y) *
            conj (packet h z.1 (ρ • z.2.val) y - packet h z.1 (ρ₀ • z.2.val) y)) (volume.restrict Ω) :=
          hmem.integrable_mul hmem.star
        rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only
        rw [Complex.reCLM_apply, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [hnorm]
      have hmem : MemLp (fun y => packet h z.1 (ρ • z.2.val) y - packet h z.1 (ρ₀ • z.2.val) y)
          2 (volume.restrict Ω) :=
        (packet_memLp hΩ h z.1 _).sub (packet_memLp hΩ h z.1 _)
      have hint : Integrable (fun y => ‖packet h z.1 (ρ • z.2.val) y - packet h z.1 (ρ₀ • z.2.val) y‖ ^ 2)
          (volume.restrict Ω) := hmem.norm.integrable_sq
      have hvol_ne : volume Ω ≠ ⊤ := hΩ.2.2.2.1.measure_lt_top.ne
      calc
        (∫ y in Ω, ‖packet h z.1 (ρ • z.2.val) y - packet h z.1 (ρ₀ • z.2.val) y‖ ^ 2)
            ≤ ∫ _y in Ω, (ε / (2 * (Real.sqrt (vol Ω) + 1))) ^ 2 :=
              setIntegral_mono_on hint (integrableOn_const hvol_ne) hΩ.2.2.1.measurableSet
                fun y hy => pow_le_pow_left₀ (norm_nonneg _) (hpt y hy) 2
        _ = (ε / (2 * (Real.sqrt (vol Ω) + 1))) ^ 2 * vol Ω := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
    have hsqrt_le : ‖packetLp hΩ h z.1 (ρ • z.2.val) - packetLp hΩ h z.1 (ρ₀ • z.2.val)‖ ≤
        (ε / (2 * (Real.sqrt (vol Ω) + 1))) * Real.sqrt (vol Ω) := by
      have hvol0 : 0 ≤ vol Ω := measureReal_nonneg
      have hrhs : ((ε / (2 * (Real.sqrt (vol Ω) + 1))) * Real.sqrt (vol Ω)) ^ 2 =
          (ε / (2 * (Real.sqrt (vol Ω) + 1))) ^ 2 * vol Ω := by
        rw [mul_pow, Real.sq_sqrt hvol0]
      have hpos_r : 0 ≤ (ε / (2 * (Real.sqrt (vol Ω) + 1))) * Real.sqrt (vol Ω) := by positivity
      nlinarith [norm_nonneg (packetLp hΩ h z.1 (ρ • z.2.val) - packetLp hΩ h z.1 (ρ₀ • z.2.val))]
    have hlt : (ε / (2 * (Real.sqrt (vol Ω) + 1))) * Real.sqrt (vol Ω) < ε := by
      have h1 : Real.sqrt (vol Ω) < 2 * (Real.sqrt (vol Ω) + 1) := by linarith [Real.sqrt_nonneg (vol Ω)]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    exact hsqrt_le.trans_lt hlt
  rw [continuous_iff_continuousAt]
  intro ⟨ρ₀, t₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hc_t := Metric.continuousAt_iff.mp
    ((continuous_corr h hS (packetLp hΩ h z.1 (ρ₀ • z.2.val))).continuousAt (x := t₀))
    (ε / 2) (by positivity)
  obtain ⟨δ₁, hδ₁, ht_map⟩ := hc_t
  have hc_ρ := Metric.continuousAt_iff.mp (hpacket_cont.continuousAt (x := ρ₀))
    (ε / 8) (by positivity)
  obtain ⟨δ₂, hδ₂, hρ_map⟩ := hc_ρ
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ⟨ρ, t⟩ hdist => ?_⟩
  have ht_d : dist t t₀ < δ₁ := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hdist (min_le_left _ _))
  have hρ_d : dist ρ ρ₀ < δ₂ := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hdist (min_le_right _ _))
  let u1 := packetLp hΩ h z.1 (ρ • z.2.val)
  let u0 := packetLp hΩ h z.1 (ρ₀ • z.2.val)
  have hdu : ‖u1 - u0‖ < ε / 8 := by simpa [dist_eq_norm] using hρ_map hρ_d
  have hu1 : ‖u1‖ ≤ 1 := packetLp_norm_le_one hΩ hh z.1 _
  have hu0 : ‖u0‖ ≤ 1 := packetLp_norm_le_one hΩ hh z.1 _
  have hdiff_ρ : ‖corr h hS u1 t - corr h hS u0 t‖ ≤ 2 * ‖u1 - u0‖ := by
    unfold corr
    have hlin : inner ℂ u1 (unitary h hS t u1) - inner ℂ u0 (unitary h hS t u0) =
        inner ℂ (u1 - u0) (unitary h hS t u1) + inner ℂ u0 (unitary h hS t u1 - unitary h hS t u0) := by
      rw [inner_sub_left, inner_sub_right]; ring
    have hunit_sub : unitary h hS t u1 - unitary h hS t u0 = unitary h hS t (u1 - u0) := by
      unfold unitary lpPhase
      apply (hilbertBasis hS).repr.injective
      ext j
      simp [map_sub, mul_sub]
    rw [hlin, hunit_sub]
    refine (norm_add_le _ _).trans ?_
    have h1 := norm_inner_le_norm (𝕜 := ℂ) (u1 - u0) (unitary h hS t u1)
    have h2 := norm_inner_le_norm (𝕜 := ℂ) u0 (unitary h hS t (u1 - u0))
    rw [norm_unitary] at h1 h2
    nlinarith [norm_nonneg (u1 - u0)]
  rw [dist_eq_norm]
  have htri : ‖corr h hS u1 t - corr h hS u0 t₀‖ ≤
      ‖corr h hS u1 t - corr h hS u0 t‖ + ‖corr h hS u0 t - corr h hS u0 t₀‖ := by
    simpa using norm_sub_le_norm_sub_add_norm_sub (corr h hS u1 t) (corr h hS u0 t) (corr h hS u0 t₀)
  have ht_lt : ‖corr h hS u0 t - corr h hS u0 t₀‖ < ε / 2 := by simpa [dist_eq_norm] using ht_map ht_d
  linarith

/-- Joint continuity of `(ρ, t) ↦ corr0 h (ρ • v.val) t`. -/
private theorem continuous_corr0_rad (h : ℝ) (v : Dir d) :
    Continuous (fun q : ℝ × ℝ => corr0 h (q.1 • v.val) q.2) := by
  unfold corr0
  refine continuous_of_dominated (bound := fun ζ => gauss ζ ^ 2) ?_ ?_ (integrable_gauss_sq d) ?_
  · intro q
    exact ((Complex.continuous_ofReal.comp gauss_contDiff.continuous).pow 2 |>.mul
      (by fun_prop : Continuous fun ζ : V d =>
        Complex.exp (-Complex.I * ((q.2 * ‖q.1 • v.val + Real.sqrt h • ζ‖ ^ 2 / h : ℝ) : ℂ)))).aestronglyMeasurable
  · intro q
    refine Eventually.of_forall fun ζ => ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (gauss_pos _).le,
      show -Complex.I * ((q.2 * ‖q.1 • v.val + Real.sqrt h • ζ‖ ^ 2 / h : ℝ) : ℂ) =
        ((-(q.2 * ‖q.1 • v.val + Real.sqrt h • ζ‖ ^ 2 / h) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  · refine Eventually.of_forall fun ζ => ?_
    fun_prop

/-- General Fourier inversion for `∑' j, Φ (u - h * S.μ j) * packetWeight Ω h S thetaCut z j`
matching `R10DynFree.freeConv_eq_fourier_general` verbatim. -/
private theorem packetConv_eq_fourier_general (hΩ : Domain Ω) (hS : BasisFor Ω D σ S)
    {h : ℝ} (hh : 0 < h) (z : State d) (u : ℝ)
    {W : ℝ → ℂ} (hW_int : Integrable W volume)
    {Φ : ℝ → ℝ} (hΦ_bdd : ∃ M : ℝ, ∀ w : ℝ, |Φ w| ≤ M)
    (hΦ_eq : ∀ w : ℝ, (Φ w : ℂ) = ((2 * Real.pi)⁻¹ : ℂ) *
      ∫ t : ℝ, W t * Complex.exp (Complex.I * ((t * w : ℝ) : ℂ))) :
    ((∑' j, Φ (u - h * S.μ j) * packetWeight Ω h S thetaCut z j : ℝ) : ℂ) =
      ((2 * Real.pi)⁻¹ : ℂ) * ∫ t : ℝ, W t * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
        ∫ ρ in Ioi (0 : ℝ), ((thetaCut ρ * ρ ^ (d - 1) : ℝ) : ℂ) *
          corr h hS (packetLp hΩ h z.1 (ρ • z.2.val)) t := by
  obtain ⟨M, hM⟩ := hΦ_bdd
  obtain ⟨hpw_summ, _⟩ := summable_packetWeight_thetaCut hΩ hS hh z
  rw [Complex.ofReal_tsum]
  have hspec_ρ : ∀ ρ : ℝ,
      (∑' j, (Φ (u - h * S.μ j) : ℂ) *
        ((‖pair Ω (S.φ j).f (packet h z.1 (ρ • z.2.val))‖ ^ 2 : ℝ) : ℂ)) =
      ((2 * Real.pi)⁻¹ : ℂ) * ∫ t : ℝ, W t * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
        corr h hS (packetLp hΩ h z.1 (ρ • z.2.val)) t := by
    intro ρ
    have hinv := spectral_fourier_inversion h hS (packetLp hΩ h z.1 (ρ • z.2.val)) hW_int (h * u)
    have hhu : h * u / h = u := mul_div_cancel_left₀ u hh.ne'
    rw [hhu] at hinv
    have hlhs : (fun j => (Φ (u - h * S.μ j) : ℂ) *
          ((‖pair Ω (S.φ j).f (packet h z.1 (ρ • z.2.val))‖ ^ 2 : ℝ) : ℂ)) =
        fun j => ((2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ,
          Complex.exp (Complex.I * ((t * (u - h * S.μ j) : ℝ) : ℂ)) * W t) *
          ((‖coeff hS (packetLp hΩ h z.1 (ρ • z.2.val)) j‖ ^ 2 : ℝ) : ℂ) := by
      ext j
      rw [norm_coeff_packetLp_sq hΩ hS h z.1 (ρ • z.2.val) j, hΦ_eq]
      congr 2
      exact integral_congr_ae (Eventually.of_forall fun t => mul_comm _ _)
    rw [hlhs, hinv]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun t => by ring)
  have hterm_ρ_int : ∀ j : ℕ, Integrable (fun ρ : ℝ =>
      (Φ (u - h * S.μ j) : ℂ) *
        ((thetaCut ρ * ρ ^ (d - 1) * ‖pair Ω (S.φ j).f (packet h z.1 (ρ • z.2.val))‖ ^ 2 : ℝ) : ℂ))
      (volume.restrict (Ioi (0 : ℝ))) := fun j => by
    have hc : Continuous (fun ρ : ℝ =>
        thetaCut ρ * ρ ^ (d - 1) * ‖pair Ω (S.φ j).f (packet h z.1 (ρ • z.2.val))‖ ^ 2) :=
      (thetaCut_contDiff.continuous.mul (continuous_id.pow _)).mul
        (((continuous_pair_packet hΩ hS h j).comp (continuous_const.prodMk continuous_id)).norm.pow 2)
    have hcs : HasCompactSupport (fun ρ : ℝ =>
        thetaCut ρ * ρ ^ (d - 1) * ‖pair Ω (S.φ j).f (packet h z.1 (ρ • z.2.val))‖ ^ 2) :=
      (thetaCut_hasCompactSupport.mul_right).mul_right
    exact (Complex.ofRealCLM.integrable_comp (hc.integrable_of_hasCompactSupport hcs).integrableOn).const_mul _
  have hsumm_norm_ρ : Summable (fun j : ℕ => ∫ ρ in Ioi (0 : ℝ),
      ‖(Φ (u - h * S.μ j) : ℂ) *
        ((thetaCut ρ * ρ ^ (d - 1) * ‖pair Ω (S.φ j).f (packet h z.1 (ρ • z.2.val))‖ ^ 2 : ℝ) : ℂ)‖) := by
    refine (hpw_summ.mul_left M).of_nonneg_of_le (fun j => integral_nonneg fun _ => norm_nonneg _) fun j => ?_
    have heq : (∫ ρ in Ioi (0 : ℝ),
        ‖(Φ (u - h * S.μ j) : ℂ) *
          ((thetaCut ρ * ρ ^ (d - 1) * ‖pair Ω (S.φ j).f (packet h z.1 (ρ • z.2.val))‖ ^ 2 : ℝ) : ℂ)‖) =
        |Φ (u - h * S.μ j)| * packetWeight Ω h S thetaCut z j := by
      unfold packetWeight
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg (mul_nonneg (mul_nonneg (thetaCut_nonneg ρ) (pow_nonneg hρ.le _)) (sq_nonneg _))]
    rw [heq]
    exact mul_le_mul_of_nonneg_right (hM _) (packetWeight_thetaCut_le hΩ hS hh z j).1
  have hswap_j := MeasureTheory.integral_tsum_of_summable_integral_norm hterm_ρ_int hsumm_norm_ρ
  have hlhs_eq : (∑' j, ((Φ (u - h * S.μ j) * packetWeight Ω h S thetaCut z j : ℝ) : ℂ)) =
      ∫ ρ in Ioi (0 : ℝ), ((thetaCut ρ * ρ ^ (d - 1) : ℝ) : ℂ) *
        (((2 * Real.pi)⁻¹ : ℂ) * ∫ t : ℝ, W t * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
          corr h hS (packetLp hΩ h z.1 (ρ • z.2.val)) t) := by
    have h1 : (∑' j, ((Φ (u - h * S.μ j) * packetWeight Ω h S thetaCut z j : ℝ) : ℂ)) =
        ∑' j, ∫ ρ in Ioi (0 : ℝ), (Φ (u - h * S.μ j) : ℂ) *
          ((thetaCut ρ * ρ ^ (d - 1) * ‖pair Ω (S.φ j).f (packet h z.1 (ρ • z.2.val))‖ ^ 2 : ℝ) : ℂ) := by
      refine tsum_congr fun j => ?_
      unfold packetWeight
      rw [Complex.ofReal_mul, integral_const_mul]
      congr 1
      have hc : Continuous (fun ρ : ℝ =>
          thetaCut ρ * ρ ^ (d - 1) * ‖pair Ω (S.φ j).f (packet h z.1 (ρ • z.2.val))‖ ^ 2) :=
        (thetaCut_contDiff.continuous.mul (continuous_id.pow _)).mul
          (((continuous_pair_packet hΩ hS h j).comp (continuous_const.prodMk continuous_id)).norm.pow 2)
      have hcs : HasCompactSupport (fun ρ : ℝ =>
          thetaCut ρ * ρ ^ (d - 1) * ‖pair Ω (S.φ j).f (packet h z.1 (ρ • z.2.val))‖ ^ 2) :=
        (thetaCut_hasCompactSupport.mul_right).mul_right
      rw [← Complex.ofRealCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM
        (hc.integrable_of_hasCompactSupport hcs).integrableOn]
      rfl
    rw [h1, hswap_j]
    refine setIntegral_congr_fun measurableSet_Ioi fun ρ _ => ?_
    rw [← hspec_ρ ρ, ← tsum_mul_left]
    refine tsum_congr fun j => ?_
    push_cast; ring
  rw [hlhs_eq]
  have hcont_corr_prod := continuous_corr_packetLp hΩ hS hh z
  have hprod_int : Integrable (fun q : ℝ × ℝ =>
      ((thetaCut q.1 * q.1 ^ (d - 1) : ℝ) : ℂ) *
        (W q.2 * Complex.exp (Complex.I * ((q.2 * u : ℝ) : ℂ)) *
          corr h hS (packetLp hΩ h z.1 (q.1 • z.2.val)) q.2))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have hbound_int : Integrable (fun q : ℝ × ℝ =>
        ((Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => (2 ^ (d - 1) : ℝ)) q.1) * ‖W q.2‖)
        ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
      (((integrableOn_const (C := (2 ^ (d - 1) : ℝ))
          (by simp : volume (Icc (1 / 2 : ℝ) (3 / 2)) ≠ ⊤)).integrable_indicator measurableSet_Icc).integrableOn).mul_prod
        hW_int.norm
    have hmeas : AEStronglyMeasurable (fun q : ℝ × ℝ =>
        ((thetaCut q.1 * q.1 ^ (d - 1) : ℝ) : ℂ) *
          (W q.2 * Complex.exp (Complex.I * ((q.2 * u : ℝ) : ℂ)) *
            corr h hS (packetLp hΩ h z.1 (q.1 • z.2.val)) q.2))
        ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
      have hm1 : AEStronglyMeasurable (fun q : ℝ × ℝ => ((thetaCut q.1 * q.1 ^ (d - 1) : ℝ) : ℂ))
          ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
        (Complex.continuous_ofReal.comp ((thetaCut_contDiff.continuous.mul (continuous_id.pow _)).comp continuous_fst)).aestronglyMeasurable
      have hm2 : AEStronglyMeasurable (fun q : ℝ × ℝ => W q.2)
          ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
        hW_int.aestronglyMeasurable.comp_snd
      have hm3 : AEStronglyMeasurable (fun q : ℝ × ℝ =>
          Complex.exp (Complex.I * ((q.2 * u : ℝ) : ℂ)) *
            corr h hS (packetLp hΩ h z.1 (q.1 • z.2.val)) q.2)
          ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
        ((by fun_prop : Continuous fun q : ℝ × ℝ =>
          Complex.exp (Complex.I * ((q.2 * u : ℝ) : ℂ))).mul hcont_corr_prod).aestronglyMeasurable
      have heq : (fun q : ℝ × ℝ => ((thetaCut q.1 * q.1 ^ (d - 1) : ℝ) : ℂ) *
            (W q.2 * Complex.exp (Complex.I * ((q.2 * u : ℝ) : ℂ)) *
              corr h hS (packetLp hΩ h z.1 (q.1 • z.2.val)) q.2)) =
          fun q => ((thetaCut q.1 * q.1 ^ (d - 1) : ℝ) : ℂ) *
            (W q.2 * (Complex.exp (Complex.I * ((q.2 * u : ℝ) : ℂ)) *
              corr h hS (packetLp hΩ h z.1 (q.1 • z.2.val)) q.2)) := by
        ext q; ring
      rw [heq]
      exact hm1.mul (hm2.mul hm3)
    refine hbound_int.mono' hmeas ?_
    have hae_fst : ∀ᵐ q : ℝ × ℝ ∂((volume.restrict (Ioi (0 : ℝ))).prod volume), 0 < q.1 := by
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_fst)]
      exact (ae_restrict_mem measurableSet_Ioi).mono fun ρ hρ => Eventually.of_forall fun _ => hρ
    refine hae_fst.mono fun q hρ => ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (thetaCut_nonneg q.1) (pow_nonneg hρ.le _)),
      show Complex.I * ((q.2 * u : ℝ) : ℂ) = ((q.2 * u : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    have hcorr1 : ‖corr h hS (packetLp hΩ h z.1 (q.1 • z.2.val)) q.2‖ ≤ 1 := by
      refine (norm_corr_le h hS _ q.2).trans ?_
      have h1 := packetLp_norm_le_one hΩ hh z.1 (q.1 • z.2.val)
      nlinarith [norm_nonneg (packetLp hΩ h z.1 (q.1 • z.2.val))]
    have hθ_le : thetaCut q.1 * q.1 ^ (d - 1) ≤
        (Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => (2 ^ (d - 1) : ℝ)) q.1 := by
      by_cases hmem : q.1 ∈ Icc (1 / 2 : ℝ) (3 / 2)
      · rw [indicator_of_mem hmem]
        have := mul_le_mul (thetaCut_le_one q.1)
          (pow_le_pow_left₀ (by linarith [hmem.1]) (by linarith [hmem.2] : q.1 ≤ 2) (d - 1))
          (pow_nonneg (by linarith [hmem.1]) _) zero_le_one
        linarith
      · rw [indicator_of_notMem hmem,
          thetaCut_eq_zero_of_notMem_Ioo (fun hm => hmem ⟨hm.1.le, hm.2.le⟩), zero_mul]
    calc
      thetaCut q.1 * q.1 ^ (d - 1) * (‖W q.2‖ * ‖corr h hS (packetLp hΩ h z.1 (q.1 • z.2.val)) q.2‖)
          ≤ thetaCut q.1 * q.1 ^ (d - 1) * (‖W q.2‖ * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcorr1 (norm_nonneg _))
              (mul_nonneg (thetaCut_nonneg q.1) (pow_nonneg hρ.le _))
      _ = thetaCut q.1 * q.1 ^ (d - 1) * ‖W q.2‖ := by rw [mul_one]
      _ ≤ (Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => (2 ^ (d - 1) : ℝ)) q.1 * ‖W q.2‖ :=
            mul_le_mul_of_nonneg_right hθ_le (norm_nonneg _)
  have hpull : (∫ ρ in Ioi (0 : ℝ), ((thetaCut ρ * ρ ^ (d - 1) : ℝ) : ℂ) *
        (((2 * Real.pi)⁻¹ : ℂ) * ∫ t : ℝ, W t * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
          corr h hS (packetLp hΩ h z.1 (ρ • z.2.val)) t)) =
      ((2 * Real.pi)⁻¹ : ℂ) * ∫ ρ in Ioi (0 : ℝ), ∫ t : ℝ,
        ((thetaCut ρ * ρ ^ (d - 1) : ℝ) : ℂ) *
          (W t * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
            corr h hS (packetLp hΩ h z.1 (ρ • z.2.val)) t) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun ρ _ => ?_
    rw [← mul_assoc, mul_comm ((thetaCut ρ * ρ ^ (d - 1) : ℝ) : ℂ) ((2 * Real.pi)⁻¹ : ℂ),
      mul_assoc, integral_const_mul]
  rw [hpull, MeasureTheory.integral_integral_swap hprod_int]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun ρ _ => ?_
  ring

private theorem continuous_and_bound_rad_integral (d : ℕ)
    {f : ℝ × ℝ → ℂ} (hf_cont : Continuous f) (hf_le : ∀ ρ t : ℝ, ‖f (ρ, t)‖ ≤ 1) :
    Continuous (fun t : ℝ => ∫ ρ in Ioi (0 : ℝ), ((thetaCut ρ * ρ ^ (d - 1) : ℝ) : ℂ) * f (ρ, t)) ∧
    ∀ t : ℝ, ‖∫ ρ in Ioi (0 : ℝ), ((thetaCut ρ * ρ ^ (d - 1) : ℝ) : ℂ) * f (ρ, t)‖ ≤ 2 ^ (d - 1) := by
  have hind_int : IntegrableOn (fun ρ : ℝ => (Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => (2 ^ (d - 1) : ℝ)) ρ)
      (Ioi (0 : ℝ)) volume :=
    ((integrableOn_const (C := (2 ^ (d - 1) : ℝ))
      (by simp : volume (Icc (1 / 2 : ℝ) (3 / 2)) ≠ ⊤)).integrable_indicator measurableSet_Icc).integrableOn
  have hind_le : (∫ ρ in Ioi (0 : ℝ), (Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => (2 ^ (d - 1) : ℝ)) ρ) ≤
      2 ^ (d - 1) := by
    calc
      (∫ ρ in Ioi (0 : ℝ), (Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => (2 ^ (d - 1) : ℝ)) ρ)
          ≤ ∫ ρ : ℝ, (Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => (2 ^ (d - 1) : ℝ)) ρ :=
            setIntegral_le_integral
              ((integrableOn_const (C := (2 ^ (d - 1) : ℝ))
                (by simp : volume (Icc (1 / 2 : ℝ) (3 / 2)) ≠ ⊤)).integrable_indicator measurableSet_Icc)
              (Eventually.of_forall fun ρ => indicator_nonneg (fun _ _ => by positivity) ρ)
      _ = 2 ^ (d - 1) := by
            rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc_of_le (by norm_num)]
            norm_num
  have hθ_pt : ∀ ρ : ℝ, 0 < ρ → thetaCut ρ * ρ ^ (d - 1) ≤
      (Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => (2 ^ (d - 1) : ℝ)) ρ := fun ρ hρ => by
    by_cases hmem : ρ ∈ Icc (1 / 2 : ℝ) (3 / 2)
    · rw [indicator_of_mem hmem]
      have := mul_le_mul (thetaCut_le_one ρ)
        (pow_le_pow_left₀ (by linarith [hmem.1]) (by linarith [hmem.2] : ρ ≤ 2) (d - 1))
        (pow_nonneg (by linarith [hmem.1]) _) zero_le_one
      linarith
    · rw [indicator_of_notMem hmem,
        thetaCut_eq_zero_of_notMem_Ioo (fun hm => hmem ⟨hm.1.le, hm.2.le⟩), zero_mul]
  have hpt : ∀ (t ρ : ℝ), 0 < ρ →
      ‖((thetaCut ρ * ρ ^ (d - 1) : ℝ) : ℂ) * f (ρ, t)‖ ≤
        (Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => (2 ^ (d - 1) : ℝ)) ρ := fun t ρ hρ => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (thetaCut_nonneg ρ) (pow_nonneg hρ.le _))]
    exact (mul_le_mul_of_nonneg_left (hf_le ρ t) (mul_nonneg (thetaCut_nonneg ρ) (pow_nonneg hρ.le _))).trans
      (by rw [mul_one]; exact hθ_pt ρ hρ)
  constructor
  · refine continuous_of_dominated
      (F := fun t ρ => ((thetaCut ρ * ρ ^ (d - 1) : ℝ) : ℂ) * f (ρ, t))
      (bound := fun ρ => (Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => (2 ^ (d - 1) : ℝ)) ρ)
      ?_ ?_ hind_int ?_
    · intro t
      exact ((Complex.continuous_ofReal.comp (thetaCut_contDiff.continuous.mul (continuous_id.pow _))).mul
        (hf_cont.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
    · intro t
      exact (ae_restrict_mem measurableSet_Ioi).mono fun ρ hρ => hpt t ρ hρ
    · refine Eventually.of_forall fun ρ => ?_
      exact continuous_const.mul (hf_cont.comp (continuous_const.prodMk continuous_id))
  · intro t
    refine (norm_integral_le_integral_norm _).trans
      ((setIntegral_mono_on ?_ hind_int measurableSet_Ioi fun ρ hρ => hpt t ρ hρ).trans hind_le)
    refine hind_int.mono'
      ((Complex.continuous_ofReal.comp (thetaCut_contDiff.continuous.mul (continuous_id.pow _))).mul
        (hf_cont.comp (continuous_id.prodMk continuous_const))).norm.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun ρ hρ => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hpt t ρ hρ

/-- Universal Fourier comparison helper: if `A, B : ℝ` have Fourier representations with
the same integrable window `W` supported in `[-T, T]` and autocorrelations `corr` vs `corr0`,
then `|A - B| ≤ (2π)⁻¹ * (∫ t, ‖W t‖) * 2^(d - 1) * δ`. -/
private theorem packet_free_fourier_diff_le (hΩ : Domain Ω) (hS : BasisFor Ω D σ S)
    {h T δ : ℝ} (hh : 0 < h) (hδ : 0 ≤ δ) (z : State d) (u : ℝ)
    {W : ℝ → ℂ} (hW_int : Integrable W volume) (hW_supp : ∀ t : ℝ, T < |t| → W t = 0)
    {A B : ℝ}
    (hA : (A : ℂ) = ((2 * Real.pi)⁻¹ : ℂ) * ∫ t : ℝ, W t * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
      ∫ ρ in Ioi (0 : ℝ), ((thetaCut ρ * ρ ^ (d - 1) : ℝ) : ℂ) *
        corr h hS (packetLp hΩ h z.1 (ρ • z.2.val)) t)
    (hB : (B : ℂ) = ((2 * Real.pi)⁻¹ : ℂ) * ∫ t : ℝ, W t * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
      ∫ ρ in Ioi (0 : ℝ), ((thetaCut ρ * ρ ^ (d - 1) : ℝ) : ℂ) * corr0 h (ρ • z.2.val) t)
    (hcorr : ∀ ρ ∈ Icc (1 / 2 : ℝ) (3 / 2), ∀ t : ℝ, |t| ≤ T →
      ‖corr h hS (packetLp hΩ h z.1 (ρ • z.2.val)) t - corr0 h (ρ • z.2.val) t‖ ≤ δ) :
    |A - B| ≤ (2 * Real.pi)⁻¹ * (∫ t : ℝ, ‖W t‖) * 2 ^ (d - 1) * δ := by
  have hc1 := continuous_corr_packetLp hΩ hS hh z
  have hc0 := continuous_corr0_rad h z.2
  have hind_int : IntegrableOn (fun ρ : ℝ => (Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => (2 ^ (d - 1) : ℝ)) ρ)
      (Ioi (0 : ℝ)) volume :=
    ((integrableOn_const (C := (2 ^ (d - 1) : ℝ))
      (by simp : volume (Icc (1 / 2 : ℝ) (3 / 2)) ≠ ⊤)).integrable_indicator measurableSet_Icc).integrableOn
  have hind_le : (∫ ρ in Ioi (0 : ℝ), (Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => (2 ^ (d - 1) : ℝ)) ρ) ≤
      2 ^ (d - 1) := by
    calc
      (∫ ρ in Ioi (0 : ℝ), (Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => (2 ^ (d - 1) : ℝ)) ρ)
          ≤ ∫ ρ : ℝ, (Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => (2 ^ (d - 1) : ℝ)) ρ :=
            setIntegral_le_integral
              ((integrableOn_const (C := (2 ^ (d - 1) : ℝ))
                (by simp : volume (Icc (1 / 2 : ℝ) (3 / 2)) ≠ ⊤)).integrable_indicator measurableSet_Icc)
              (Eventually.of_forall fun ρ => indicator_nonneg (fun _ _ => by positivity) ρ)
      _ = 2 ^ (d - 1) := by
            rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc_of_le (by norm_num)]
            norm_num
  have hθ_pt : ∀ ρ : ℝ, 0 < ρ → thetaCut ρ * ρ ^ (d - 1) ≤
      (Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => (2 ^ (d - 1) : ℝ)) ρ := fun ρ hρ => by
    by_cases hmem : ρ ∈ Icc (1 / 2 : ℝ) (3 / 2)
    · rw [indicator_of_mem hmem]
      have := mul_le_mul (thetaCut_le_one ρ)
        (pow_le_pow_left₀ (by linarith [hmem.1]) (by linarith [hmem.2] : ρ ≤ 2) (d - 1))
        (pow_nonneg (by linarith [hmem.1]) _) zero_le_one
      linarith
    · rw [indicator_of_notMem hmem,
        thetaCut_eq_zero_of_notMem_Ioo (fun hm => hmem ⟨hm.1.le, hm.2.le⟩), zero_mul]
  have hcorr1_le : ∀ (ρ t : ℝ), ‖corr h hS (packetLp hΩ h z.1 (ρ • z.2.val)) t‖ ≤ 1 := fun ρ t => by
    refine (norm_corr_le h hS _ t).trans ?_
    have hle1 := packetLp_norm_le_one hΩ hh z.1 (ρ • z.2.val)
    have hnn := norm_nonneg (packetLp hΩ h z.1 (ρ • z.2.val))
    rw [sq]
    exact (mul_le_of_le_one_left hnn hle1).trans hle1
  let I1 : ℝ → ℂ := fun t => ∫ ρ in Ioi (0 : ℝ), ((thetaCut ρ * ρ ^ (d - 1) : ℝ) : ℂ) *
      corr h hS (packetLp hΩ h z.1 (ρ • z.2.val)) t
  let I0 : ℝ → ℂ := fun t => ∫ ρ in Ioi (0 : ℝ), ((thetaCut ρ * ρ ^ (d - 1) : ℝ) : ℂ) *
      corr0 h (ρ • z.2.val) t
  obtain ⟨hI1_cont, hI1_bdd⟩ := continuous_and_bound_rad_integral d hc1 hcorr1_le
  obtain ⟨hI0_cont, hI0_bdd⟩ := continuous_and_bound_rad_integral d hc0 (fun ρ t => norm_corr0_le_one h (ρ • z.2.val) t)
  have houter1_int : Integrable (fun t : ℝ => W t * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * I1 t) volume := by
    refine (hW_int.norm.mul_const (2 ^ (d - 1) : ℝ)).mono'
      ((hW_int.aestronglyMeasurable.mul (by fun_prop : Continuous fun t : ℝ =>
        Complex.exp (Complex.I * ((t * u : ℝ) : ℂ))).aestronglyMeasurable).mul hI1_cont.aestronglyMeasurable)
      (Eventually.of_forall fun t => ?_)
    rw [norm_mul, norm_mul, show Complex.I * ((t * u : ℝ) : ℂ) = ((t * u : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact mul_le_mul_of_nonneg_left (hI1_bdd t) (norm_nonneg _)
  have houter0_int : Integrable (fun t : ℝ => W t * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * I0 t) volume := by
    refine (hW_int.norm.mul_const (2 ^ (d - 1) : ℝ)).mono'
      ((hW_int.aestronglyMeasurable.mul (by fun_prop : Continuous fun t : ℝ =>
        Complex.exp (Complex.I * ((t * u : ℝ) : ℂ))).aestronglyMeasurable).mul hI0_cont.aestronglyMeasurable)
      (Eventually.of_forall fun t => ?_)
    rw [norm_mul, norm_mul, show Complex.I * ((t * u : ℝ) : ℂ) = ((t * u : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact mul_le_mul_of_nonneg_left (hI0_bdd t) (norm_nonneg _)
  have hdiff_pt : ∀ t : ℝ, ‖W t * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * (I1 t - I0 t)‖ ≤
      ‖W t‖ * (2 ^ (d - 1) * δ) := by
    intro t
    by_cases ht : |t| ≤ T
    · rw [norm_mul, norm_mul, show Complex.I * ((t * u : ℝ) : ℂ) = ((t * u : ℝ) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have hsub_eq : I1 t - I0 t = ∫ ρ in Ioi (0 : ℝ), ((thetaCut ρ * ρ ^ (d - 1) : ℝ) : ℂ) *
          (corr h hS (packetLp hΩ h z.1 (ρ • z.2.val)) t - corr0 h (ρ • z.2.val) t) := by
        have hi1 : IntegrableOn (fun ρ : ℝ => ((thetaCut ρ * ρ ^ (d - 1) : ℝ) : ℂ) *
            corr h hS (packetLp hΩ h z.1 (ρ • z.2.val)) t) (Ioi (0 : ℝ)) volume :=
          hind_int.mono' ((Complex.continuous_ofReal.comp (thetaCut_contDiff.continuous.mul (continuous_id.pow _))).mul
            (hc1.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
            ((ae_restrict_mem measurableSet_Ioi).mono fun ρ hρ => by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (thetaCut_nonneg ρ) (pow_nonneg hρ.le _))]
              have h1 : ‖corr h hS (packetLp hΩ h z.1 (ρ • z.2.val)) t‖ ≤ 1 := by
                refine (norm_corr_le h hS _ t).trans ?_
                have := packetLp_norm_le_one hΩ hh z.1 (ρ • z.2.val)
                nlinarith [norm_nonneg (packetLp hΩ h z.1 (ρ • z.2.val))]
              exact (mul_le_mul_of_nonneg_left h1 (mul_nonneg (thetaCut_nonneg ρ) (pow_nonneg hρ.le _))).trans
                (by rw [mul_one]; exact hθ_pt ρ hρ))
        have hi0 : IntegrableOn (fun ρ : ℝ => ((thetaCut ρ * ρ ^ (d - 1) : ℝ) : ℂ) *
            corr0 h (ρ • z.2.val) t) (Ioi (0 : ℝ)) volume :=
          hind_int.mono' ((Complex.continuous_ofReal.comp (thetaCut_contDiff.continuous.mul (continuous_id.pow _))).mul
            (hc0.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
            ((ae_restrict_mem measurableSet_Ioi).mono fun ρ hρ => by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (thetaCut_nonneg ρ) (pow_nonneg hρ.le _))]
              exact (mul_le_mul_of_nonneg_left (norm_corr0_le_one h (ρ • z.2.val) t)
                (mul_nonneg (thetaCut_nonneg ρ) (pow_nonneg hρ.le _))).trans
                (by rw [mul_one]; exact hθ_pt ρ hρ))
        dsimp only [I1, I0]
        rw [← integral_sub hi1 hi0]
        exact setIntegral_congr_fun measurableSet_Ioi fun ρ _ => by ring
      rw [hsub_eq]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hdom : IntegrableOn (fun ρ : ℝ => (Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => (2 ^ (d - 1) : ℝ)) ρ * δ)
          (Ioi (0 : ℝ)) volume := hind_int.mul_const δ
      have hle_pt : ∀ ρ ∈ Ioi (0 : ℝ), ‖((thetaCut ρ * ρ ^ (d - 1) : ℝ) : ℂ) *
          (corr h hS (packetLp hΩ h z.1 (ρ • z.2.val)) t - corr0 h (ρ • z.2.val) t)‖ ≤
          (Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => (2 ^ (d - 1) : ℝ)) ρ * δ := by
        intro ρ hρ
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (thetaCut_nonneg ρ) (pow_nonneg hρ.le _))]
        by_cases hmem : ρ ∈ Icc (1 / 2 : ℝ) (3 / 2)
        · exact mul_le_mul (hθ_pt ρ hρ) (hcorr ρ hmem t ht) (norm_nonneg _)
            (indicator_nonneg (fun _ _ => by positivity) ρ)
        · rw [thetaCut_eq_zero_of_notMem_Ioo (fun hm => hmem ⟨hm.1.le, hm.2.le⟩), zero_mul, zero_mul,
            indicator_of_notMem hmem, zero_mul]
      have hint_sub : IntegrableOn (fun ρ : ℝ => ‖((thetaCut ρ * ρ ^ (d - 1) : ℝ) : ℂ) *
          (corr h hS (packetLp hΩ h z.1 (ρ • z.2.val)) t - corr0 h (ρ • z.2.val) t)‖) (Ioi (0 : ℝ)) volume :=
        hdom.mono' ((Complex.continuous_ofReal.comp (thetaCut_contDiff.continuous.mul (continuous_id.pow _))).mul
          ((hc1.comp (continuous_id.prodMk continuous_const)).sub
            (hc0.comp (continuous_id.prodMk continuous_const)))).norm.aestronglyMeasurable
          ((ae_restrict_mem measurableSet_Ioi).mono fun ρ hρ => by
            rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hle_pt ρ hρ)
      calc
        (∫ ρ in Ioi (0 : ℝ), ‖((thetaCut ρ * ρ ^ (d - 1) : ℝ) : ℂ) *
            (corr h hS (packetLp hΩ h z.1 (ρ • z.2.val)) t - corr0 h (ρ • z.2.val) t)‖)
            ≤ ∫ ρ in Ioi (0 : ℝ), (Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => (2 ^ (d - 1) : ℝ)) ρ * δ :=
              setIntegral_mono_on hint_sub hdom measurableSet_Ioi hle_pt
        _ = (∫ ρ in Ioi (0 : ℝ), (Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ => (2 ^ (d - 1) : ℝ)) ρ) * δ :=
              integral_mul_const _ _
        _ ≤ 2 ^ (d - 1) * δ := mul_le_mul_of_nonneg_right hind_le hδ
    · push Not at ht
      rw [hW_supp t ht, zero_mul, zero_mul, norm_zero, zero_mul]
  have hsubC : ((A - B : ℝ) : ℂ) = ((2 * Real.pi)⁻¹ : ℂ) *
      ∫ t : ℝ, W t * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * (I1 t - I0 t) := by
    rw [Complex.ofReal_sub, hA, hB, ← mul_sub, ← integral_sub houter1_int houter0_int]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun t => by ring)
  have hnorm_eq : |A - B| = ‖((A - B : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq, hsubC, norm_mul, show ‖((2 * Real.pi)⁻¹ : ℂ)‖ = (2 * Real.pi)⁻¹ by
    rw [norm_inv, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]]
  have hbound_int : (∫ t : ℝ, ‖W t * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * (I1 t - I0 t)‖) ≤
      (∫ t : ℝ, ‖W t‖) * (2 ^ (d - 1) * δ) := by
    calc
      (∫ t : ℝ, ‖W t * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * (I1 t - I0 t)‖)
          ≤ ∫ t : ℝ, ‖W t‖ * (2 ^ (d - 1) * δ) :=
            integral_mono (houter1_int.sub houter0_int |>.congr (Eventually.of_forall fun t => by
              dsimp only [Pi.sub_apply]; ring)).norm
              (hW_int.norm.mul_const _) hdiff_pt
      _ = (∫ t : ℝ, ‖W t‖) * (2 ^ (d - 1) * δ) := integral_mul_const _ _
  calc
    (2 * Real.pi)⁻¹ * ‖∫ t : ℝ, W t * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * (I1 t - I0 t)‖
        ≤ (2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖W t * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * (I1 t - I0 t)‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ ≤ (2 * Real.pi)⁻¹ * ((∫ t : ℝ, ‖W t‖) * (2 ^ (d - 1) * δ)) :=
          mul_le_mul_of_nonneg_left hbound_int (by positivity)
    _ = (2 * Real.pi)⁻¹ * (∫ t : ℝ, ‖W t‖) * 2 ^ (d - 1) * δ := by ring

/-- Comparison of `packetConvK` against `freeConvK` from an autocorrelation bound on `|t| ≤ T`. -/
theorem packetConvK_sub_freeConvK_le (hΩ : Domain Ω) (hS : BasisFor Ω D σ S)
    {h T δ : ℝ} (hh : 0 < h) (hT : 0 < T) (hδ : 0 ≤ δ) (z : State d) (u : ℝ)
    (hcorr : ∀ ρ ∈ Icc (1 / 2 : ℝ) (3 / 2), ∀ t : ℝ, |t| ≤ T →
      ‖corr h hS (packetLp hΩ h z.1 (ρ • z.2.val)) t - corr0 h (ρ • z.2.val) t‖ ≤ δ) :
    |packetConvK Ω h S T z u - freeConvK d h T z.2 u| ≤ 2 ^ d * T * δ := by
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
  have hΦ_bdd : ∃ M : ℝ, ∀ w : ℝ, |kT T w| ≤ M := by
    obtain ⟨C, _, hC⟩ := ker_decay 0
    refine ⟨T * C, fun w => ?_⟩
    rw [abs_of_nonneg (kT_nonneg hT.le w), kT]
    have := hC (T * w); simp only [pow_zero, div_one] at this
    exact mul_le_mul_of_nonneg_left this hT.le
  have hp := packetConv_eq_fourier_general hΩ hS hh z u hW_int hΦ_bdd (fun w => by
    rw [kT_eq_fourier hT w]; congr 1
    exact integral_congr_ae (Eventually.of_forall fun t => mul_comm _ _))
  have hf := freeConvK_eq_fourier (d := d) (h := h) hT z.2 u
  have hbase := packet_free_fourier_diff_le hΩ hS hh hδ z u hW_int hW_supp hp hf hcorr
  have hW_L1 : (∫ t : ℝ, ‖(kHat (t / T) : ℂ)‖) ≤ 2 * T := by
    have hdom : Integrable (fun t : ℝ => (Icc (-T) T).indicator (fun _ => (1 : ℝ)) t) volume :=
      (integrableOn_const (C := (1 : ℝ)) (by simp : volume (Icc (-T) T) ≠ ⊤)).integrable_indicator measurableSet_Icc
    calc
      (∫ t : ℝ, ‖(kHat (t / T) : ℂ)‖)
          ≤ ∫ t : ℝ, (Icc (-T) T).indicator (fun _ => (1 : ℝ)) t := by
            refine integral_mono hW_int.norm hdom fun t => ?_
            by_cases hm : t ∈ Icc (-T) T
            · rw [indicator_of_mem hm, Complex.norm_real, Real.norm_of_nonneg (kHat_nonneg _)]
              exact kHat_le_one _
            · rw [indicator_of_notMem hm]
              have habs : T < |t| := by
                rw [mem_Icc, not_and_or, not_le, not_le] at hm
                rcases hm with h1 | h2
                · rw [abs_of_neg (by linarith)]; linarith
                · rw [abs_of_pos (by linarith)]; linarith
              rw [hW_supp t habs, norm_zero]
      _ = 2 * T := by
            rw [integral_indicator measurableSet_Icc, setIntegral_const,
              Real.volume_real_Icc_of_le (by linarith : -T ≤ T)]
            ring
  have h2pi : (2 * Real.pi)⁻¹ * 2 ≤ 1 := by
    rw [← div_eq_inv_mul, div_le_one (by positivity)]; linarith [Real.pi_gt_three]
  have hpow_le : (2 : ℝ) ^ (d - 1) ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) (Nat.sub_le d 1)
  calc
    |packetConvK Ω h S T z u - freeConvK d h T z.2 u|
        ≤ (2 * Real.pi)⁻¹ * (∫ t : ℝ, ‖(kHat (t / T) : ℂ)‖) * 2 ^ (d - 1) * δ := hbase
    _ ≤ (2 * Real.pi)⁻¹ * (2 * T) * 2 ^ (d - 1) * δ := by
          gcongr
    _ = ((2 * Real.pi)⁻¹ * 2) * 2 ^ (d - 1) * T * δ := by ring
    _ ≤ 1 * 2 ^ d * T * δ := by gcongr
    _ = 2 ^ d * T * δ := by ring

/-- Comparison of `packetConvF ... T - packetConvF ... s₀` against `freeConvDiff`
from an autocorrelation bound on `|t| ≤ T`. -/
theorem packetConvF_sub_freeConvDiff_le (hΩ : Domain Ω) (hS : BasisFor Ω D σ S) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {h T s₀ δ : ℝ}, 0 < h → 0 < s₀ → s₀ ≤ T → 0 ≤ δ →
        ∀ (z : State d) (u : ℝ),
          (∀ ρ ∈ Icc (1 / 2 : ℝ) (3 / 2), ∀ t : ℝ, |t| ≤ T →
            ‖corr h hS (packetLp hΩ h z.1 (ρ • z.2.val)) t - corr0 h (ρ • z.2.val) t‖ ≤ δ) →
          |(packetConvF Ω h S T z u - packetConvF Ω h S s₀ z u) - freeConvDiff d h T s₀ z.2 u| ≤
            C * (1 + Real.log (T / s₀)) * δ := by
  obtain ⟨Cdiff, hCdiff0, hdiff_L1⟩ := diffHat_integrable_and_L1
  refine ⟨Cdiff * 2 ^ d + 1, by positivity, fun {h T s₀ δ} hh hs hle hδ z u hcorr => ?_⟩
  have hT : 0 < T := hs.trans_le hle
  obtain ⟨hW_int, hW_L1⟩ := hdiff_L1 hs hle
  have hW_supp : ∀ t : ℝ, T < |t| → diffHat T s₀ t = 0 := fun t ht =>
    diffHat_eq_zero_of_abs_ge hT hs hle (by linarith)
  have hΦ_bdd : ∃ M : ℝ, ∀ w : ℝ, |FT T w - FT s₀ w| ≤ M := by
    refine ⟨2, fun w => ?_⟩
    rw [abs_le]; constructor <;>
      linarith [FT_nonneg hT.le w, FT_le_one hT w, FT_nonneg hs.le w, FT_le_one hs w]
  have hp_sub : packetConvF Ω h S T z u - packetConvF Ω h S s₀ z u =
      ∑' j, (FT T (u - h * S.μ j) - FT s₀ (u - h * S.μ j)) * packetWeight Ω h S thetaCut z j := by
    obtain ⟨hpw_summ, _⟩ := summable_packetWeight_thetaCut hΩ hS hh z
    have hs1 : Summable (fun j => FT T (u - h * S.μ j) * packetWeight Ω h S thetaCut z j) :=
      hpw_summ.of_nonneg_of_le (fun j => mul_nonneg (FT_nonneg hT.le _) (packetWeight_thetaCut_le hΩ hS hh z j).1)
        (fun j => by simpa using mul_le_mul_of_nonneg_right (FT_le_one hT _) (packetWeight_thetaCut_le hΩ hS hh z j).1)
    have hs2 : Summable (fun j => FT s₀ (u - h * S.μ j) * packetWeight Ω h S thetaCut z j) :=
      hpw_summ.of_nonneg_of_le (fun j => mul_nonneg (FT_nonneg hs.le _) (packetWeight_thetaCut_le hΩ hS hh z j).1)
        (fun j => by simpa using mul_le_mul_of_nonneg_right (FT_le_one hs _) (packetWeight_thetaCut_le hΩ hS hh z j).1)
    unfold packetConvF
    rw [← hs1.tsum_sub hs2]
    exact tsum_congr fun j => by ring
  have hp := packetConv_eq_fourier_general hΩ hS hh z u hW_int hΦ_bdd (fun w => by
    rw [FT_sub_FT_eq_fourier hs hle w]; congr 1
    exact integral_congr_ae (Eventually.of_forall fun t => mul_comm _ _))
  rw [← hp_sub] at hp
  have hf := freeConvDiff_eq_fourier (d := d) (h := h) hs hle z.2 u
  have hbase := packet_free_fourier_diff_le hΩ hS hh hδ z u hW_int hW_supp hp hf hcorr
  have hlog0 : 0 ≤ Real.log (T / s₀) := Real.log_nonneg ((one_le_div hs).mpr hle)
  have hpi : (2 * Real.pi)⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]; right; linarith [Real.pi_gt_three]
  have hpow_le : (2 : ℝ) ^ (d - 1) ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) (Nat.sub_le d 1)
  calc
    |(packetConvF Ω h S T z u - packetConvF Ω h S s₀ z u) - freeConvDiff d h T s₀ z.2 u|
        ≤ (2 * Real.pi)⁻¹ * (∫ t : ℝ, ‖diffHat T s₀ t‖) * 2 ^ (d - 1) * δ := hbase
    _ ≤ 1 * (Cdiff * (1 + Real.log (T / s₀))) * 2 ^ d * δ := by
          gcongr
    _ = (Cdiff * 2 ^ d) * (1 + Real.log (T / s₀)) * δ := by ring
    _ ≤ (Cdiff * 2 ^ d + 1) * (1 + Real.log (T / s₀)) * δ := by
          have h1 : 0 ≤ (1 + Real.log (T / s₀)) * δ := by positivity
          nlinarith

/-! ## Section 4: Section 13 Assembly (`ShortTimeExpansion` + `PacketComparison` → `TheoremC` & `ReflectedGrid`) -/

/-- Short-time spectral expansion interface (Section 12, Proposition `thm:short`, Eq. `eq:short`)
for a pure wall `w` on a smooth domain `Ω`. -/
def ShortTimeExpansion (Ω : Set (V d)) (w : Wall) (S : Spectrum d) : Prop :=
  ∃ (s₀ h₀ C : ℝ), 0 < s₀ ∧ 0 < h₀ ∧ 0 ≤ C ∧
    ∀ h : ℝ, 0 < h → h ≤ h₀ →
      (∀ E ∈ Icc (7 / 8 : ℝ) (9 / 8),
        |totalConvK h S s₀ (E / h) -
          ((d : ℝ) / 2) * a d * vol Ω * E ^ ((d : ℝ) / 2 - 1) * h ^ (1 - (d : ℝ))| ≤
          C * h ^ (1 - (d : ℝ)) * Real.sqrt h) ∧
      |totalConvF h S s₀ (1 / h) -
        (a d * vol Ω * h ^ (-(d : ℝ)) + w.sign * b d * surf Ω * h ^ (1 - (d : ℝ)))| ≤
        C * h ^ (1 - (d : ℝ)) * (Real.sqrt h + h * (1 + |Real.log h|))

/-- Semiclassical Gaussian packet autocorrelation comparison interface (Section 11,
Lemma `thm:packet`, Eq. `eq:corr`) on the safe phase-space set `Budget.good`. -/
def PacketComparison (hΩ : Domain Ω) {w : Wall} (hS : BasisFor Ω (w.D Ω) 0 S) (β : ℝ) : Prop :=
  ∀ u : ℝ, 0 < u →
    ∃ (a C h₁ : ℝ) (m : ℕ), 0 < a ∧ 0 ≤ C ∧ 0 < h₁ ∧
      ∀ h : ℝ, 0 < h → h ≤ h₁ →
        ∀ L : ℕ, m ≤ L → (L : ℝ) ≤ a * Real.log h⁻¹ →
          ∀ z ∈ Budget.good Ω (2 + diam Ω) u L (h ^ β),
            ∀ ρ ∈ Icc (1 / 2 : ℝ) (3 / 2),
              ∀ t : ℝ, |t| ≤ Budget.duration Ω L (h ^ β) z →
                ‖corr h hS (packetLp hΩ h z.1 (ρ • z.2.val)) t - corr0 h (ρ • z.2.val) t‖ ≤ C * h ^ 4

/-- Helper for Section 13: pointwise Tauberian step on every good phase-space point `z ∈ G`. -/
private theorem packetEstimate_good_pt {Ω : Set (V d)} (hΩ : Domain Ω) {w : Wall}
    {S : Spectrum d} (hS : BasisFor Ω (w.D Ω) 0 S)
    {s₀ h B Ctaub Cfk Cfd Cfd_c Cpkt a_p t β : ℝ}
    (hs₀ : 0 < s₀) (hh : 0 < h) (hh32 : h ≤ 1 / 32) (hh16 : h < 1 / 16) (hh1 : h ≤ 1)
    (hB : 0 < B) (hCtaub : 0 < Ctaub) (hCfk0 : 0 ≤ Cfk) (hCfd0 : 0 ≤ Cfd)
    (hCfd_c0 : 0 ≤ Cfd_c) (hCpkt0 : 0 ≤ Cpkt)
    (ht_pos : 0 < t) (hh_eq : h = t⁻¹)
    (ht_log2 : a_p * Real.log t * (t⁻¹) ^ 2 ≤ 1)
    {L : ℕ} (hL_log : (L : ℝ) ≤ a_p * Real.log t)
    (hgrowth : ∀ r : ℝ, 0 ≤ r → count S.μ .closed 1 r ≤ B * (1 + r) ^ d)
    (htaub : ∀ (e : Cut) {B' W T h' M : ℝ},
      0 < B' → 0 ≤ W → 0 < T → 0 < h' → h' ≤ 1 → 0 ≤ M →
      Tendsto S.μ atTop atTop →
      (∀ r : ℝ, 0 ≤ r → count S.μ .closed 1 r ≤ B' * (1 + r) ^ d) →
      ∀ {wt : ℕ → ℝ}, (∀ j, 0 ≤ wt j ∧ wt j ≤ W) →
      (∀ u ∈ Icc (7 / (8 * h')) (9 / (8 * h')), (∑' j, kT T (u - h' * S.μ j) * wt j) ≤ M) →
      Summable (fun j => |stepFn e (1 / h' - h' * S.μ j) - FT T (1 / h' - h' * S.μ j)| * wt j) ∧
      (∑' j, |stepFn e (1 / h' - h' * S.μ j) - FT T (1 / h' - h' * S.μ j)| * wt j) ≤
        Ctaub * (M / T + B' * W * h' ^ 2 / T ^ (d + 2)))
    (hfk : ∀ s₀' h' T : ℝ, 0 < s₀' → 0 < h' → h' < 1 / 16 → s₀' ≤ T →
      ∀ (ξ : Dir d) (E : ℝ), E ∈ Icc (7 / 8 : ℝ) (9 / 8) →
        |freeConvK d h' T ξ (E / h') - (h' / 2) * E ^ ((d : ℝ) / 2 - 1)| ≤
          Cfk * (h' ^ (3 / 2 : ℝ) + h' ^ 2 / s₀' + T * h' ^ 4))
    (hfd : ∀ s₀' h' T : ℝ, 0 < s₀' → 0 < h' → h' < 1 / 16 → s₀' ≤ T →
      ∀ (ξ : Dir d), |freeConvDiff d h' T s₀' ξ (1 / h')| ≤ Cfd * (h' ^ 2 / s₀' ^ 2 + h' ^ 4))
    (hfd_c : ∀ {h' T s₀' ε : ℝ}, 0 < h' → 0 < s₀' → s₀' ≤ T → 0 ≤ ε →
      ∀ (z : State d) (u : ℝ),
        (∀ ρ ∈ Icc (1 / 2 : ℝ) (3 / 2), ∀ s : ℝ, |s| ≤ T →
          ‖corr h' hS (packetLp hΩ h' z.1 (ρ • z.2.val)) s - corr0 h' (ρ • z.2.val) s‖ ≤ ε) →
        |(packetConvF Ω h' S T z u - packetConvF Ω h' S s₀' z u) -
          freeConvDiff d h' T s₀' z.2 u| ≤ Cfd_c * (1 + Real.log (T / s₀')) * ε)
    {z : State d} (hz : z ∈ Budget.good Ω (2 + diam Ω) s₀ L (t ^ (-β)))
    (hcorr_z : ∀ ρ ∈ Icc (1 / 2 : ℝ) (3 / 2), ∀ s : ℝ, |s| ≤ Budget.duration Ω L (h ^ β) z →
      ‖corr h hS (packetLp hΩ h z.1 (ρ • z.2.val)) s - corr0 h (ρ • z.2.val) s‖ ≤ Cpkt * h ^ 4) :
    let Mpkt : ℝ := (1 / 2) * (9 / 8 : ℝ) ^ ((d : ℝ) / 2 - 1) +
      Cfk * (1 + 1 / s₀ + 1) + 2 ^ d * Cpkt + 1
    let Cgood1 : ℝ := Ctaub * Mpkt
    let Cgood2 : ℝ := Ctaub * B * 2 ^ (d - 1) / s₀ ^ (d + 2) +
      Cfd * (1 / s₀ ^ 2 + 1) + Cfd_c * (1 + 1 / s₀) * Cpkt + 1
    |packetSharp Ω h S z - packetConvF Ω h S s₀ z (1 / h)| ≤
      Cgood1 * (h / Budget.duration Ω L (t ^ (-β)) z) + Cgood2 * h ^ 2 := by
  intro Mpkt Cgood1 Cgood2
  have hd : 2 ≤ d := hΩ.1
  have hMpkt0 : 0 ≤ Mpkt := by positivity
  have hpow_β : h ^ β = t ^ (-β) := by
    rw [hh_eq, Real.inv_rpow ht_pos.le, Real.rpow_neg ht_pos.le]
  have hz_h : z ∈ Budget.good Ω (2 + diam Ω) s₀ L (h ^ β) := by rwa [hpow_β]
  obtain ⟨_, _, hTz_ge, hTz_ltL, _, _, _, _⟩ := Budget.safe hΩ hs₀ hz_h
  set Tz : ℝ := Budget.duration Ω L (h ^ β) z
  have hTz_eq : Budget.duration Ω L (t ^ (-β)) z = Tz := by rw [← hpow_β]
  rw [hTz_eq]
  have hTz_pos : 0 < Tz := hs₀.trans_le hTz_ge
  have hTz_h2 : Tz * h ^ 2 ≤ 1 := by
    have h1 : Tz ≤ a_p * Real.log t := by linarith only [hTz_ltL, hL_log]
    have h2 : Tz * h ^ 2 ≤ a_p * Real.log t * (t⁻¹) ^ 2 := by
      rw [hh_eq]; exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    exact h2.trans ht_log2
  have hdens_z : ∀ u ∈ Icc (7 / (8 * h)) (9 / (8 * h)),
      (∑' j, kT Tz (u - h * S.μ j) * packetWeight Ω h S thetaCut z j) ≤ Mpkt * h := by
    intro u hu
    let E : ℝ := h * u
    have hE_mem : E ∈ Icc (7 / 8 : ℝ) (9 / 8) := by
      dsimp only [E]
      constructor
      · have := mul_le_mul_of_nonneg_left hu.1 hh.le
        rwa [show h * (7 / (8 * h)) = 7 / 8 by field_simp [hh.ne']] at this
      · have := mul_le_mul_of_nonneg_left hu.2 hh.le
        rwa [show h * (9 / (8 * h)) = 9 / 8 by field_simp [hh.ne']] at this
    have hu_eq : u = E / h := by dsimp only [E]; field_simp [hh.ne']
    have hcmp := packetConvK_sub_freeConvK_le hΩ hS hh hTz_pos (by positivity) z u hcorr_z
    have hfree := hfk s₀ h Tz hs₀ hh hh16 hTz_ge z.2 E hE_mem
    rw [← hu_eq] at hfree
    have hlead : (h / 2) * E ^ ((d : ℝ) / 2 - 1) ≤ ((1 / 2) * (9 / 8 : ℝ) ^ ((d : ℝ) / 2 - 1)) * h := by
      have hpow_le : E ^ ((d : ℝ) / 2 - 1) ≤ (9 / 8 : ℝ) ^ ((d : ℝ) / 2 - 1) :=
        Real.rpow_le_rpow (by linarith only [hE_mem.1]) hE_mem.2 (by
          have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          linarith only [this])
      calc (h / 2) * E ^ ((d : ℝ) / 2 - 1)
          ≤ (h / 2) * (9 / 8 : ℝ) ^ ((d : ℝ) / 2 - 1) := mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = ((1 / 2) * (9 / 8 : ℝ) ^ ((d : ℝ) / 2 - 1)) * h := by ring
    have hhsq_le_h : h ^ 2 ≤ h := by
      rw [sq]; exact mul_le_of_le_one_right hh.le hh1
    have hfk_err : h ^ (3 / 2 : ℝ) + h ^ 2 / s₀ + Tz * h ^ 4 ≤ (1 + 1 / s₀ + 1) * h := by
      have h32 : h ^ (3 / 2 : ℝ) ≤ h := by
        have : h ^ (3 / 2 : ℝ) ≤ h ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hh hh1 (by norm_num)
        simpa using this
      have hsq : h ^ 2 / s₀ ≤ (1 / s₀) * h := by
        rw [show h ^ 2 / s₀ = (1 / s₀) * h ^ 2 by ring]
        exact mul_le_mul_of_nonneg_left hhsq_le_h (by positivity)
      have htz4 : Tz * h ^ 4 ≤ 1 * h := by
        calc Tz * h ^ 4 = (Tz * h ^ 2) * h ^ 2 := by ring
          _ ≤ 1 * h ^ 2 := mul_le_mul_of_nonneg_right hTz_h2 (sq_nonneg h)
          _ ≤ 1 * h := mul_le_mul_of_nonneg_left hhsq_le_h zero_le_one
      linarith only [h32, hsq, htz4]
    have hcmp_err : 2 ^ d * Tz * (Cpkt * h ^ 4) ≤ (2 ^ d * Cpkt) * h := by
      have h1 : Tz * h ^ 4 ≤ h := by
        calc Tz * h ^ 4 = (Tz * h ^ 2) * h ^ 2 := by ring
          _ ≤ 1 * h ^ 2 := mul_le_mul_of_nonneg_right hTz_h2 (sq_nonneg h)
          _ = h ^ 2 := one_mul _
          _ ≤ h := hhsq_le_h
      have h2 : 2 ^ d * Tz * (Cpkt * h ^ 4) = (2 ^ d * Cpkt) * (Tz * h ^ 4) := by ring
      rw [h2]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have h1 : packetConvK Ω h S Tz z u ≤ freeConvK d h Tz z.2 u + 2 ^ d * Tz * (Cpkt * h ^ 4) := by
      linarith only [(abs_le.mp hcmp).2]
    have h2 : freeConvK d h Tz z.2 u ≤ (h / 2) * E ^ ((d : ℝ) / 2 - 1) +
        Cfk * (h ^ (3 / 2 : ℝ) + h ^ 2 / s₀ + Tz * h ^ 4) := by
      linarith only [(abs_le.mp hfree).2]
    change packetConvK Ω h S Tz z u ≤ Mpkt * h
    dsimp only [Mpkt]
    have h3 := mul_le_mul_of_nonneg_left hfk_err hCfk0
    have hMpkt_exp : ((1 / 2) * (9 / 8 : ℝ) ^ ((d : ℝ) / 2 - 1) +
          Cfk * (1 + 1 / s₀ + 1) + 2 ^ d * Cpkt + 1) * h =
        ((1 / 2) * (9 / 8 : ℝ) ^ ((d : ℝ) / 2 - 1)) * h +
          Cfk * ((1 + 1 / s₀ + 1) * h) + (2 ^ d * Cpkt) * h + h := by ring
    rw [hMpkt_exp]
    linarith only [h1, h2, h3, hlead, hcmp_err, hh]
  obtain ⟨hsumm_step, htaub_z⟩ := htaub .closed hB (by positivity : (0 : ℝ) ≤ 2 ^ (d - 1))
    hTz_pos hh hh1 (by positivity) hS.2.2.2 hgrowth
    (fun j => packetWeight_thetaCut_le hΩ hS hh z j) hdens_z
  have hsharp_sub_FT : |packetSharp Ω h S z - packetConvF Ω h S Tz z (1 / h)| ≤
      Ctaub * (Mpkt * h / Tz + B * 2 ^ (d - 1) * h ^ 2 / Tz ^ (d + 2)) := by
    obtain ⟨hpw_summ, _⟩ := summable_packetWeight_thetaCut hΩ hS hh z
    have hs1 : Summable (fun j => stepFn .closed (1 / h - h * S.μ j) * packetWeight Ω h S thetaCut z j) :=
      hpw_summ.of_nonneg_of_le
        (fun j => mul_nonneg (by unfold stepFn; split_ifs <;> norm_num) (packetWeight_thetaCut_le hΩ hS hh z j).1)
        (fun j => by
          have hle1 : stepFn .closed (1 / h - h * S.μ j) ≤ 1 := by unfold stepFn; split_ifs <;> norm_num
          simpa using mul_le_mul_of_nonneg_right hle1 (packetWeight_thetaCut_le hΩ hS hh z j).1)
    have hs2 : Summable (fun j => FT Tz (1 / h - h * S.μ j) * packetWeight Ω h S thetaCut z j) :=
      hpw_summ.of_nonneg_of_le
        (fun j => mul_nonneg (FT_nonneg hTz_pos.le _) (packetWeight_thetaCut_le hΩ hS hh z j).1)
        (fun j => by simpa using mul_le_mul_of_nonneg_right (FT_le_one hTz_pos _) (packetWeight_thetaCut_le hΩ hS hh z j).1)
    unfold packetSharp packetConvF
    rw [← hs1.tsum_sub hs2]
    have hsub_eq : (fun j => stepFn .closed (1 / h - h * S.μ j) * packetWeight Ω h S thetaCut z j -
          FT Tz (1 / h - h * S.μ j) * packetWeight Ω h S thetaCut z j) =
        fun j => (stepFn .closed (1 / h - h * S.μ j) - FT Tz (1 / h - h * S.μ j)) *
          packetWeight Ω h S thetaCut z j := by ext j; ring
    rw [hsub_eq]
    have habs_le_tsum : |∑' j, (stepFn .closed (1 / h - h * S.μ j) - FT Tz (1 / h - h * S.μ j)) *
          packetWeight Ω h S thetaCut z j| ≤
        ∑' j, |stepFn .closed (1 / h - h * S.μ j) - FT Tz (1 / h - h * S.μ j)| *
          packetWeight Ω h S thetaCut z j := by
      have hnorm_eq : ∀ j, ‖(stepFn .closed (1 / h - h * S.μ j) - FT Tz (1 / h - h * S.μ j)) *
          packetWeight Ω h S thetaCut z j‖ =
          |stepFn .closed (1 / h - h * S.μ j) - FT Tz (1 / h - h * S.μ j)| *
            packetWeight Ω h S thetaCut z j := fun j => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (packetWeight_thetaCut_le hΩ hS hh z j).1]
      have hnorm_summ : Summable fun j => ‖(stepFn .closed (1 / h - h * S.μ j) - FT Tz (1 / h - h * S.μ j)) *
          packetWeight Ω h S thetaCut z j‖ := by
        simp_rw [hnorm_eq]; exact hsumm_step
      have habs := norm_tsum_le_tsum_norm hnorm_summ
      simp only [Real.norm_eq_abs, hnorm_eq] at habs
      exact habs
    exact habs_le_tsum.trans htaub_z
  have hdiff_F : |packetConvF Ω h S Tz z (1 / h) - packetConvF Ω h S s₀ z (1 / h)| ≤
      (Cfd * (1 / s₀ ^ 2 + 1) + Cfd_c * (1 + 1 / s₀) * Cpkt) * h ^ 2 := by
    have h1 := hfd_c hh hs₀ hTz_ge (by positivity) z (1 / h) hcorr_z
    have h2 := hfd s₀ h Tz hs₀ hh hh16 hTz_ge z.2
    have htri : |packetConvF Ω h S Tz z (1 / h) - packetConvF Ω h S s₀ z (1 / h)| ≤
        |(packetConvF Ω h S Tz z (1 / h) - packetConvF Ω h S s₀ z (1 / h)) - freeConvDiff d h Tz s₀ z.2 (1 / h)| +
        |freeConvDiff d h Tz s₀ z.2 (1 / h)| := by
      have := abs_add_le
        ((packetConvF Ω h S Tz z (1 / h) - packetConvF Ω h S s₀ z (1 / h)) - freeConvDiff d h Tz s₀ z.2 (1 / h))
        (freeConvDiff d h Tz s₀ z.2 (1 / h))
      simpa using this
    have hlog_le : 1 + Real.log (Tz / s₀) ≤ (1 + 1 / s₀) * (1 + Tz) := by
      have hlr := Real.log_le_sub_one_of_pos (div_pos hTz_pos hs₀)
      have hdiv : Tz / s₀ = (1 / s₀) * Tz := by ring
      have hprod : (1 + 1 / s₀) * (1 + Tz) = 1 + 1 / s₀ + Tz + (1 / s₀) * Tz := by ring
      have hnn1 : 0 ≤ 1 / s₀ := by positivity
      linarith only [hlr, hdiv, hprod, hnn1, hTz_pos]
    have hterm1 : Cfd_c * (1 + Real.log (Tz / s₀)) * (Cpkt * h ^ 4) ≤
        Cfd_c * (1 + 1 / s₀) * Cpkt * h ^ 2 := by
      have hlog_h2 : (1 + Real.log (Tz / s₀)) * h ^ 2 ≤ 1 + 1 / s₀ := by
        have h1 : (1 + Real.log (Tz / s₀)) * h ^ 2 ≤ (1 + 1 / s₀) * ((1 + Tz) * h ^ 2) := by
          have := mul_le_mul_of_nonneg_right hlog_le (sq_nonneg h)
          linarith only [this, show (1 + 1 / s₀) * (1 + Tz) * h ^ 2 = (1 + 1 / s₀) * ((1 + Tz) * h ^ 2) by ring]
        have h8 : 8 * Tz ≤ a_p * Real.log t := by linarith only [hTz_ltL, hL_log]
        have htz_8 : Tz * h ^ 2 ≤ 1 / 8 := by
          have hmul := mul_le_mul_of_nonneg_right h8 (sq_nonneg h)
          have h8eq : 8 * Tz * h ^ 2 = 8 * (Tz * h ^ 2) := by ring
          have ht_h2 : a_p * Real.log t * h ^ 2 ≤ 1 := by rw [hh_eq]; exact ht_log2
          linarith only [hmul, h8eq, ht_h2]
        have hhsq : h ^ 2 ≤ 1 / 1024 := by
          calc h ^ 2 = h * h := sq h
            _ ≤ (1 / 32) * (1 / 32) := mul_le_mul hh32 hh32 hh.le (by norm_num)
            _ = 1 / 1024 := by norm_num
        have h1Tz_le1 : (1 + Tz) * h ^ 2 ≤ 1 := by
          have heq : (1 + Tz) * h ^ 2 = h ^ 2 + Tz * h ^ 2 := by ring
          linarith only [heq, hhsq, htz_8]
        exact h1.trans (mul_le_of_le_one_right (by positivity) h1Tz_le1)
      have hrew : Cfd_c * (1 + Real.log (Tz / s₀)) * (Cpkt * h ^ 4) =
          Cfd_c * Cpkt * ((1 + Real.log (Tz / s₀)) * h ^ 2) * h ^ 2 := by ring
      rw [hrew]
      have hle1 := mul_le_mul_of_nonneg_left hlog_h2 (mul_nonneg hCfd_c0 hCpkt0)
      have hle2 := mul_le_mul_of_nonneg_right hle1 (sq_nonneg h)
      linarith only [hle2, show Cfd_c * Cpkt * (1 + 1 / s₀) * h ^ 2 = Cfd_c * (1 + 1 / s₀) * Cpkt * h ^ 2 by ring]
    have hterm2 : Cfd * (h ^ 2 / s₀ ^ 2 + h ^ 4) ≤ Cfd * (1 / s₀ ^ 2 + 1) * h ^ 2 := by
      have hhsq1 : h ^ 2 ≤ 1 := by
        rw [sq]; exact (mul_le_of_le_one_right hh.le hh1).trans hh1
      have hh4 : h ^ 4 ≤ h ^ 2 := by
        calc h ^ 4 = h ^ 2 * h ^ 2 := by ring
          _ ≤ h ^ 2 * 1 := mul_le_mul_of_nonneg_left hhsq1 (sq_nonneg h)
          _ = h ^ 2 := mul_one _
      have : h ^ 2 / s₀ ^ 2 + h ^ 4 ≤ (1 / s₀ ^ 2 + 1) * h ^ 2 := by
        rw [show (1 / s₀ ^ 2 + 1) * h ^ 2 = h ^ 2 / s₀ ^ 2 + h ^ 2 by ring]; linarith only [hh4]
      exact (mul_le_mul_of_nonneg_left this hCfd0).trans_eq (by ring)
    linarith only [htri, h1, h2, hterm1, hterm2]
  have htri_tot : |packetSharp Ω h S z - packetConvF Ω h S s₀ z (1 / h)| ≤
      |packetSharp Ω h S z - packetConvF Ω h S Tz z (1 / h)| +
      |packetConvF Ω h S Tz z (1 / h) - packetConvF Ω h S s₀ z (1 / h)| := by
    have := abs_add_le (packetSharp Ω h S z - packetConvF Ω h S Tz z (1 / h))
      (packetConvF Ω h S Tz z (1 / h) - packetConvF Ω h S s₀ z (1 / h))
    simpa using this
  have hTz_pow : B * 2 ^ (d - 1) * h ^ 2 / Tz ^ (d + 2) ≤ (B * 2 ^ (d - 1) / s₀ ^ (d + 2)) * h ^ 2 := by
    rw [show (B * 2 ^ (d - 1) / s₀ ^ (d + 2)) * h ^ 2 = B * 2 ^ (d - 1) * h ^ 2 / s₀ ^ (d + 2) by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hs₀.le hTz_ge (d + 2))
  have h1 := mul_le_mul_of_nonneg_left hTz_pow hCtaub.le
  dsimp only [Cgood1, Cgood2]
  have hnn_h2 : 0 ≤ h ^ 2 := sq_nonneg h
  have hexp1 : Ctaub * (Mpkt * h / Tz + B * 2 ^ (d - 1) * h ^ 2 / Tz ^ (d + 2)) =
      Ctaub * Mpkt * (h / Tz) + Ctaub * (B * 2 ^ (d - 1) * h ^ 2 / Tz ^ (d + 2)) := by ring
  have hexp2 : (Ctaub * B * 2 ^ (d - 1) / s₀ ^ (d + 2) +
        Cfd * (1 / s₀ ^ 2 + 1) + Cfd_c * (1 + 1 / s₀) * Cpkt + 1) * h ^ 2 =
      Ctaub * ((B * 2 ^ (d - 1) / s₀ ^ (d + 2)) * h ^ 2) +
        Cfd * (1 / s₀ ^ 2 + 1) * h ^ 2 + Cfd_c * (1 + 1 / s₀) * Cpkt * h ^ 2 + h ^ 2 := by ring
  linarith only [htri_tot, hsharp_sub_FT, hdiff_F, h1, hexp1, hexp2, hnn_h2]

/-- Helper for Section 13: remainder density upper bound using phase-space cancellation on `Gᶜ`. -/
private theorem packetEstimate_rest_dens {Ω : Set (V d)} (hΩ : Domain Ω) {w : Wall}
    {S : Spectrum d} (hS : BasisFor Ω (w.D Ω) 0 S)
    {s₀ h Cshort Cfk Cpkt t β : ℝ} {L : ℕ}
    (hs₀ : 0 < s₀) (hh : 0 < h) (hh16 : h < 1 / 16) (hh1 : h ≤ 1)
    (hCfk0 : 0 ≤ Cfk) (hCpkt0 : 0 ≤ Cpkt)
    (ht_pos : 0 < t) (hh_eq : h = t⁻¹)
    {G : Set (State d)} (hG_def : G = Budget.good Ω (2 + diam Ω) s₀ L (t ^ (-β))) (hG : MeasurableSet G)
    (hshort_dens : ∀ E ∈ Icc (7 / 8 : ℝ) (9 / 8),
      |totalConvK h S s₀ (E / h) -
        ((d : ℝ) / 2) * a d * vol Ω * E ^ ((d : ℝ) / 2 - 1) * h ^ (1 - (d : ℝ))| ≤
        Cshort * h ^ (1 - (d : ℝ)) * Real.sqrt h)
    (hfk : ∀ s₀' h' T : ℝ, 0 < s₀' → 0 < h' → h' < 1 / 16 → s₀' ≤ T →
      ∀ (ξ : Dir d) (E : ℝ), E ∈ Icc (7 / 8 : ℝ) (9 / 8) →
        |freeConvK d h' T ξ (E / h') - (h' / 2) * E ^ ((d : ℝ) / 2 - 1)| ≤
          Cfk * (h' ^ (3 / 2 : ℝ) + h' ^ 2 / s₀' + T * h' ^ 4))
    (hpack_z : ∀ z ∈ Budget.good Ω (2 + diam Ω) s₀ L (h ^ β),
      ∀ ρ ∈ Icc (1 / 2 : ℝ) (3 / 2), ∀ s : ℝ, |s| ≤ Budget.duration Ω L (h ^ β) z →
        ‖corr h hS (packetLp hΩ h z.1 (ρ • z.2.val)) s - corr0 h (ρ • z.2.val) s‖ ≤ Cpkt * h ^ 4)
    {u : ℝ} (hu : u ∈ Icc (7 / (8 * h)) (9 / (8 * h))) :
    let Vtot : ℝ := (liouville Ω).real (univ : Set (State d))
    let Crest0 : ℝ := (2 * Real.pi) ^ (-(d : ℝ)) * (1 / 2) * (9 / 8 : ℝ) ^ ((d : ℝ) / 2 - 1) + 1
    let Crest_loss : ℝ := Cshort + (2 * Real.pi) ^ (-(d : ℝ)) * Vtot *
      (Cfk * (1 + 1 / s₀ + s₀) + 2 ^ d * s₀ * Cpkt) + 1
    restConvK Ω h S s₀ G u ≤
      h ^ (1 - (d : ℝ)) * (Crest0 * (liouville Ω).real Gᶜ + Crest_loss * Real.sqrt h) := by
  intro Vtot Crest0 Crest_loss
  have hd : 2 ≤ d := hΩ.1
  have : IsFiniteMeasure (liouville Ω) := finite_liouville hΩ.2.2.2.1
  have hpow_β : h ^ β = t ^ (-β) := by
    rw [hh_eq, Real.inv_rpow ht_pos.le, Real.rpow_neg ht_pos.le]
  have h2pih_h : (2 * Real.pi * h) ^ (-(d : ℝ)) * h = (2 * Real.pi) ^ (-(d : ℝ)) * h ^ (1 - (d : ℝ)) := by
    rw [Real.mul_rpow (by positivity) hh.le, mul_assoc]
    congr 1
    rw [show (1 - (d : ℝ)) = -(d : ℝ) + 1 by ring, Real.rpow_add hh, Real.rpow_one]
  let E : ℝ := h * u
  have hE_mem : E ∈ Icc (7 / 8 : ℝ) (9 / 8) := by
    dsimp only [E]
    constructor
    · have := mul_le_mul_of_nonneg_left hu.1 hh.le
      rwa [show h * (7 / (8 * h)) = 7 / 8 by field_simp [hh.ne']] at this
    · have := mul_le_mul_of_nonneg_left hu.2 hh.le
      rwa [show h * (9 / (8 * h)) = 9 / 8 by field_simp [hh.ne']] at this
  have hu_eq : u = E / h := by dsimp only [E]; field_simp [hh.ne']
  have hu_nn : 0 ≤ u := le_trans (by positivity) hu.1
  have hkT_summ := (summable_kT_and_FT_of_growth hΩ w hS hs₀ hh hh1 hu_nn).1
  obtain ⟨hint_pk, hsub_K⟩ := positive_subtraction_general hΩ hS hh hG
    (fun j => kT_nonneg hs₀.le (u - h * S.μ j)) hkT_summ
  change (2 * Real.pi * h) ^ (-(d : ℝ)) * (∫ z in G, packetConvK Ω h S s₀ z u ∂liouville Ω) +
    restConvK Ω h S s₀ G u = totalConvK h S s₀ u at hsub_K
  have hpk_lb : ∀ z ∈ G,
      (h / 2) * E ^ ((d : ℝ) / 2 - 1) -
        (Cfk * (1 + 1 / s₀ + s₀) + 2 ^ d * s₀ * Cpkt) * (h * Real.sqrt h) ≤
      packetConvK Ω h S s₀ z u := by
    intro z hz
    have hz_h : z ∈ Budget.good Ω (2 + diam Ω) s₀ L (h ^ β) := by rw [hpow_β, ← hG_def]; exact hz
    obtain ⟨_, _, hTz_ge, _, _, _, _, _⟩ := Budget.safe hΩ hs₀ hz_h
    have hcorr_s0 : ∀ ρ ∈ Icc (1 / 2 : ℝ) (3 / 2), ∀ s : ℝ, |s| ≤ s₀ →
        ‖corr h hS (packetLp hΩ h z.1 (ρ • z.2.val)) s - corr0 h (ρ • z.2.val) s‖ ≤ Cpkt * h ^ 4 :=
      fun ρ hρ s hs => hpack_z z hz_h ρ hρ s (hs.trans hTz_ge)
    have hcmp := packetConvK_sub_freeConvK_le hΩ hS hh hs₀ (by positivity) z u hcorr_s0
    have hfree := hfk s₀ h s₀ hs₀ hh hh16 le_rfl z.2 E hE_mem
    rw [← hu_eq] at hfree
    have hhs : h ^ (3 / 2 : ℝ) = h * Real.sqrt h := by
      rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hh, Real.rpow_one]
    have hhsq_le_h : h ^ 2 ≤ h := by
      rw [sq]; exact mul_le_of_le_one_right hh.le hh1
    have hsq_le : h ^ 2 ≤ h * Real.sqrt h := by
      have h1 : h ≤ Real.sqrt h := calc
        h = Real.sqrt (h ^ 2) := (Real.sqrt_sq hh.le).symm
        _ ≤ Real.sqrt h := Real.sqrt_le_sqrt hhsq_le_h
      rw [sq]; exact mul_le_mul_of_nonneg_left h1 hh.le
    have hh4_le : h ^ 4 ≤ h * Real.sqrt h := by
      have hh4_2 : h ^ 4 ≤ h ^ 2 := by
        calc h ^ 4 = h ^ 2 * h ^ 2 := by ring
          _ ≤ h ^ 2 * 1 := mul_le_mul_of_nonneg_left (hhsq_le_h.trans hh1) (sq_nonneg h)
          _ = h ^ 2 := mul_one _
      exact hh4_2.trans hsq_le
    have hfk_e : h ^ (3 / 2 : ℝ) + h ^ 2 / s₀ + s₀ * h ^ 4 ≤ (1 + 1 / s₀ + s₀) * (h * Real.sqrt h) := by
      rw [hhs]
      have h1 : h ^ 2 / s₀ ≤ (1 / s₀) * (h * Real.sqrt h) := by
        rw [div_eq_mul_inv, mul_comm, one_div]
        exact mul_le_mul_of_nonneg_left hsq_le (inv_nonneg.mpr hs₀.le)
      have h2 : s₀ * h ^ 4 ≤ s₀ * (h * Real.sqrt h) := mul_le_mul_of_nonneg_left hh4_le hs₀.le
      have hexp : (1 + 1 / s₀ + s₀) * (h * Real.sqrt h) =
          h * Real.sqrt h + (1 / s₀) * (h * Real.sqrt h) + s₀ * (h * Real.sqrt h) := by ring
      linarith only [h1, h2, hexp]
    have hcmp_e : 2 ^ d * s₀ * (Cpkt * h ^ 4) ≤ (2 ^ d * s₀ * Cpkt) * (h * Real.sqrt h) := by
      have h1 : 2 ^ d * s₀ * (Cpkt * h ^ 4) = (2 ^ d * s₀ * Cpkt) * h ^ 4 := by ring
      rw [h1]; exact mul_le_mul_of_nonneg_left hh4_le (by positivity)
    have h1 := (abs_le.mp hcmp).1
    have h2 := (abs_le.mp hfree).1
    have h3 := mul_le_mul_of_nonneg_left hfk_e hCfk0
    have hexp : (Cfk * (1 + 1 / s₀ + s₀) + 2 ^ d * s₀ * Cpkt) * (h * Real.sqrt h) =
        Cfk * ((1 + 1 / s₀ + s₀) * (h * Real.sqrt h)) + (2 ^ d * s₀ * Cpkt) * (h * Real.sqrt h) := by ring
    linarith only [h1, h2, h3, hcmp_e, hexp]
  have hint_lb : ((h / 2) * E ^ ((d : ℝ) / 2 - 1) -
        (Cfk * (1 + 1 / s₀ + s₀) + 2 ^ d * s₀ * Cpkt) * (h * Real.sqrt h)) * (liouville Ω).real G ≤
      ∫ z in G, packetConvK Ω h S s₀ z u ∂liouville Ω := by
    have hconst : ((h / 2) * E ^ ((d : ℝ) / 2 - 1) -
          (Cfk * (1 + 1 / s₀ + s₀) + 2 ^ d * s₀ * Cpkt) * (h * Real.sqrt h)) * (liouville Ω).real G =
        ∫ _z in G, ((h / 2) * E ^ ((d : ℝ) / 2 - 1) -
          (Cfk * (1 + 1 / s₀ + s₀) + 2 ^ d * s₀ * Cpkt) * (h * Real.sqrt h)) ∂liouville Ω := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [hconst]
    exact setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hint_pk hG hpk_lb
  have htot_ub : totalConvK h S s₀ u ≤
      ((d : ℝ) / 2) * a d * vol Ω * E ^ ((d : ℝ) / 2 - 1) * h ^ (1 - (d : ℝ)) +
        Cshort * h ^ (1 - (d : ℝ)) * Real.sqrt h := by
    have h1 := hshort_dens E hE_mem
    rw [← hu_eq] at h1
    linarith only [(abs_le.mp h1).2]
  have hcompl : (liouville Ω).real (univ : Set (State d)) - (liouville Ω).real G = (liouville Ω).real Gᶜ := by
    rw [measureReal_compl hG]
  have hcancel : ((d : ℝ) / 2) * a d * vol Ω * E ^ ((d : ℝ) / 2 - 1) * h ^ (1 - (d : ℝ)) -
      (2 * Real.pi * h) ^ (-(d : ℝ)) * ((h / 2) * E ^ ((d : ℝ) / 2 - 1) * (liouville Ω).real G) =
      (2 * Real.pi) ^ (-(d : ℝ)) * (1 / 2) * E ^ ((d : ℝ) / 2 - 1) *
        (liouville Ω).real Gᶜ * h ^ (1 - (d : ℝ)) := by
    have hpf := phase_factor_eq d Ω
    rw [← liouville_real_univ Ω] at hpf
    have hmul : (2 * Real.pi * h) ^ (-(d : ℝ)) * (h / 2) =
        (2 * Real.pi) ^ (-(d : ℝ)) * (1 / 2) * h ^ (1 - (d : ℝ)) := by
      calc (2 * Real.pi * h) ^ (-(d : ℝ)) * (h / 2)
          = ((2 * Real.pi * h) ^ (-(d : ℝ)) * h) * (1 / 2) := by ring
        _ = ((2 * Real.pi) ^ (-(d : ℝ)) * h ^ (1 - (d : ℝ))) * (1 / 2) := by rw [h2pih_h]
        _ = (2 * Real.pi) ^ (-(d : ℝ)) * (1 / 2) * h ^ (1 - (d : ℝ)) := by ring
    rw [← hpf, ← hcompl]
    calc
      (2 * Real.pi) ^ (-(d : ℝ)) * (1 / 2 * (liouville Ω).real univ) * E ^ ((d : ℝ) / 2 - 1) * h ^ (1 - (d : ℝ)) -
          (2 * Real.pi * h) ^ (-(d : ℝ)) * (h / 2 * E ^ ((d : ℝ) / 2 - 1) * (liouville Ω).real G)
          = (2 * Real.pi) ^ (-(d : ℝ)) * (1 / 2) * (liouville Ω).real univ * E ^ ((d : ℝ) / 2 - 1) * h ^ (1 - (d : ℝ)) -
            ((2 * Real.pi * h) ^ (-(d : ℝ)) * (h / 2)) * E ^ ((d : ℝ) / 2 - 1) * (liouville Ω).real G := by ring
      _ = (2 * Real.pi) ^ (-(d : ℝ)) * (1 / 2) * E ^ ((d : ℝ) / 2 - 1) *
            ((liouville Ω).real univ - (liouville Ω).real G) * h ^ (1 - (d : ℝ)) := by rw [hmul]; ring
  have hE_pow : E ^ ((d : ℝ) / 2 - 1) ≤ (9 / 8 : ℝ) ^ ((d : ℝ) / 2 - 1) :=
    Real.rpow_le_rpow (by linarith only [hE_mem.1]) hE_mem.2 (by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith only [this])
  have hG_le_Vtot : (liouville Ω).real G ≤ Vtot := measureReal_mono (subset_univ G)
  have hrest_eq : restConvK Ω h S s₀ G u =
      totalConvK h S s₀ u - (2 * Real.pi * h) ^ (-(d : ℝ)) * (∫ z in G, packetConvK Ω h S s₀ z u ∂liouville Ω) := by
    linarith only [hsub_K]
  have hmul_lb := mul_le_mul_of_nonneg_left hint_lb
    (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi * h) (-(d : ℝ)))
  have hscale_err : (2 * Real.pi * h) ^ (-(d : ℝ)) * ((Cfk * (1 + 1 / s₀ + s₀) + 2 ^ d * s₀ * Cpkt) *
        (h * Real.sqrt h) * (liouville Ω).real G) ≤
      (2 * Real.pi) ^ (-(d : ℝ)) * Vtot * (Cfk * (1 + 1 / s₀ + s₀) + 2 ^ d * s₀ * Cpkt) *
        (h ^ (1 - (d : ℝ)) * Real.sqrt h) := by
    have hrew : (2 * Real.pi * h) ^ (-(d : ℝ)) * ((Cfk * (1 + 1 / s₀ + s₀) + 2 ^ d * s₀ * Cpkt) *
          (h * Real.sqrt h) * (liouville Ω).real G) =
        ((2 * Real.pi * h) ^ (-(d : ℝ)) * h) * (liouville Ω).real G *
          (Cfk * (1 + 1 / s₀ + s₀) + 2 ^ d * s₀ * Cpkt) * Real.sqrt h := by ring
    rw [hrew, h2pih_h]
    have hnn : 0 ≤ (2 * Real.pi) ^ (-(d : ℝ)) * h ^ (1 - (d : ℝ)) *
        (Cfk * (1 + 1 / s₀ + s₀) + 2 ^ d * s₀ * Cpkt) * Real.sqrt h := by positivity
    have hle := mul_le_mul_of_nonneg_left hG_le_Vtot hnn
    have heq1 : (2 * Real.pi) ^ (-(d : ℝ)) * h ^ (1 - (d : ℝ)) * (liouville Ω).real G *
          (Cfk * (1 + 1 / s₀ + s₀) + 2 ^ d * s₀ * Cpkt) * Real.sqrt h =
        (2 * Real.pi) ^ (-(d : ℝ)) * h ^ (1 - (d : ℝ)) *
          (Cfk * (1 + 1 / s₀ + s₀) + 2 ^ d * s₀ * Cpkt) * Real.sqrt h * (liouville Ω).real G := by ring
    have heq2 : (2 * Real.pi) ^ (-(d : ℝ)) * Vtot * (Cfk * (1 + 1 / s₀ + s₀) + 2 ^ d * s₀ * Cpkt) *
          (h ^ (1 - (d : ℝ)) * Real.sqrt h) =
        (2 * Real.pi) ^ (-(d : ℝ)) * h ^ (1 - (d : ℝ)) *
          (Cfk * (1 + 1 / s₀ + s₀) + 2 ^ d * s₀ * Cpkt) * Real.sqrt h * Vtot := by ring
    linarith only [hle, heq1, heq2]
  have hterm1 : (2 * Real.pi) ^ (-(d : ℝ)) * (1 / 2) * E ^ ((d : ℝ) / 2 - 1) *
        (liouville Ω).real Gᶜ * h ^ (1 - (d : ℝ)) ≤
      h ^ (1 - (d : ℝ)) * (Crest0 * (liouville Ω).real Gᶜ) := by
    have h1 : (2 * Real.pi) ^ (-(d : ℝ)) * (1 / 2) * E ^ ((d : ℝ) / 2 - 1) ≤ Crest0 := by
      dsimp only [Crest0]
      have hle := mul_le_mul_of_nonneg_left hE_pow (by positivity : (0 : ℝ) ≤ (2 * Real.pi) ^ (-(d : ℝ)) * (1 / 2))
      linarith only [hle]
    have hnn : 0 ≤ (liouville Ω).real Gᶜ * h ^ (1 - (d : ℝ)) := by positivity
    have hle := mul_le_mul_of_nonneg_right h1 hnn
    have heq1 : (2 * Real.pi) ^ (-(d : ℝ)) * (1 / 2) * E ^ ((d : ℝ) / 2 - 1) *
          ((liouville Ω).real Gᶜ * h ^ (1 - (d : ℝ))) =
        (2 * Real.pi) ^ (-(d : ℝ)) * (1 / 2) * E ^ ((d : ℝ) / 2 - 1) *
          (liouville Ω).real Gᶜ * h ^ (1 - (d : ℝ)) := by ring
    have heq2 : Crest0 * ((liouville Ω).real Gᶜ * h ^ (1 - (d : ℝ))) =
        h ^ (1 - (d : ℝ)) * (Crest0 * (liouville Ω).real Gᶜ) := by ring
    linarith only [hle, heq1, heq2]
  have hterm2 : Cshort * h ^ (1 - (d : ℝ)) * Real.sqrt h +
      (2 * Real.pi) ^ (-(d : ℝ)) * Vtot * (Cfk * (1 + 1 / s₀ + s₀) + 2 ^ d * s₀ * Cpkt) *
        (h ^ (1 - (d : ℝ)) * Real.sqrt h) ≤
      h ^ (1 - (d : ℝ)) * (Crest_loss * Real.sqrt h) := by
    dsimp only [Crest_loss]
    have hnn : 0 ≤ h ^ (1 - (d : ℝ)) * Real.sqrt h := by positivity
    have hexp : h ^ (1 - (d : ℝ)) * ((Cshort + (2 * Real.pi) ^ (-(d : ℝ)) * Vtot *
          (Cfk * (1 + 1 / s₀ + s₀) + 2 ^ d * s₀ * Cpkt) + 1) * Real.sqrt h) =
        Cshort * h ^ (1 - (d : ℝ)) * Real.sqrt h +
          (2 * Real.pi) ^ (-(d : ℝ)) * Vtot * (Cfk * (1 + 1 / s₀ + s₀) + 2 ^ d * s₀ * Cpkt) *
            (h ^ (1 - (d : ℝ)) * Real.sqrt h) +
          h ^ (1 - (d : ℝ)) * Real.sqrt h := by ring
    linarith only [hexp, hnn]
  rw [hrest_eq]
  have hcomb : totalConvK h S s₀ u - (2 * Real.pi * h) ^ (-(d : ℝ)) *
        (∫ z in G, packetConvK Ω h S s₀ z u ∂liouville Ω) ≤
      ((d : ℝ) / 2) * a d * vol Ω * E ^ ((d : ℝ) / 2 - 1) * h ^ (1 - (d : ℝ)) -
        (2 * Real.pi * h) ^ (-(d : ℝ)) * ((h / 2) * E ^ ((d : ℝ) / 2 - 1) * (liouville Ω).real G) +
        Cshort * h ^ (1 - (d : ℝ)) * Real.sqrt h +
        (2 * Real.pi * h) ^ (-(d : ℝ)) * ((Cfk * (1 + 1 / s₀ + s₀) + 2 ^ d * s₀ * Cpkt) *
          (h * Real.sqrt h) * (liouville Ω).real G) := by
    have heq := show (2 * Real.pi * h) ^ (-(d : ℝ)) *
      (((h / 2) * E ^ ((d : ℝ) / 2 - 1) -
        (Cfk * (1 + 1 / s₀ + s₀) + 2 ^ d * s₀ * Cpkt) * (h * Real.sqrt h)) * (liouville Ω).real G) =
      (2 * Real.pi * h) ^ (-(d : ℝ)) * ((h / 2) * E ^ ((d : ℝ) / 2 - 1) * (liouville Ω).real G) -
      (2 * Real.pi * h) ^ (-(d : ℝ)) * ((Cfk * (1 + 1 / s₀ + s₀) + 2 ^ d * s₀ * Cpkt) *
        (h * Real.sqrt h) * (liouville Ω).real G) by ring
    linarith only [htot_ub, hmul_lb, heq]
  rw [hcancel] at hcomb
  have hrhs_exp : h ^ (1 - (d : ℝ)) * (Crest0 * (liouville Ω).real Gᶜ + Crest_loss * Real.sqrt h) =
      h ^ (1 - (d : ℝ)) * (Crest0 * (liouville Ω).real Gᶜ) +
      h ^ (1 - (d : ℝ)) * (Crest_loss * Real.sqrt h) := by ring
  linarith only [hcomb, hscale_err, hterm1, hterm2, hrhs_exp]

/-- **Section 13 Main Assembly (`eq:step` + positive trace subtraction → `Budget.PacketEstimate`)**:
Given the short-time expansion (Section 12) and the Gaussian packet autocorrelation comparison
(Section 11) for a pure Dirichlet or Neumann realization `hS`, unconditionally proves
`Budget.PacketEstimate Ω β (err Ω w S .closed)`. -/
theorem packetEstimate_of_short_and_packets (hΩ : Domain Ω) {w : Wall}
    (hS : BasisFor Ω (w.D Ω) 0 S) {β : ℝ} (_hβ : 0 < β)
    (hshort : ShortTimeExpansion Ω w S)
    (hpack : PacketComparison hΩ hS β) :
    Budget.PacketEstimate Ω β (err Ω w S .closed) := by
  have hd : 2 ≤ d := hΩ.1
  have : IsFiniteMeasure (liouville Ω) := finite_liouville hΩ.2.2.2.1
  obtain ⟨s₀, h₀, Cshort, hs₀, hh₀, hCshort0, hshort_ev⟩ := hshort
  obtain ⟨a_p, Cpkt, h₁, m_p, ha_p, hCpkt0, hh₁, hpack_ev⟩ := hpack s₀ hs₀
  obtain ⟨_, _, hbudg_ev⟩ := Budget.observation_budget hΩ (D := 2 + diam Ω)
    (add_nonneg (by norm_num) (diam_nonneg (s := Ω))) hs₀
  obtain ⟨m_b, hm_b⟩ := eventually_atTop.mp hbudg_ev
  obtain ⟨B, hB, hgrowth⟩ := count_growth_global hΩ w hS
  obtain ⟨Ctaub, hCtaub, htaub⟩ := tauberian_step_of_band_growth d hd
  obtain ⟨Cfk, hCfk0, hfk⟩ := freeConvK_asymp d hd
  obtain ⟨Cfd, hCfd0, hfd⟩ := freeConvDiff_bound d hd
  obtain ⟨Cfd_c, hCfd_c0, hfd_c⟩ := packetConvF_sub_freeConvDiff_le hΩ hS
  let m : ℕ := max m_p m_b
  let Vtot : ℝ := (liouville Ω).real (univ : Set (State d))
  have hVtot0 : 0 ≤ Vtot := measureReal_nonneg
  let Mpkt : ℝ := (1 / 2) * (9 / 8 : ℝ) ^ ((d : ℝ) / 2 - 1) +
    Cfk * (1 + 1 / s₀ + 1) + 2 ^ d * Cpkt + 1
  let Cgood1 : ℝ := Ctaub * Mpkt
  let Cgood2 : ℝ := Ctaub * B * 2 ^ (d - 1) / s₀ ^ (d + 2) +
    Cfd * (1 / s₀ ^ 2 + 1) + Cfd_c * (1 + 1 / s₀) * Cpkt + 1
  let Crest0 : ℝ := (2 * Real.pi) ^ (-(d : ℝ)) * (1 / 2) * (9 / 8 : ℝ) ^ ((d : ℝ) / 2 - 1) + 1
  let Crest_loss : ℝ := Cshort + (2 * Real.pi) ^ (-(d : ℝ)) * Vtot *
    (Cfk * (1 + 1 / s₀ + s₀) + 2 ^ d * s₀ * Cpkt) + 1
  let A₁ : ℝ := Ctaub * Crest0 / s₀ + 1
  let A₂ : ℝ := (2 * Real.pi) ^ (-(d : ℝ)) * Cgood1 + 1
  let A₃ : ℝ := (2 * Real.pi) ^ (-(d : ℝ)) * Vtot * Cgood2 +
    Ctaub * (Crest_loss / s₀ + B / s₀ ^ (d + 2)) + Cshort + 1
  apply AuxBridge.TauberianStep.packetEstimate_of_tauberian_decomp
  refine ⟨s₀, A₁, A₂, A₃, a_p, m, hs₀, by positivity, by positivity, by positivity, ha_p, ?_⟩
  have ht_log : ∀ᶠ t : ℝ in atTop, a_p * Real.log t * (t⁻¹) ^ 2 ≤ 1 ∧ a_p * Real.log t * t⁻¹ ≤ 1 := by
    filter_upwards [eventually_ge_atTop (max 2 ((2 * a_p + 1) ^ 2))] with t ht
    have ht2 : 2 ≤ t := le_trans (le_max_left _ _) ht
    have ht_pos : 0 < t := by linarith
    have hsqrt_t : 2 * a_p + 1 ≤ Real.sqrt t := by
      rw [Real.le_sqrt (by positivity) ht_pos.le]
      exact le_trans (le_max_right _ _) ht
    have hlog_le : Real.log t ≤ 2 * Real.sqrt t := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ht_pos)
      rw [Real.log_sqrt ht_pos.le] at h1; linarith
    have hprod1 : a_p * Real.log t * t⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ ht_pos, one_mul]
      have h1 : a_p * Real.log t ≤ 2 * a_p * Real.sqrt t := by nlinarith
      have h2 : 2 * a_p * Real.sqrt t ≤ Real.sqrt t * Real.sqrt t := by
        nlinarith [Real.sqrt_nonneg t]
      rw [Real.mul_self_sqrt ht_pos.le] at h2
      linarith
    have ht1 : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    refine ⟨?_, hprod1⟩
    calc a_p * Real.log t * (t⁻¹) ^ 2 = (a_p * Real.log t * t⁻¹) * t⁻¹ := by ring
      _ ≤ 1 * 1 := mul_le_mul hprod1 ht1 (by positivity) zero_le_one
      _ = 1 := one_mul 1
  filter_upwards [ht_log,
    eventually_ge_atTop (max 32 (max h₀⁻¹ (max h₁⁻¹ (1 + s₀))))] with t ⟨ht_log2, _⟩ ht_big
  intro L hmL hL_log
  have ht32 : 32 ≤ t := le_trans (le_max_left _ _) ht_big
  have ht_pos : 0 < t := by linarith only [ht32]
  let h : ℝ := t⁻¹
  have hh : 0 < h := inv_pos.mpr ht_pos
  have hh32 : h ≤ 1 / 32 := by
    dsimp only [h]; rw [one_div]; exact inv_anti₀ (by norm_num) ht32
  have hh16 : h < 1 / 16 := by linarith only [hh32]
  have hh1 : h ≤ 1 := by linarith only [hh32]
  have hhh₀ : h ≤ h₀ := by
    have : h₀⁻¹ ≤ t := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) ht_big)
    simpa [h] using inv_anti₀ (inv_pos.mpr hh₀) this
  have hhh₁ : h ≤ h₁ := by
    have : h₁⁻¹ ≤ t := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ht_big))
    simpa [h] using inv_anti₀ (inv_pos.mpr hh₁) this
  have hinv_h : h⁻¹ = t := inv_inv t
  have h1divh : 1 / h = t := by rw [one_div, hinv_h]
  have hpow_β : h ^ β = t ^ (-β) := by
    dsimp only [h]; rw [Real.inv_rpow ht_pos.le, Real.rpow_neg ht_pos.le]
  let G : Set (State d) := Budget.good Ω (2 + diam Ω) s₀ L (t ^ (-β))
  have hG : MeasurableSet G := (hm_b L (le_trans (le_max_right _ _) hmL) (t ^ (-β))).1
  have hL_h : (L : ℝ) ≤ a_p * Real.log h⁻¹ := by rw [hinv_h]; exact hL_log
  have hshort_h := hshort_ev h hh hhh₀
  have hhd_eq : h ^ (1 - (d : ℝ)) = t ^ (d - 1) := by
    have hsub : (1 - (d : ℝ)) = -((d - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring
    rw [hsub, Real.rpow_neg hh.le, Real.rpow_natCast, show h = t⁻¹ from rfl, inv_pow, inv_inv]
  have hhd_full : h ^ (-(d : ℝ)) = t ^ d := by
    rw [Real.rpow_neg hh.le, Real.rpow_natCast, show h = t⁻¹ from rfl, inv_pow, inv_inv]
  have h2pih_h : (2 * Real.pi * h) ^ (-(d : ℝ)) * h = (2 * Real.pi) ^ (-(d : ℝ)) * h ^ (1 - (d : ℝ)) := by
    rw [Real.mul_rpow (by positivity) hh.le, mul_assoc]
    congr 1
    rw [show (1 - (d : ℝ)) = -(d : ℝ) + 1 by ring, Real.rpow_add hh, Real.rpow_one]
  -- STEP 1: Good-set pointwise Tauberian estimate (via helper)
  have hgood_pt : ∀ z ∈ G,
      |packetSharp Ω h S z - packetConvF Ω h S s₀ z (1 / h)| ≤
        Cgood1 * (h / Budget.duration Ω L (t ^ (-β)) z) + Cgood2 * h ^ 2 := fun z hz =>
    packetEstimate_good_pt hΩ hS hs₀ hh hh32 hh16 hh1 hB hCtaub hCfk0 hCfd0 hCfd_c0 hCpkt0
      ht_pos rfl ht_log2 hL_log hgrowth
      (fun e {_ _ _ _ _} hB' hW' hT' hh' hh1' hM' hμ' hg' {_} hwt' hd' =>
        htaub e hB' hW' hT' hh' hh1' hM' hμ' hg' hwt' hd')
      hfk hfd hfd_c hz
      (hpack_ev h hh hhh₁ L (le_trans (le_max_left _ _) hmL) hL_h z (by rwa [hpow_β]))
  -- STEP 2: Remainder density upper bound (via helper)
  have hrest_dens : ∀ u ∈ Icc (7 / (8 * h)) (9 / (8 * h)),
      restConvK Ω h S s₀ G u ≤
        h ^ (1 - (d : ℝ)) * (Crest0 * (liouville Ω).real Gᶜ + Crest_loss * Real.sqrt h) := fun u hu =>
    packetEstimate_rest_dens hΩ hS hs₀ hh hh16 hh1 hCfk0 hCpkt0 ht_pos rfl rfl hG
      hshort_h.1 hfk (hpack_ev h hh hhh₁ L (le_trans (le_max_left _ _) hmL) hL_h) hu
  -- STEP 3: Apply tauberian_step_of_band_growth to restWeight at T = s₀
  have hrest_bd : ∀ j, 0 ≤ restWeight Ω h S thetaCut G j ∧ restWeight Ω h S thetaCut G j ≤ 1 :=
    fun j => restWeight_bounds hΩ hh hS thetaCut_contDiff.continuous.measurable thetaCut_nonneg thetaCut_le_one hG j
  let Mrest : ℝ := h ^ (1 - (d : ℝ)) * (Crest0 * (liouville Ω).real Gᶜ + Crest_loss * Real.sqrt h)
  have hMrest0 : 0 ≤ Mrest := by positivity
  obtain ⟨hsumm_rest_step, htaub_rest⟩ := htaub .closed hB zero_le_one hs₀ hh hh1 hMrest0
    hS.2.2.2 hgrowth hrest_bd hrest_dens
  have hrest_err : |restSharp Ω h S G - restConvF Ω h S s₀ G (1 / h)| ≤
      Ctaub * (Mrest / s₀ + B * h ^ 2 / s₀ ^ (d + 2)) := by
    have hstep_summ : Summable (fun j => stepFn .closed (1 / h - h * S.μ j)) := by
      have hfin := finite_sublevel_of_tendsto hS.2.2.2 ((1 / h) ^ 2)
      refine summable_of_ne_finset_zero (s := hfin.toFinset) fun j hj => ?_
      have hnot : ¬ S.μ j ≤ (1 / h) ^ 2 := fun hm => hj ((Set.Finite.mem_toFinset _).mpr hm)
      have hlt : ¬ 0 ≤ 1 / h - h * S.μ j := fun hge => hnot (by
        have h1 : h * S.μ j ≤ 1 / h := by linarith
        have h2 := (le_div_iff₀' hh).mpr h1
        rwa [show (1 / h) / h = (1 / h) ^ 2 by ring] at h2)
      unfold stepFn
      exact ite_eq_right_iff.mpr fun hge => (hlt hge).elim
    have hFT_summ := (summable_kT_and_FT_of_growth hΩ w hS hs₀ hh hh1 (by positivity : (0 : ℝ) ≤ 1 / h)).2
    have hs1 : Summable (fun j => stepFn .closed (1 / h - h * S.μ j) * restWeight Ω h S thetaCut G j) :=
      hstep_summ.of_nonneg_of_le
        (fun j => mul_nonneg (by unfold stepFn; split_ifs <;> norm_num) (hrest_bd j).1)
        (fun j => by
          have h0 : 0 ≤ stepFn .closed (1 / h - h * S.μ j) := by unfold stepFn; split_ifs <;> norm_num
          simpa using mul_le_mul_of_nonneg_left (hrest_bd j).2 h0)
    have hs2 : Summable (fun j => FT s₀ (1 / h - h * S.μ j) * restWeight Ω h S thetaCut G j) :=
      hFT_summ.of_nonneg_of_le
        (fun j => mul_nonneg (FT_nonneg hs₀.le _) (hrest_bd j).1)
        (fun j => by simpa using mul_le_mul_of_nonneg_left (hrest_bd j).2 (FT_nonneg hs₀.le _))
    unfold restSharp restConvF
    rw [← hs1.tsum_sub hs2]
    have hsub_eq : (fun j => stepFn .closed (1 / h - h * S.μ j) * restWeight Ω h S thetaCut G j -
          FT s₀ (1 / h - h * S.μ j) * restWeight Ω h S thetaCut G j) =
        fun j => (stepFn .closed (1 / h - h * S.μ j) - FT s₀ (1 / h - h * S.μ j)) *
          restWeight Ω h S thetaCut G j := by ext j; ring
    rw [hsub_eq]
    have hnorm_eq : ∀ j, ‖(stepFn .closed (1 / h - h * S.μ j) - FT s₀ (1 / h - h * S.μ j)) *
        restWeight Ω h S thetaCut G j‖ =
        |stepFn .closed (1 / h - h * S.μ j) - FT s₀ (1 / h - h * S.μ j)| *
          restWeight Ω h S thetaCut G j := fun j => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hrest_bd j).1]
    have hnorm_summ : Summable fun j => ‖(stepFn .closed (1 / h - h * S.μ j) - FT s₀ (1 / h - h * S.μ j)) *
        restWeight Ω h S thetaCut G j‖ := by
      simp_rw [hnorm_eq]; exact hsumm_rest_step
    have habs := norm_tsum_le_tsum_norm hnorm_summ
    simp only [Real.norm_eq_abs, hnorm_eq] at habs
    simpa only [mul_one] using habs.trans htaub_rest
  -- STEP 4: Combine good + rest + short-time primitive at u = 1 / h = t
  have hstep_summ : Summable (fun j => stepFn .closed (1 / h - h * S.μ j)) := by
    have hfin := finite_sublevel_of_tendsto hS.2.2.2 ((1 / h) ^ 2)
    refine summable_of_ne_finset_zero (s := hfin.toFinset) fun j hj => ?_
    have hnot : ¬ S.μ j ≤ (1 / h) ^ 2 := fun hm => hj ((Set.Finite.mem_toFinset _).mpr hm)
    have hlt : ¬ 0 ≤ 1 / h - h * S.μ j := fun hge => hnot (by
      have h1 : h * S.μ j ≤ 1 / h := by linarith
      have h2 := (le_div_iff₀' hh).mpr h1
      rwa [show (1 / h) / h = (1 / h) ^ 2 by ring] at h2)
    unfold stepFn
    exact ite_eq_right_iff.mpr fun hge => (hlt hge).elim
  have hFT_summ := (summable_kT_and_FT_of_growth hΩ w hS hs₀ hh hh1 (by positivity : (0 : ℝ) ≤ 1 / h)).2
  obtain ⟨hint_sharp, hpos_sharp⟩ := positive_subtraction_general hΩ hS hh hG
    (fun j => by unfold stepFn; split_ifs <;> norm_num) hstep_summ
  obtain ⟨hint_FT, hpos_FT⟩ := positive_subtraction_general hΩ hS hh hG
    (fun j => FT_nonneg hs₀.le (1 / h - h * S.μ j)) hFT_summ
  change IntegrableOn (fun z => packetSharp Ω h S z) G (liouville Ω) at hint_sharp
  change IntegrableOn (fun z => packetConvF Ω h S s₀ z (1 / h)) G (liouville Ω) at hint_FT
  -- Rewrite count S.μ .closed 1 t - totalConvF h S s₀ (1/h)
  have hcount_eq : count S.μ .closed 1 t = ∑' j, stepFn .closed (1 / h - h * S.μ j) := by
    rw [← h1divh]; exact count_eq_tsum_stepFn hh hS.2.2.2
  have herr_decomp : err Ω w S .closed t =
      (2 * Real.pi * h) ^ (-(d : ℝ)) *
        (∫ z in G, (packetSharp Ω h S z - packetConvF Ω h S s₀ z (1 / h)) ∂liouville Ω) +
      (restSharp Ω h S G - restConvF Ω h S s₀ G (1 / h)) +
      (totalConvF h S s₀ (1 / h) -
        (a d * vol Ω * h ^ (-(d : ℝ)) + w.sign * b d * surf Ω * h ^ (1 - (d : ℝ)))) := by
    unfold err remainder
    rw [hcount_eq, ← hpos_sharp, hhd_full, hhd_eq]
    change (2 * Real.pi * h) ^ (-(d : ℝ)) * (∫ z in G, packetSharp Ω h S z ∂liouville Ω) +
        restSharp Ω h S G - a d * vol Ω * t ^ d - w.sign * b d * surf Ω * t ^ (d - 1) = _
    have hF_eq : totalConvF h S s₀ (1 / h) =
        (2 * Real.pi * h) ^ (-(d : ℝ)) * (∫ z in G, packetConvF Ω h S s₀ z (1 / h) ∂liouville Ω) +
        restConvF Ω h S s₀ G (1 / h) := hpos_FT.symm
    rw [integral_sub hint_sharp hint_FT, hF_eq]
    ring
  -- Bound the good-set integral
  have hdur_int : IntegrableOn (fun z => 1 / Budget.duration Ω L (t ^ (-β)) z) G (liouville Ω) := by
    refine (integrable_const (1 / s₀)).mono'
      (measurable_const.div (Budget.duration_measurable hΩ L (t ^ (-β)))).aestronglyMeasurable
      ((ae_restrict_mem hG).mono fun z hz => ?_)
    have hz_h : z ∈ Budget.good Ω (2 + diam Ω) s₀ L (h ^ β) := by rwa [hpow_β]
    obtain ⟨_, _, hTz_ge, _, _, _, _, _⟩ := Budget.safe hΩ hs₀ hz_h
    rw [hpow_β] at hTz_ge
    rw [Real.norm_of_nonneg (one_div_nonneg.mpr (hs₀.le.trans hTz_ge))]
    exact one_div_le_one_div_of_le hs₀ hTz_ge
  have hgood_int_bound : (2 * Real.pi * h) ^ (-(d : ℝ)) *
      |∫ z in G, (packetSharp Ω h S z - packetConvF Ω h S s₀ z (1 / h)) ∂liouville Ω| ≤
      t ^ (d - 1) * ((2 * Real.pi) ^ (-(d : ℝ)) * Cgood1 *
        (∫ z in G, 1 / Budget.duration Ω L (t ^ (-β)) z ∂liouville Ω) +
        (2 * Real.pi) ^ (-(d : ℝ)) * Vtot * Cgood2 * h) := by
    have hdom_int : IntegrableOn (fun z => Cgood1 * (h / Budget.duration Ω L (t ^ (-β)) z) + Cgood2 * h ^ 2)
        G (liouville Ω) := by
      have h1 : (fun z => Cgood1 * (h / Budget.duration Ω L (t ^ (-β)) z) + Cgood2 * h ^ 2) =
          fun z => (Cgood1 * h) * (1 / Budget.duration Ω L (t ^ (-β)) z) + Cgood2 * h ^ 2 := by ext z; ring
      rw [h1]
      exact (hdur_int.const_mul (Cgood1 * h)).add (integrableOn_const (measure_ne_top _ _))
    have habs_int : |∫ z in G, (packetSharp Ω h S z - packetConvF Ω h S s₀ z (1 / h)) ∂liouville Ω| ≤
        (Cgood1 * h) * (∫ z in G, 1 / Budget.duration Ω L (t ^ (-β)) z ∂liouville Ω) +
        (Cgood2 * h ^ 2) * Vtot := by
      calc
        |∫ z in G, (packetSharp Ω h S z - packetConvF Ω h S s₀ z (1 / h)) ∂liouville Ω|
            ≤ ∫ z in G, |packetSharp Ω h S z - packetConvF Ω h S s₀ z (1 / h)| ∂liouville Ω :=
              abs_integral_le_integral_abs
        _ ≤ ∫ z in G, (Cgood1 * (h / Budget.duration Ω L (t ^ (-β)) z) + Cgood2 * h ^ 2) ∂liouville Ω :=
              setIntegral_mono_on (hint_sharp.sub hint_FT).abs hdom_int hG hgood_pt
        _ = (∫ z in G, (Cgood1 * h) * (1 / Budget.duration Ω L (t ^ (-β)) z) ∂liouville Ω) +
              (∫ _z in G, Cgood2 * h ^ 2 ∂liouville Ω) := by
              rw [show (fun z => Cgood1 * (h / Budget.duration Ω L (t ^ (-β)) z) + Cgood2 * h ^ 2) =
                  fun z => (Cgood1 * h) * (1 / Budget.duration Ω L (t ^ (-β)) z) + Cgood2 * h ^ 2 by
                    ext z; ring]
              exact integral_add (hdur_int.const_mul _) (integrableOn_const (measure_ne_top _ _))
        _ = (Cgood1 * h) * (∫ z in G, 1 / Budget.duration Ω L (t ^ (-β)) z ∂liouville Ω) +
              (Cgood2 * h ^ 2) * (liouville Ω).real G := by
              rw [integral_const_mul, setIntegral_const, smul_eq_mul]; ring
        _ ≤ (Cgood1 * h) * (∫ z in G, 1 / Budget.duration Ω L (t ^ (-β)) z ∂liouville Ω) +
              (Cgood2 * h ^ 2) * Vtot := by
              gcongr
              exact measureReal_mono (subset_univ G)
    calc
      (2 * Real.pi * h) ^ (-(d : ℝ)) *
          |∫ z in G, (packetSharp Ω h S z - packetConvF Ω h S s₀ z (1 / h)) ∂liouville Ω|
          ≤ (2 * Real.pi * h) ^ (-(d : ℝ)) *
              ((Cgood1 * h) * (∫ z in G, 1 / Budget.duration Ω L (t ^ (-β)) z ∂liouville Ω) +
               (Cgood2 * h ^ 2) * Vtot) :=
            mul_le_mul_of_nonneg_left habs_int (Real.rpow_nonneg (by positivity) _)
      _ = ((2 * Real.pi * h) ^ (-(d : ℝ)) * h) * Cgood1 *
            (∫ z in G, 1 / Budget.duration Ω L (t ^ (-β)) z ∂liouville Ω) +
          ((2 * Real.pi * h) ^ (-(d : ℝ)) * h) * Vtot * Cgood2 * h := by ring
      _ = t ^ (d - 1) * ((2 * Real.pi) ^ (-(d : ℝ)) * Cgood1 *
            (∫ z in G, 1 / Budget.duration Ω L (t ^ (-β)) z ∂liouville Ω) +
            (2 * Real.pi) ^ (-(d : ℝ)) * Vtot * Cgood2 * h) := by
            rw [h2pih_h, hhd_eq]; ring
  -- Bound the remainder and short-time terms in terms of t^(d - 1) and Budget.loss t
  have hloss_eq : Budget.loss t = Real.sqrt h + h * (1 + |Real.log h|) := rfl
  have hh_le_loss : h ≤ Budget.loss t := by
    rw [hloss_eq]
    have : 0 ≤ h * |Real.log h| := mul_nonneg hh.le (abs_nonneg _)
    linarith [Real.sqrt_nonneg h]
  have hsqrt_le_loss : Real.sqrt h ≤ Budget.loss t := by
    rw [hloss_eq]
    have : 0 ≤ h * (1 + |Real.log h|) := by positivity
    linarith
  have hh2_le_td : h ^ 2 ≤ t ^ (d - 1) * Budget.loss t := by
    have htd1 : (1 : ℝ) ≤ t ^ (d - 1) := one_le_pow₀ (by linarith only [ht32])
    have hh2_le : h ^ 2 ≤ h := by
      rw [sq]; exact mul_le_of_le_one_right hh.le hh1
    have hloss_nn : 0 ≤ Budget.loss t := le_trans hh.le hh_le_loss
    calc h ^ 2 ≤ h := hh2_le
      _ ≤ Budget.loss t := hh_le_loss
      _ = 1 * Budget.loss t := (one_mul _).symm
      _ ≤ t ^ (d - 1) * Budget.loss t := mul_le_mul_of_nonneg_right htd1 hloss_nn
  have hrest_final : |restSharp Ω h S G - restConvF Ω h S s₀ G (1 / h)| ≤
      t ^ (d - 1) * ((Ctaub * Crest0 / s₀) * (liouville Ω).real Gᶜ +
        Ctaub * (Crest_loss / s₀ + B / s₀ ^ (d + 2)) * Budget.loss t) := by
    refine hrest_err.trans ?_
    dsimp only [Mrest]
    rw [hhd_eq]
    have htd0 : 0 ≤ t ^ (d - 1) := by positivity
    have hB_term : B * h ^ 2 / s₀ ^ (d + 2) ≤ t ^ (d - 1) * ((B / s₀ ^ (d + 2)) * Budget.loss t) := by
      have h1 := mul_le_mul_of_nonneg_left hh2_le_td (by positivity : (0 : ℝ) ≤ B / s₀ ^ (d + 2))
      have heq1 : B * h ^ 2 / s₀ ^ (d + 2) = (B / s₀ ^ (d + 2)) * h ^ 2 := by ring
      have heq2 : (B / s₀ ^ (d + 2)) * (t ^ (d - 1) * Budget.loss t) =
          t ^ (d - 1) * ((B / s₀ ^ (d + 2)) * Budget.loss t) := by ring
      linarith only [h1, heq1, heq2]
    have hL_term : t ^ (d - 1) * (Crest_loss * Real.sqrt h) / s₀ ≤
        t ^ (d - 1) * ((Crest_loss / s₀) * Budget.loss t) := by
      have h1 : Real.sqrt h ≤ Budget.loss t := hsqrt_le_loss
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ t ^ (d - 1) * (Crest_loss / s₀))
      have heq1 : t ^ (d - 1) * (Crest_loss * Real.sqrt h) / s₀ =
          t ^ (d - 1) * (Crest_loss / s₀) * Real.sqrt h := by ring
      have heq2 : t ^ (d - 1) * (Crest_loss / s₀) * Budget.loss t =
          t ^ (d - 1) * ((Crest_loss / s₀) * Budget.loss t) := by ring
      linarith only [h2, heq1, heq2]
    have hsplit_M : t ^ (d - 1) * (Crest0 * (liouville Ω).real Gᶜ + Crest_loss * Real.sqrt h) / s₀ =
        t ^ (d - 1) * ((Crest0 / s₀) * (liouville Ω).real Gᶜ) +
        t ^ (d - 1) * (Crest_loss * Real.sqrt h) / s₀ := by ring
    rw [hsplit_M]
    have hsum_le : t ^ (d - 1) * ((Crest0 / s₀) * (liouville Ω).real Gᶜ) +
          t ^ (d - 1) * (Crest_loss * Real.sqrt h) / s₀ + B * h ^ 2 / s₀ ^ (d + 2) ≤
        t ^ (d - 1) * ((Crest0 / s₀) * (liouville Ω).real Gᶜ +
          (Crest_loss / s₀ + B / s₀ ^ (d + 2)) * Budget.loss t) := by
      have heq : t ^ (d - 1) * ((Crest0 / s₀) * (liouville Ω).real Gᶜ +
          (Crest_loss / s₀ + B / s₀ ^ (d + 2)) * Budget.loss t) =
        t ^ (d - 1) * ((Crest0 / s₀) * (liouville Ω).real Gᶜ) +
        t ^ (d - 1) * ((Crest_loss / s₀) * Budget.loss t) +
        t ^ (d - 1) * ((B / s₀ ^ (d + 2)) * Budget.loss t) := by ring
      linarith only [hL_term, hB_term, heq]
    exact (mul_le_mul_of_nonneg_left hsum_le hCtaub.le).trans_eq (by ring)
  have hshort_final : |totalConvF h S s₀ (1 / h) -
        (a d * vol Ω * h ^ (-(d : ℝ)) + w.sign * b d * surf Ω * h ^ (1 - (d : ℝ)))| ≤
      t ^ (d - 1) * (Cshort * Budget.loss t) := by
    have h1 := hshort_h.2
    rw [hhd_eq]
    rw [hhd_eq, ← hloss_eq] at h1
    exact h1.trans_eq (by ring)
  -- Final triangle inequality!
  rw [herr_decomp]
  have htri : |(2 * Real.pi * h) ^ (-(d : ℝ)) *
        (∫ z in G, (packetSharp Ω h S z - packetConvF Ω h S s₀ z (1 / h)) ∂liouville Ω) +
        (restSharp Ω h S G - restConvF Ω h S s₀ G (1 / h)) +
        (totalConvF h S s₀ (1 / h) -
          (a d * vol Ω * h ^ (-(d : ℝ)) + w.sign * b d * surf Ω * h ^ (1 - (d : ℝ))))| ≤
      (2 * Real.pi * h) ^ (-(d : ℝ)) *
        |∫ z in G, (packetSharp Ω h S z - packetConvF Ω h S s₀ z (1 / h)) ∂liouville Ω| +
      |restSharp Ω h S G - restConvF Ω h S s₀ G (1 / h)| +
      |totalConvF h S s₀ (1 / h) -
        (a d * vol Ω * h ^ (-(d : ℝ)) + w.sign * b d * surf Ω * h ^ (1 - (d : ℝ)))| := by
    have h1 := abs_add_le
      ((2 * Real.pi * h) ^ (-(d : ℝ)) *
        (∫ z in G, (packetSharp Ω h S z - packetConvF Ω h S s₀ z (1 / h)) ∂liouville Ω) +
        (restSharp Ω h S G - restConvF Ω h S s₀ G (1 / h)))
      (totalConvF h S s₀ (1 / h) -
        (a d * vol Ω * h ^ (-(d : ℝ)) + w.sign * b d * surf Ω * h ^ (1 - (d : ℝ))))
    have h2 := abs_add_le
      ((2 * Real.pi * h) ^ (-(d : ℝ)) *
        (∫ z in G, (packetSharp Ω h S z - packetConvF Ω h S s₀ z (1 / h)) ∂liouville Ω))
      (restSharp Ω h S G - restConvF Ω h S s₀ G (1 / h))
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi * h) _)] at h2
    linarith only [h1, h2]
  have hcomb := htri.trans (add_le_add (add_le_add hgood_int_bound hrest_final) hshort_final)
  refine hcomb.trans ?_
  have h1 : 0 ≤ (liouville Ω).real Gᶜ := measureReal_nonneg
  have h2 : 0 ≤ ∫ z in G, 1 / Budget.duration Ω L (t ^ (-β)) z ∂liouville Ω :=
    integral_nonneg fun z => one_div_nonneg.mpr (Budget.duration_nonneg Ω L (t ^ (-β)) z)
  have h3 : 0 ≤ Budget.loss t := le_trans hh.le hh_le_loss
  have htd0 : 0 ≤ t ^ (d - 1) := by positivity
  have hgood_loss : (2 * Real.pi) ^ (-(d : ℝ)) * Vtot * Cgood2 * h ≤
      (2 * Real.pi) ^ (-(d : ℝ)) * Vtot * Cgood2 * Budget.loss t :=
    mul_le_mul_of_nonneg_left hh_le_loss (by positivity)
  have hA1 : Ctaub * Crest0 / s₀ ≤ A₁ := by dsimp only [A₁]; linarith only
  have hA2 : (2 * Real.pi) ^ (-(d : ℝ)) * Cgood1 ≤ A₂ := by dsimp only [A₂]; linarith only
  have hA3 : (2 * Real.pi) ^ (-(d : ℝ)) * Vtot * Cgood2 +
      Ctaub * (Crest_loss / s₀ + B / s₀ ^ (d + 2)) + Cshort ≤ A₃ := by dsimp only [A₃]; linarith only
  have hinner : ((2 * Real.pi) ^ (-(d : ℝ)) * Cgood1 *
        (∫ z in G, 1 / Budget.duration Ω L (t ^ (-β)) z ∂liouville Ω) +
        (2 * Real.pi) ^ (-(d : ℝ)) * Vtot * Cgood2 * h) +
      ((Ctaub * Crest0 / s₀) * (liouville Ω).real Gᶜ +
        Ctaub * (Crest_loss / s₀ + B / s₀ ^ (d + 2)) * Budget.loss t) +
      (Cshort * Budget.loss t) ≤
      A₁ * (liouville Ω).real Gᶜ +
      A₂ * (∫ z in G, 1 / Budget.duration Ω L (t ^ (-β)) z ∂liouville Ω) +
      A₃ * Budget.loss t := by
    have ha1 := mul_le_mul_of_nonneg_right hA1 h1
    have ha2 := mul_le_mul_of_nonneg_right hA2 h2
    have ha3 := mul_le_mul_of_nonneg_right hA3 h3
    have hexp : ((2 * Real.pi) ^ (-(d : ℝ)) * Vtot * Cgood2 +
          Ctaub * (Crest_loss / s₀ + B / s₀ ^ (d + 2)) + Cshort) * Budget.loss t =
        (2 * Real.pi) ^ (-(d : ℝ)) * Vtot * Cgood2 * Budget.loss t +
        Ctaub * (Crest_loss / s₀ + B / s₀ ^ (d + 2)) * Budget.loss t +
        Cshort * Budget.loss t := by ring
    linarith only [hgood_loss, ha1, ha2, ha3, hexp]
  have hmul := mul_le_mul_of_nonneg_left hinner htd0
  have hdist : t ^ (d - 1) * (((2 * Real.pi) ^ (-(d : ℝ)) * Cgood1 *
        (∫ z in G, 1 / Budget.duration Ω L (t ^ (-β)) z ∂liouville Ω) +
        (2 * Real.pi) ^ (-(d : ℝ)) * Vtot * Cgood2 * h) +
      ((Ctaub * Crest0 / s₀) * (liouville Ω).real Gᶜ +
        Ctaub * (Crest_loss / s₀ + B / s₀ ^ (d + 2)) * Budget.loss t) +
      (Cshort * Budget.loss t)) =
      t ^ (d - 1) * ((2 * Real.pi) ^ (-(d : ℝ)) * Cgood1 *
        (∫ z in G, 1 / Budget.duration Ω L (t ^ (-β)) z ∂liouville Ω) +
        (2 * Real.pi) ^ (-(d : ℝ)) * Vtot * Cgood2 * h) +
      t ^ (d - 1) * ((Ctaub * Crest0 / s₀) * (liouville Ω).real Gᶜ +
        Ctaub * (Crest_loss / s₀ + B / s₀ ^ (d + 2)) * Budget.loss t) +
      t ^ (d - 1) * (Cshort * Budget.loss t) := by ring
  linarith only [hmul, hdist]

/-- Unconditional discharge of BOTH **`TheoremC`** AND **`Packets.ReflectedGrid`**
(1/3 of `R9Gate`) from `ShortTimeExpansion` and `PacketComparison`! -/
theorem theoremC_and_reflectedGrid_of_short_and_packets
    (hshort : ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω → ∀ (w : Wall) (S : Spectrum d),
      BasisFor Ω (w.D Ω) 0 S → ShortTimeExpansion Ω w S)
    (hpack : ∀ (d : ℕ) (Ω : Set (V d)) (hΩ : Domain Ω) (w : Wall) (S : Spectrum d)
      (hS : BasisFor Ω (w.D Ω) 0 S) (β : ℝ), 0 < β → β < 1 / 2 → PacketComparison hΩ hS β) :
    TheoremC ∧ Packets.ReflectedGrid := by
  have hC : TheoremC := by
    apply theoremC_of_closed_packets
    intro d Ω hΩ w β hβ hβ'
    obtain ⟨S, hS⟩ := Boundary.wall_basis hΩ w
    exact ⟨S, hS, packetEstimate_of_short_and_packets hΩ hS hβ
      (hshort d Ω hΩ w S hS) (hpack d Ω hΩ w S hS β hβ hβ')⟩
  refine ⟨hC, ?_⟩
  rw [Packets.reflected_iff, Windows.octaves_iff, Windows.mesh_iff, sparse_iff_closed]
  exact theoremC_iff_closed.mp hC

end Weyl.Dyn
