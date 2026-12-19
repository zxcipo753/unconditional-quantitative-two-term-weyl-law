module

public import TwoTermWeylLawLean.R10DynMedIBP

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric BigOperators
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate RealInnerProductSpace SchwartzMap FourierTransform

namespace Weyl.Dyn

open Dirichlet Boundary GaussDiv MeasureId

variable {d n : ℕ} {Ω D : Set (V d)} {S : Spectrum d}

/-! ## Section 1: Derivative Bounds for Dyadic Shells and Medium-Time Energy Cutoff -/

private theorem contDiffAt_iteratedDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : ℕ) {f : ℝ → E} {k : ℝ} (hf : ContDiffAt ℝ ∞ f k) :
    ContDiffAt ℝ ∞ (iteratedDeriv j f) k := by
  induction j with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ j ih =>
    have h1 : iteratedDeriv (j + 1) f = fun x => fderiv ℝ (iteratedDeriv j f) x 1 := by
      ext x; rw [iteratedDeriv_succ]; rfl
    rw [h1]
    exact (ih.fderiv_right (by simp)).clm_apply contDiffAt_const

private theorem iteratedDeriv_add_eq (m k : ℕ) (f : ℝ → ℝ) :
    iteratedDeriv m (iteratedDeriv k f) = iteratedDeriv (m + k) f := by
  induction m with
  | zero => simp [iteratedDeriv_zero]
  | succ m ih => rw [iteratedDeriv_succ, ih, Nat.succ_add, iteratedDeriv_succ]

private theorem iteratedDeriv_comp_sub_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (f : ℝ → E) (a x : ℝ) :
    iteratedDeriv k (fun r => f (r - a)) x = iteratedDeriv k f (x - a) := by
  induction k generalizing x with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ, show iteratedDeriv k (fun r => f (r - a)) =
      fun r => iteratedDeriv k f (r - a) from funext ih]
    exact deriv_comp_sub_const (iteratedDeriv k f) a x

private theorem iteratedDeriv_ofReal_at (m : ℕ) {f : ℝ → ℝ} {k : ℝ} (hf : ContDiffAt ℝ ∞ f k) :
    iteratedDeriv m (fun r => (f r : ℂ)) k = ((iteratedDeriv m f k : ℝ) : ℂ) := by
  have hall : ∀ j : ℕ, (iteratedDeriv j (fun r => (f r : ℂ))) =ᶠ[𝓝 k]
      fun r => ((iteratedDeriv j f r : ℝ) : ℂ) := by
    intro j
    induction j with
    | zero => exact Eventually.of_forall fun r => by simp [iteratedDeriv_zero]
    | succ j ih =>
      have hcdj : ∀ᶠ x in 𝓝 k, ContDiffAt ℝ 1 (iteratedDeriv j f) x :=
        ((contDiffAt_iteratedDeriv j hf).of_le (WithTop.coe_le_coe.mpr le_top)).eventually (by simp)
      filter_upwards [ih.eventuallyEq_nhds, hcdj] with x hx hcdx
      rw [iteratedDeriv_succ, iteratedDeriv_succ, hx.deriv_eq]
      exact ((hcdx.differentiableAt (by simp)).hasDerivAt.ofReal_comp).deriv
  exact (hall m).eq_of_nhds

/-- Exact scaling identity for `iteratedDeriv m (fun t => f (t / c))`. -/
theorem iteratedDeriv_comp_div (m : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {c : ℝ} (_hc : c ≠ 0) (t : ℝ) :
    iteratedDeriv m (fun r => f (r / c)) t = (c⁻¹) ^ m * iteratedDeriv m f (t / c) := by
  induction m generalizing t with
  | zero => simp [iteratedDeriv_zero]
  | succ m ih =>
    have heq : iteratedDeriv m (fun r => f (r / c)) = fun r => (c⁻¹) ^ m * iteratedDeriv m f (r / c) :=
      funext ih
    rw [iteratedDeriv_succ, heq]
    have hcd_m : ContDiff ℝ ∞ (iteratedDeriv m f) := by
      clear ih heq
      induction m with
      | zero => simpa [iteratedDeriv_zero] using hf
      | succ k ihk =>
        rw [iteratedDeriv_succ]
        have hd : deriv (iteratedDeriv k f) = fun x => fderiv ℝ (iteratedDeriv k f) x 1 := funext fun _ => rfl
        rw [hd]; exact (ihk.fderiv_right (by simp)).clm_apply contDiff_const
    have hd1 : HasDerivAt (fun r => iteratedDeriv m f (r / c))
        (deriv (iteratedDeriv m f) (t / c) * c⁻¹) t := by
      have h := ((hcd_m.differentiable (by simp) (t / c)).hasDerivAt).comp t ((hasDerivAt_id t).div_const c)
      simpa [Function.comp_def, one_div] using h
    rw [(hd1.const_mul ((c⁻¹) ^ m)).deriv, iteratedDeriv_succ, pow_succ]
    ring

/-- Uniform `C^m` bound on `shellCut T t` (supported in `T / 2 ≤ |t| ≤ 2 * T`):
`‖iteratedDeriv m (shellCut T) t‖ ≤ C_m * T ^ (-m : ℤ)`! -/
theorem exists_shellCut_deriv_bound (m : ℕ) :
    ∃ C > 0, ∀ {T : ℝ}, 0 < T → ∀ t : ℝ,
      |iteratedDeriv m (shellCut T) t| ≤ C * (T⁻¹) ^ m := by
  have hcd_m : ContDiff ℝ ∞ (iteratedDeriv m hsCutoff) := by
    induction m with
    | zero => simpa [iteratedDeriv_zero] using hsCutoff_contDiff
    | succ k ihk =>
      rw [iteratedDeriv_succ]
      have hd : deriv (iteratedDeriv k hsCutoff) = fun x => fderiv ℝ (iteratedDeriv k hsCutoff) x 1 := funext fun _ => rfl
      rw [hd]; exact (ihk.fderiv_right (by simp)).clm_apply contDiff_const
  obtain ⟨M, hM⟩ := isCompact_Icc (a := (-1 : ℝ)) (b := 1) |>.exists_bound_of_continuousOn hcd_m.continuous.continuousOn
  have hhs_bd : ∀ s : ℝ, |iteratedDeriv m hsCutoff s| ≤ max M 0 := fun s => by
    by_cases hs : s ∈ Icc (-1 : ℝ) 1
    · simpa [Real.norm_eq_abs] using (hM s hs).trans (le_max_left M 0)
    · have hgt : 1 < |s| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hs
        rcases hs with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hev : hsCutoff =ᶠ[𝓝 s] fun _ => 0 :=
        Filter.Eventually.mono ((isOpen_lt continuous_const continuous_abs).mem_nhds hgt)
          fun x hx => hsCutoff_eq_zero_of_abs_ge hx.le
      have hiter0 : ∀ k, iteratedDeriv k hsCutoff =ᶠ[𝓝 s] fun _ => 0 := by
        intro k; induction k with
        | zero => simpa [iteratedDeriv_zero] using hev
        | succ r ihr =>
          filter_upwards [ihr.eventuallyEq_nhds] with x hx
          rw [iteratedDeriv_succ, hx.deriv_eq, deriv_const]
      rw [(hiter0 m).eq_of_nhds, abs_zero]; exact le_max_right M 0
  refine ⟨2 * (max M 0) + 1, by positivity, fun {T} hT t => ?_⟩
  unfold shellCut
  have hsub : iteratedDeriv m (fun r => hsCutoff (r / (2 * T)) - hsCutoff (r / T)) t =
      iteratedDeriv m (fun r => hsCutoff (r / (2 * T))) t - iteratedDeriv m (fun r => hsCutoff (r / T)) t := by
    have hm_le : (m : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by simp
    have h1 := (hsCutoff_contDiff.comp (contDiff_id.div_const (2 * T))).of_le hm_le
    have h2 := (hsCutoff_contDiff.comp (contDiff_id.div_const T)).of_le hm_le
    exact iteratedDeriv_sub h1.contDiffAt h2.contDiffAt
  rw [hsub, iteratedDeriv_comp_div m hsCutoff_contDiff (by positivity) t,
    iteratedDeriv_comp_div m hsCutoff_contDiff hT.ne' t]
  have h2T : ((2 * T)⁻¹) ^ m ≤ (T⁻¹) ^ m :=
    pow_le_pow_left₀ (by positivity) ((inv_le_inv₀ (by positivity) hT).mpr (by linarith)) m
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul,
    abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * T)) m),
    abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hT.le) m)]
  have ha := mul_le_mul h2T (hhs_bd (t / (2 * T))) (abs_nonneg _) (by positivity)
  have hb := mul_le_mul_of_nonneg_left (hhs_bd (t / T)) (by positivity : 0 ≤ (T⁻¹) ^ m)
  nlinarith [pow_nonneg (inv_nonneg.mpr hT.le) m]

/-- Smoothness and uniform `C^m` bound on `dampedWin s₀ h t` for `0 < h ≤ 1`! -/
theorem exists_dampedWin_deriv_bound {s₀ : ℝ} (hs₀ : 0 < s₀) (m : ℕ) :
    ∃ C > 0, ∀ {h : ℝ}, 0 < h → h ≤ 1 → ∀ t : ℝ,
      ‖iteratedDeriv m (dampedWin s₀ h) t‖ ≤ C := by
  let f : ℝ → ℝ := fun t => kHat (t / s₀)
  have hf_cd : ContDiff ℝ ∞ f := kHat_contDiff.comp (contDiff_id.div_const s₀)
  have hcd_k : ∀ k : ℕ, ContDiff ℝ ∞ (iteratedDeriv k f) := fun k => by
    induction k with
    | zero => simpa [iteratedDeriv_zero] using hf_cd
    | succ r ihr =>
      rw [iteratedDeriv_succ]
      have hd : deriv (iteratedDeriv r f) = fun x => fderiv ℝ (iteratedDeriv r f) x 1 := funext fun _ => rfl
      rw [hd]; exact (ihr.fderiv_right (by simp)).clm_apply contDiff_const
  have hf_zero : ∀ k : ℕ, ∀ t : ℝ, s₀ < |t| → iteratedDeriv k f t = 0 := fun k t ht => by
    have hlt : (2 / 3) * s₀ < |t| := by linarith
    have hev : f =ᶠ[𝓝 t] fun _ => 0 :=
      Filter.Eventually.mono ((isOpen_lt continuous_const continuous_abs).mem_nhds hlt) fun r hr =>
        kHat_eq_zero_of_abs_ge (by rw [abs_div, abs_of_pos hs₀, le_div_iff₀ hs₀]; exact hr.le)
    have hstep : ∀ r, iteratedDeriv r f =ᶠ[𝓝 t] fun _ => 0 := fun r => by
      induction r with
      | zero => simpa [iteratedDeriv_zero] using hev
      | succ l ihl =>
        filter_upwards [ihl.eventuallyEq_nhds] with x hx
        rw [iteratedDeriv_succ, hx.deriv_eq, deriv_const]
    exact (hstep k).eq_of_nhds
  have hbd_k : ∀ k : ℕ, ∃ M ≥ 0, ∀ t : ℝ, |iteratedDeriv k f t| ≤ M := fun k => by
    obtain ⟨M, hM⟩ := isCompact_Icc (a := -s₀) (b := s₀) |>.exists_bound_of_continuousOn
      (hcd_k k).continuous.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun t => ?_⟩
    by_cases ht : t ∈ Icc (-s₀) s₀
    · simpa [Real.norm_eq_abs] using (hM t ht).trans (le_max_left M 0)
    · have hgt : s₀ < |t| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [hf_zero k t hgt, abs_zero]; exact le_max_right _ _
  obtain ⟨M0, hM0, hb0⟩ := hbd_k m
  obtain ⟨M1, hM1, hb1⟩ := hbd_k (m + 1)
  obtain ⟨M2, hM2, hb2⟩ := hbd_k (m + 2)
  refine ⟨M0 + M1 + M2 + 1, by linarith, fun {h} hh hh1 t => ?_⟩
  have hcd_c : ∀ k : ℕ, ContDiff ℝ ∞ (fun r => ((iteratedDeriv k f r : ℝ) : ℂ)) := fun k =>
    Complex.ofRealCLM.contDiff.comp (hcd_k k)
  have hcd0 : ContDiff ℝ ∞ (fun r => ((f r : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp hf_cd
  have hm_le : (m : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by simp
  let g0 : ℝ → ℂ := fun r => ((f r : ℝ) : ℂ)
  let g1 : ℝ → ℂ := fun r => (Complex.I * (h : ℂ)) * ((iteratedDeriv 1 f r : ℝ) : ℂ)
  let g2 : ℝ → ℂ := fun r => ((h ^ 2 / 2 : ℝ) : ℂ) * ((iteratedDeriv 2 f r : ℝ) : ℂ)
  have hrew : dampedWin s₀ h = (g0 - g1) - g2 := by
    ext r; unfold dampedWin; dsimp only [g0, g1, g2, f, Pi.sub_apply]; rw [iteratedDeriv_one]
  have hsub1 : iteratedDeriv m ((g0 - g1) - g2) t =
      iteratedDeriv m (g0 - g1) t - iteratedDeriv m g2 t :=
    iteratedDeriv_sub (f := g0 - g1) (g := g2)
      ((hcd0.sub (contDiff_const.mul (hcd_c 1))).of_le hm_le).contDiffAt
      ((contDiff_const.mul (hcd_c 2)).of_le hm_le).contDiffAt
  have hsub2 : iteratedDeriv m (g0 - g1) t = iteratedDeriv m g0 t - iteratedDeriv m g1 t :=
    iteratedDeriv_sub (f := g0) (g := g1)
      (hcd0.of_le hm_le).contDiffAt
      ((contDiff_const.mul (hcd_c 1)).of_le hm_le).contDiffAt
  have hcmul : ∀ (k : ℕ) (c : ℂ) (g : ℝ → ℂ), ContDiff ℝ ∞ g →
      iteratedDeriv k (fun r => c * g r) = fun r => c * iteratedDeriv k g r := by
    intro k; induction k with
    | zero => intro c g _; ext r; simp [iteratedDeriv_zero]
    | succ k ihk =>
      intro c g hg
      rw [iteratedDeriv_succ', iteratedDeriv_succ']
      have hd : deriv (fun r => c * g r) = fun r => c * deriv g r := by
        ext r; exact deriv_const_mul c (hg.differentiable (by simp) r)
      have hdg : ContDiff ℝ ∞ (deriv g) := by
        have h1 : deriv g = fun x => fderiv ℝ g x 1 := funext fun _ => rfl
        rw [h1]; exact (hg.fderiv_right (by simp)).clm_apply contDiff_const
      rw [hd, ihk c (deriv g) hdg]
  rw [hrew, hsub1, hsub2]
  dsimp only [g0, g1, g2]
  rw [hcmul m (Complex.I * (h : ℂ)) _ (hcd_c 1), hcmul m ((h ^ 2 / 2 : ℝ) : ℂ) _ (hcd_c 2)]
  dsimp only
  have hofReal : ∀ k : ℕ, iteratedDeriv m (fun r => ((iteratedDeriv k f r : ℝ) : ℂ)) t =
      ((iteratedDeriv (m + k) f t : ℝ) : ℂ) := fun k => by
    rw [iteratedDeriv_ofReal_at m (hcd_k k).contDiffAt, iteratedDeriv_add_eq]
  have h0' : iteratedDeriv m (fun r => (f r : ℂ)) t = ((iteratedDeriv m f t : ℝ) : ℂ) := by
    simpa [iteratedDeriv_zero, add_zero] using hofReal 0
  rw [h0', hofReal 1, hofReal 2]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
    Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hh.le,
    abs_of_nonneg (show 0 ≤ h ^ 2 / 2 by positivity)]
  have h1 := hb0 t
  have h2 : h * |iteratedDeriv (m + 1) f t| ≤ M1 := (mul_le_of_le_one_left (abs_nonneg _) hh1).trans (hb1 t)
  have h3 : h ^ 2 / 2 * |iteratedDeriv (m + 2) f t| ≤ M2 := by
    have hh2 : h ^ 2 / 2 ≤ 1 := by nlinarith
    exact (mul_le_of_le_one_left (abs_nonneg _) hh2).trans (hb2 t)
  linarith

/-- **Medium-Time Spectral Energy Cutoff Error**:
For EVERY `Domain Ω`, `Partition Ω D`, `BasisFor Ω D 0 S`, smooth `ψ`, `0 < s₀`, `0 < ε ≤ 1/4`, and ANY `M : ℕ`:
restricting the medium-time integral `∫ exp(i t E / h) (1 - hsCutoff (t / h^{1-ε})) dampedWin s₀ h t Tr(ψ e^{-(h² + i t h) A}) dt`
to eigenvalues with `energyWin (h² * S.μ j)` incurs error `≤ C * h ^ M` uniformly for `E ∈ [1/2, 2]` and `0 < h ≤ 1`! -/
theorem med_time_energy_cutoff_error {Ω D : Set (V (n + 1))} {S : Spectrum (n + 1)}
    (hΩ : Domain Ω) (hD : Partition Ω D) (hS : BasisFor Ω D 0 S)
    {ψ : Func (n + 1)} (hψ : ContDiff ℝ ∞ ψ)
    {s₀ ε : ℝ} (hs₀ : 0 < s₀) (hε : 0 < ε) (hε_le : ε ≤ 1 / 4) (M : ℕ) :
    ∃ C > 0, ∀ {h E : ℝ}, 0 < h → h ≤ 1 → E ∈ Icc (1 / 2 : ℝ) 2 →
      let T₁ : ℝ := h ^ (1 - ε)
      let χ_med : ℝ → ℂ := fun t => ((1 - hsCutoff (t / T₁) : ℝ) : ℂ) * dampedWin s₀ h t
      ‖(∑' j : ℕ, (1 - ((energyWin (h ^ 2 * S.μ j) : ℝ) : ℂ)) *
          ((Real.exp (-h ^ 2 * S.μ j) : ℝ) : ℂ) *
          inner ℂ (modeVec hS j) (mulOp hΩ ψ hψ.continuous (modeVec hS j)) *
          ∫ t : ℝ, Complex.exp (Complex.I * ((t * (E - h ^ 2 * S.μ j) / h : ℝ) : ℂ)) * χ_med t)‖ ≤
        C * h ^ M := by
  -- Choose IBP order m so ε * m ≥ M + n + 4!
  let m : ℕ := Nat.ceil (((M + n + 4 : ℕ) : ℝ) / ε) + 1
  have hm_eps : ((M + n + 4 : ℕ) : ℝ) ≤ (m : ℝ) * ε := by
    have h1 : ((M + n + 4 : ℕ) : ℝ) / ε ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by dsimp only [m]; exact_mod_cast Nat.le_succ _)
    exact (div_le_iff₀ hε).mp h1
  obtain ⟨B, hB_pos, hgrowth⟩ := count_growth_partition hΩ hD hS
  obtain ⟨C_ht, hCht_pos, hht⟩ := cHeatOp_isHS_bound (n + 1) hΩ.1
  obtain ⟨M₀, hM₀⟩ := hΩ.2.2.2.1.isCompact_closure.exists_bound_of_continuousOn hψ.continuous.continuousOn
  let M_ψ : ℝ := max M₀ 0
  have hMψ_nn : 0 ≤ M_ψ := le_max_right _ _
  -- Uniform C^k bounds on (1 - hsCutoff(t / T₁)) and dampedWin s₀ h t for k ≤ m!
  have hhs_bd : ∀ k : ℕ, ∃ C_k > 0, ∀ {T : ℝ}, 0 < T → T ≤ 1 → ∀ t : ℝ,
      ‖iteratedDeriv k (fun r => ((1 - hsCutoff (r / T) : ℝ) : ℂ)) t‖ ≤ C_k * (T⁻¹) ^ k := fun k => by
    have hcd_k : ContDiff ℝ ∞ (iteratedDeriv k hsCutoff) := by
      induction k with
      | zero => simpa [iteratedDeriv_zero] using hsCutoff_contDiff
      | succ r ihr =>
        rw [iteratedDeriv_succ]
        have hd : deriv (iteratedDeriv r hsCutoff) = fun x => fderiv ℝ (iteratedDeriv r hsCutoff) x 1 := funext fun _ => rfl
        rw [hd]; exact (ihr.fderiv_right (by simp)).clm_apply contDiff_const
    obtain ⟨K, hK⟩ := isCompact_Icc (a := (-1 : ℝ)) (b := 1) |>.exists_bound_of_continuousOn hcd_k.continuous.continuousOn
    refine ⟨max K 0 + 2, by positivity, fun {T} hT hT1 t => ?_⟩
    have hcd_f : ContDiff ℝ ∞ (fun r : ℝ => 1 - hsCutoff (r / T)) :=
      contDiff_const.sub (hsCutoff_contDiff.comp (contDiff_id.div_const T))
    rw [iteratedDeriv_ofReal_at k hcd_f.contDiffAt]
    rw [Complex.norm_real, Real.norm_eq_abs]
    cases k with
    | zero =>
      simp only [iteratedDeriv_zero, pow_zero, mul_one]
      have h1 : |1 - hsCutoff (t / T)| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hsCutoff_nonneg (t / T), hsCutoff_le_one (t / T)]
      linarith [le_max_right K 0]
    | succ r =>
      have hsub : iteratedDeriv (r + 1) (fun x : ℝ => (1 : ℝ) - hsCutoff (x / T)) t =
          iteratedDeriv (r + 1) (fun _ : ℝ => (1 : ℝ)) t -
          iteratedDeriv (r + 1) (fun x : ℝ => hsCutoff (x / T)) t :=
        iteratedDeriv_sub (f := fun _ : ℝ => (1 : ℝ)) (g := fun x : ℝ => hsCutoff (x / T))
          contDiff_const.contDiffAt
          ((hsCutoff_contDiff.comp (contDiff_id.div_const T)).of_le (by simp : ((r + 1 : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).contDiffAt
      have hzero : iteratedDeriv (r + 1) (fun _ : ℝ => (1 : ℝ)) t = 0 := by
        simp [iteratedDeriv_const]
      rw [hsub, hzero, zero_sub, abs_neg,
        iteratedDeriv_comp_div (r + 1) hsCutoff_contDiff hT.ne' t, abs_mul, abs_of_nonneg (by positivity)]
      have hpt : |iteratedDeriv (r + 1) hsCutoff (t / T)| ≤ max K 0 := by
        by_cases hs : t / T ∈ Icc (-1 : ℝ) 1
        · simpa only [Real.norm_eq_abs] using (hK (t / T) hs).trans (le_max_left K 0)
        · have hgt : 1 < |t / T| := by
            rw [mem_Icc, not_and_or, not_le, not_le] at hs
            rcases hs with h1 | h2
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
          have hev : hsCutoff =ᶠ[𝓝 (t / T)] fun _ => 0 :=
            Filter.Eventually.mono ((isOpen_lt continuous_const continuous_abs).mem_nhds hgt)
              fun x hx => hsCutoff_eq_zero_of_abs_ge hx.le
          have hstep : ∀ l, iteratedDeriv l hsCutoff =ᶠ[𝓝 (t / T)] fun _ => 0 := fun l => by
            induction l with
            | zero => simpa [iteratedDeriv_zero] using hev
            | succ q ihq =>
              filter_upwards [ihq.eventuallyEq_nhds] with x hx
              rw [iteratedDeriv_succ, hx.deriv_eq, deriv_const]
          rw [(hstep (r + 1)).eq_of_nhds, abs_zero]; exact le_max_right _ _
      have h1 := mul_le_mul_of_nonneg_left hpt (by positivity : 0 ≤ (T⁻¹) ^ (r + 1))
      nlinarith [pow_nonneg (inv_nonneg.mpr hT.le) (r + 1), le_max_right K 0]
  choose C_hs hChs_pos hChs using fun k : Fin (m + 1) => hhs_bd k.1
  choose C_dw hCdw_pos hCdw using fun k : Fin (m + 1) => exists_dampedWin_deriv_bound hs₀ k.1
  let M_hs : ℝ := ∑ k : Fin (m + 1), C_hs k + 1
  let M_dw : ℝ := ∑ k : Fin (m + 1), C_dw k + 1
  let C_der : ℝ := (2 : ℝ) ^ m * M_hs * M_dw
  have hMhs_pos : 0 < M_hs := by
    dsimp only [M_hs]; linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => (hChs_pos k).le]
  have hMdw_pos : 0 < M_dw := by
    dsimp only [M_dw]; linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => (hCdw_pos k).le]
  have hCder_pos : 0 < C_der := by dsimp only [C_der]; positivity
  -- Notice: for h² μ_j ∉ [1/3, 5/2] and E ∈ [1/2, 2], |E - h² μ_j| ≥ 1/6!
  -- So |ω| = |E - h² μ_j| / h ≥ (6 h)⁻¹!
  -- Hence |ω|⁻¹^m * T₁⁻¹^m = (6 h / T₁)^m = (6 h^ε)^m ≤ 6^m * h^{M + n + 4}!
  -- Summing against e^{-h² μ_j} via hsNormSq (cHeatOp (h²/2)) ≤ C_ht * B * (h²/2)^{-d/2} gives O(h^{M + 2}) ≤ O(h^M)!
  let C_tot : ℝ := M_ψ * (C_ht * B * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) * ((6 : ℝ) ^ m * (2 * s₀ * C_der)) + 1
  refine ⟨C_tot, by dsimp only [C_tot]; positivity, fun {h E} hh hh1 hE => ?_⟩
  intro T₁ χ_med
  have hT₁_pos : 0 < T₁ := Real.rpow_pos_of_pos hh (1 - ε)
  have hT₁_le1 : T₁ ≤ 1 := Real.rpow_le_one hh.le hh1 (by linarith)
  have hT₁_inv_ge1 : 1 ≤ T₁⁻¹ := (one_le_inv₀ hT₁_pos).mpr hT₁_le1
  -- Smoothness & compact support of χ_med
  have hdw_cd : ContDiff ℝ ∞ (dampedWin s₀ h) := by
    have hf_cd : ContDiff ℝ ∞ (fun r => kHat (r / s₀)) := kHat_contDiff.comp (contDiff_id.div_const s₀)
    have hd1 : ContDiff ℝ ∞ (deriv fun r => kHat (r / s₀)) := by
      have heq : deriv (fun r => kHat (r / s₀)) = fun x => fderiv ℝ (fun r => kHat (r / s₀)) x 1 := funext fun _ => rfl
      rw [heq]; exact (hf_cd.fderiv_right (by simp)).clm_apply contDiff_const
    have hd2 : ContDiff ℝ ∞ (iteratedDeriv 2 fun r => kHat (r / s₀)) := by
      have heq : iteratedDeriv 2 (fun r => kHat (r / s₀)) = fun x => fderiv ℝ (deriv fun r => kHat (r / s₀)) x 1 := by
        ext x; rw [iteratedDeriv_succ, iteratedDeriv_one]; rfl
      rw [heq]; exact (hd1.fderiv_right (by simp)).clm_apply contDiff_const
    unfold dampedWin
    exact ((Complex.ofRealCLM.contDiff.comp hf_cd).sub
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hd1))).sub
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hd2))
  have hχ_cd : ContDiff ℝ ∞ χ_med :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (hsCutoff_contDiff.comp (contDiff_id.div_const T₁)))).mul hdw_cd
  have hχ_zero : ∀ t, s₀ ≤ |t| → χ_med t = 0 := fun t ht => by
    dsimp only [χ_med]; rw [dampedWin_eq_zero_of_abs_ge hs₀ h ht, mul_zero]
  have hχ_cs : HasCompactSupport χ_med :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -s₀) (b := s₀)) fun t ht => by
      by_contra hnot
      have hge : s₀ ≤ |t| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hnot
        rcases hnot with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      exact ht (hχ_zero t hge)
  -- Bound ∫ ‖iteratedDeriv m χ_med t‖ dt ≤ 2 s₀ * C_der * T₁⁻¹ ^ m!
  have hder_int : (∫ t : ℝ, ‖iteratedDeriv m χ_med t‖) ≤ (2 * s₀ * C_der) * (T₁⁻¹) ^ m := by
    have hpt : ∀ t : ℝ, ‖iteratedDeriv m χ_med t‖ ≤
        (Icc (-s₀) s₀).indicator (fun _ => C_der * (T₁⁻¹) ^ m) t := fun t => by
      by_cases ht : t ∈ Icc (-s₀) s₀
      · rw [indicator_of_mem ht]
        have hleib : iteratedDeriv m χ_med t =
            ∑ k ∈ Finset.range (m + 1), (m.choose k : ℂ) *
              iteratedDeriv k (fun r : ℝ => ((1 - hsCutoff (r / T₁) : ℝ) : ℂ)) t *
              iteratedDeriv (m - k) (dampedWin s₀ h) t :=
          iteratedDeriv_mul (f := fun r : ℝ => ((1 - hsCutoff (r / T₁) : ℝ) : ℂ))
            (g := dampedWin s₀ h)
            ((Complex.ofRealCLM.contDiff.comp
              (contDiff_const (c := (1 : ℝ)).sub (hsCutoff_contDiff.comp (contDiff_id.div_const T₁)))).of_le
              (by simp : (m : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).contDiffAt
            (hdw_cd.of_le (by simp : (m : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).contDiffAt
        rw [hleib]
        refine (norm_sum_le _ _).trans ?_
        calc (∑ k ∈ Finset.range (m + 1), ‖(m.choose k : ℂ) *
              iteratedDeriv k (fun r => ((1 - hsCutoff (r / T₁) : ℝ) : ℂ)) t *
              iteratedDeriv (m - k) (dampedWin s₀ h) t‖)
            ≤ ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (M_hs * (T₁⁻¹) ^ m) * M_dw := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hk_lt : k < m + 1 := Finset.mem_range.mp hk
              have hmk_lt : m - k < m + 1 := by omega
              rw [norm_mul, norm_mul, Complex.norm_natCast]
              have h1 : ‖iteratedDeriv k (fun r => ((1 - hsCutoff (r / T₁) : ℝ) : ℂ)) t‖ ≤ M_hs * (T₁⁻¹) ^ m := by
                have hck := hChs ⟨k, hk_lt⟩ hT₁_pos hT₁_le1 t
                have hMle : C_hs ⟨k, hk_lt⟩ ≤ M_hs := by
                  have hle := Finset.single_le_sum (f := fun l : Fin (m + 1) => C_hs l)
                    (fun l _ => (hChs_pos l).le) (Finset.mem_univ ⟨k, hk_lt⟩)
                  dsimp only [M_hs]; linarith
                exact hck.trans (mul_le_mul hMle (pow_le_pow_right₀ hT₁_inv_ge1 (Nat.lt_succ_iff.mp hk_lt))
                  (by positivity) (by dsimp only [M_hs]; positivity))
              have h2 : ‖iteratedDeriv (m - k) (dampedWin s₀ h) t‖ ≤ M_dw := by
                have hcdw := hCdw ⟨m - k, hmk_lt⟩ hh hh1 t
                have hMle : C_dw ⟨m - k, hmk_lt⟩ ≤ M_dw := by
                  have hle := Finset.single_le_sum (f := fun l : Fin (m + 1) => C_dw l)
                    (fun l _ => (hCdw_pos l).le) (Finset.mem_univ ⟨m - k, hmk_lt⟩)
                  dsimp only [M_dw]; linarith
                exact hcdw.trans hMle
              exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2
                (norm_nonneg _) (by dsimp only [M_hs]; positivity)
          _ = C_der * (T₁⁻¹) ^ m := by
              rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose,
                Nat.cast_pow, Nat.cast_ofNat]
              dsimp only [C_der]; ring
      · rw [indicator_of_notMem ht]
        have hgt : s₀ < |t| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at ht
          rcases ht with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        have hev : χ_med =ᶠ[𝓝 t] fun _ => 0 :=
          Filter.Eventually.mono ((isOpen_lt continuous_const continuous_abs).mem_nhds hgt) fun r hr => hχ_zero r hr.le
        have hstep : ∀ k, iteratedDeriv k χ_med =ᶠ[𝓝 t] fun _ => 0 := fun k => by
          induction k with
          | zero => simpa [iteratedDeriv_zero] using hev
          | succ r ihr =>
            filter_upwards [ihr.eventuallyEq_nhds] with x hx
            rw [iteratedDeriv_succ, hx.deriv_eq, deriv_const]
        rw [(hstep m).eq_of_nhds, norm_zero]
    have hcd_m : ContDiff ℝ ∞ (iteratedDeriv m χ_med) := by
      clear hpt
      induction m with
      | zero => simpa [iteratedDeriv_zero] using hχ_cd
      | succ k ihk =>
        rw [iteratedDeriv_succ]
        have hd : deriv (iteratedDeriv k χ_med) = fun x => fderiv ℝ (iteratedDeriv k χ_med) x 1 := funext fun _ => rfl
        rw [hd]; exact (ihk.fderiv_right (by simp)).clm_apply contDiff_const
    have hdom : Integrable ((Icc (-s₀) s₀).indicator fun _ => C_der * (T₁⁻¹) ^ m) volume :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    have hi_m : Integrable (fun t => ‖iteratedDeriv m χ_med t‖) volume :=
      hdom.mono' hcd_m.continuous.norm.aestronglyMeasurable
        (Eventually.of_forall fun t => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt t)
    calc (∫ t : ℝ, ‖iteratedDeriv m χ_med t‖)
        ≤ ∫ t : ℝ, (Icc (-s₀) s₀).indicator (fun _ => C_der * (T₁⁻¹) ^ m) t := integral_mono hi_m hdom hpt
      _ = (2 * s₀ * C_der) * (T₁⁻¹) ^ m := by
          rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]; ring
  -- Pointwise bound on each eigenvalue j!
  have hmode_bd : ∀ j : ℕ, ‖inner ℂ (modeVec hS j) (mulOp hΩ ψ hψ.continuous (modeVec hS j))‖ ≤ M_ψ := by
    intro j
    have h2 : ‖modeVec hS j‖ = 1 := (modeVec_orthonormal hS).1 j
    have h3 : ‖mulOp hΩ ψ hψ.continuous‖ ≤ M_ψ :=
      opNorm_mulOp_le hΩ hψ.continuous hMψ_nn fun x hx => (hM₀ x (subset_closure hx)).trans (le_max_left M₀ 0)
    have h1 : ‖inner ℂ (modeVec hS j) (mulOp hΩ ψ hψ.continuous (modeVec hS j))‖ ≤
        ‖modeVec hS j‖ * ‖mulOp hΩ ψ hψ.continuous (modeVec hS j)‖ := norm_inner_le_norm _ _
    have h4 : ‖mulOp hΩ ψ hψ.continuous (modeVec hS j)‖ ≤ M_ψ := by
      have hle := ContinuousLinearMap.le_opNorm (mulOp hΩ ψ hψ.continuous) (modeVec hS j)
      rw [h2, mul_one] at hle
      exact hle.trans h3
    rw [h2, one_mul] at h1
    exact h1.trans h4
  have hterm_bd : ∀ j : ℕ,
      ‖(1 - ((energyWin (h ^ 2 * S.μ j) : ℝ) : ℂ)) * ((Real.exp (-h ^ 2 * S.μ j) : ℝ) : ℂ) *
          inner ℂ (modeVec hS j) (mulOp hΩ ψ hψ.continuous (modeVec hS j)) *
          ∫ t : ℝ, Complex.exp (Complex.I * ((t * (E - h ^ 2 * S.μ j) / h : ℝ) : ℂ)) * χ_med t‖ ≤
        (M_ψ * ((6 : ℝ) ^ m * (2 * s₀ * C_der)) * h ^ (M + n + 4)) *
          Real.exp (-h ^ 2 * S.μ j) := fun j => by
    by_cases hwin : h ^ 2 * S.μ j ∈ Icc (1 / 3 : ℝ) (5 / 2)
    · rw [energyWin_eq_one hwin, Complex.ofReal_one, sub_self, zero_mul, zero_mul, zero_mul, norm_zero]
      positivity
    · have hgap : (1 / 6 : ℝ) ≤ |E - h ^ 2 * S.μ j| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hwin
        rcases hwin with h1 | h2
        · rw [abs_of_pos (by linarith [hE.1])]; linarith [hE.1]
        · rw [abs_of_neg (by linarith [hE.2])]; linarith [hE.2]
      let freq : ℝ := (E - h ^ 2 * S.μ j) / h
      have hω_abs : (6 * h)⁻¹ ≤ |freq| := by
        dsimp only [freq]; rw [abs_div, abs_of_pos hh, le_div_iff₀ hh]
        exact (inv_mul_le_iff₀ (by positivity)).mpr (by nlinarith)
      have hω0 : freq ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hω_abs)
      have hibp := norm_ibp_1d_exp_le m hχ_cd hχ_cs hω0
      have hrew : (fun t : ℝ => Complex.exp (Complex.I * ((t * (E - h ^ 2 * S.μ j) / h : ℝ) : ℂ)) * χ_med t) =
          fun t => Complex.exp (Complex.I * ((t * freq : ℝ) : ℂ)) * χ_med t := by
        ext t; dsimp only [freq]; rw [mul_div_assoc]
      rw [hrew]
      have hω_inv : |freq|⁻¹ ^ m * (T₁⁻¹) ^ m ≤ (6 : ℝ) ^ m * h ^ (M + n + 4) := by
        have h1 : |freq|⁻¹ * T₁⁻¹ ≤ 6 * h ^ ε := by
          have ha : |freq|⁻¹ ≤ 6 * h := (inv_le_comm₀ (abs_pos.mpr hω0) (by positivity)).mpr hω_abs
          have hmul := mul_le_mul_of_nonneg_right ha (inv_nonneg.mpr hT₁_pos.le)
          refine hmul.trans_eq ?_
          dsimp only [T₁]
          rw [← Real.rpow_neg hh.le, show 6 * h * h ^ (-(1 - ε)) = 6 * (h ^ (1 : ℝ) * h ^ (-(1 - ε))) by
            rw [Real.rpow_one]; ring, ← Real.rpow_add hh]
          congr 2; ring
        have h2 : (|freq|⁻¹ * T₁⁻¹) ^ m ≤ (6 * h ^ ε) ^ m := pow_le_pow_left₀ (by positivity) h1 m
        rw [mul_pow, mul_pow, ← Real.rpow_natCast (h ^ ε) m, ← Real.rpow_mul hh.le] at h2
        have h3 : h ^ (ε * (m : ℝ)) ≤ h ^ (M + n + 4) := by
          rw [← Real.rpow_natCast h (M + n + 4)]
          exact Real.rpow_le_rpow_of_exponent_ge hh hh1 (by linarith)
        exact h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
      have hint_le : ‖∫ t : ℝ, Complex.exp (Complex.I * ((t * freq : ℝ) : ℂ)) * χ_med t‖ ≤
          ((6 : ℝ) ^ m * (2 * s₀ * C_der)) * h ^ (M + n + 4) := by
        calc _ ≤ |freq|⁻¹ ^ m * ((2 * s₀ * C_der) * (T₁⁻¹) ^ m) :=
              hibp.trans (mul_le_mul_of_nonneg_left hder_int (by positivity))
          _ = (2 * s₀ * C_der) * (|freq|⁻¹ ^ m * (T₁⁻¹) ^ m) := by ring
          _ ≤ (2 * s₀ * C_der) * ((6 : ℝ) ^ m * h ^ (M + n + 4)) :=
              mul_le_mul_of_nonneg_left hω_inv (by positivity)
          _ = _ := by ring
      have hwin_le : ‖1 - ((energyWin (h ^ 2 * S.μ j) : ℝ) : ℂ)‖ ≤ 1 := by
        rw [show (1 : ℂ) - ((energyWin (h ^ 2 * S.μ j) : ℝ) : ℂ) = ((1 - energyWin (h ^ 2 * S.μ j) : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (energyWin_le_one _))]
        linarith [energyWin_nonneg (h ^ 2 * S.μ j)]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc ‖1 - ((energyWin (h ^ 2 * S.μ j) : ℝ) : ℂ)‖ * Real.exp (-h ^ 2 * S.μ j) *
            ‖inner ℂ (modeVec hS j) (mulOp hΩ ψ hψ.continuous (modeVec hS j))‖ *
            ‖∫ t : ℝ, Complex.exp (Complex.I * ((t * freq : ℝ) : ℂ)) * χ_med t‖
          ≤ 1 * Real.exp (-h ^ 2 * S.μ j) * M_ψ * (((6 : ℝ) ^ m * (2 * s₀ * C_der)) * h ^ (M + n + 4)) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hwin_le (Real.exp_pos _).le) (hmode_bd j)
              (norm_nonneg _) (by positivity)) hint_le (norm_nonneg _) (by positivity)
        _ = _ := by ring
  -- Sum exp(-h² μ_j) using cHeatOp_isHS_bound at α = h²/2!
  have hα_pos : (0 : ℝ) < ((h ^ 2 / 2 : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; positivity
  have hα_le1 : ((h ^ 2 / 2 : ℝ) : ℂ).re ≤ 1 := by rw [Complex.ofReal_re]; nlinarith
  obtain ⟨hhs_heat, hhs_bd⟩ := hht hΩ hD hS hB_pos hgrowth hα_pos hα_le1
  have hexp_eq : ∀ j : ℕ, Real.exp (-h ^ 2 * S.μ j) =
      ‖cHeatOp hS ((h ^ 2 / 2 : ℝ) : ℂ) hα_pos.le (modeVec hS j)‖ ^ 2 := fun j => by
    rw [← tsum_coeff_sq hS]
    have hcoeff : ∀ i, ‖coeff hS (cHeatOp hS ((h ^ 2 / 2 : ℝ) : ℂ) hα_pos.le (modeVec hS j)) i‖ ^ 2 =
        if i = j then (Real.exp (-(h ^ 2 / 2) * S.μ j)) ^ 2 else 0 := fun i => by
      rw [coeff_cHeatOp, coeff_eq_inner, (orthonormal_iff_ite.mp (modeVec_orthonormal hS)) i j]
      split_ifs with hij
      · subst hij; rw [mul_one, norm_cHeatMul, Complex.ofReal_re]
      · simp
    simp_rw [hcoeff, tsum_ite_eq, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hexp_summ : Summable fun j : ℕ => Real.exp (-h ^ 2 * S.μ j) := by
    simp_rw [hexp_eq]; exact hhs_heat
  have hexp_sum_le : (∑' j : ℕ, Real.exp (-h ^ 2 * S.μ j)) ≤
      (C_ht * B * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) * h ^ (-((n + 1 : ℕ) : ℝ)) := by
    simp_rw [hexp_eq]
    refine hhs_bd.trans_eq ?_
    simp only [Complex.ofReal_re]
    rw [div_eq_mul_inv, Real.mul_rpow (sq_nonneg h) (by positivity),
      Real.inv_rpow zero_le_two, neg_div, Real.rpow_neg zero_le_two, inv_inv,
      ← Real.rpow_natCast h 2, ← Real.rpow_mul hh.le]
    have hexp_n : ((2 : ℕ) : ℝ) * -(((n + 1 : ℕ) : ℝ) / 2) = -((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp_n]; ring
  have hnorm_summ : Summable fun j : ℕ =>
      ‖(1 - ((energyWin (h ^ 2 * S.μ j) : ℝ) : ℂ)) * ((Real.exp (-h ^ 2 * S.μ j) : ℝ) : ℂ) *
          inner ℂ (modeVec hS j) (mulOp hΩ ψ hψ.continuous (modeVec hS j)) *
          ∫ t : ℝ, Complex.exp (Complex.I * ((t * (E - h ^ 2 * S.μ j) / h : ℝ) : ℂ)) * χ_med t‖ :=
    (hexp_summ.mul_left _).of_nonneg_of_le (fun _ => norm_nonneg _) hterm_bd
  calc ‖∑' j : ℕ, _‖
      ≤ ∑' j : ℕ, ‖_‖ := norm_tsum_le_tsum_norm hnorm_summ
    _ ≤ ∑' j : ℕ, (M_ψ * ((6 : ℝ) ^ m * (2 * s₀ * C_der)) * h ^ (M + n + 4)) * Real.exp (-h ^ 2 * S.μ j) :=
        hnorm_summ.tsum_le_tsum hterm_bd (hexp_summ.mul_left _)
    _ = (M_ψ * ((6 : ℝ) ^ m * (2 * s₀ * C_der)) * h ^ (M + n + 4)) * ∑' j : ℕ, Real.exp (-h ^ 2 * S.μ j) :=
        tsum_mul_left
    _ ≤ (M_ψ * ((6 : ℝ) ^ m * (2 * s₀ * C_der)) * h ^ (M + n + 4)) *
          ((C_ht * B * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) * h ^ (-((n + 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hexp_sum_le (by positivity)
    _ ≤ C_tot * h ^ M := by
        have hpow : h ^ (M + n + 4) * h ^ (-((n + 1 : ℕ) : ℝ)) ≤ h ^ M := by
          rw [← Real.rpow_natCast h (M + n + 4), ← Real.rpow_add hh, ← Real.rpow_natCast h M]
          exact Real.rpow_le_rpow_of_exponent_ge hh hh1 (by push_cast; linarith)
        have hfac_nn : 0 ≤ M_ψ * (C_ht * B * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) * ((6 : ℝ) ^ m * (2 * s₀ * C_der)) := by
          positivity
        calc (M_ψ * ((6 : ℝ) ^ m * (2 * s₀ * C_der)) * h ^ (M + n + 4)) *
              ((C_ht * B * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) * h ^ (-((n + 1 : ℕ) : ℝ)))
            = (M_ψ * (C_ht * B * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) * ((6 : ℝ) ^ m * (2 * s₀ * C_der))) *
                (h ^ (M + n + 4) * h ^ (-((n + 1 : ℕ) : ℝ))) := by ring
          _ ≤ (M_ψ * (C_ht * B * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) * ((6 : ℝ) ^ m * (2 * s₀ * C_der))) * h ^ M :=
              mul_le_mul_of_nonneg_left hpow hfac_nn
          _ ≤ C_tot * h ^ M := by dsimp only [C_tot]; nlinarith [pow_nonneg hh.le M]

/-! ## Section 2: Centered Narrow Energy Cutoff & 1D Wave-Schrödinger Spectral Conversion -/

/-- Narrow smooth energy cutoff `energyWinBand ∈ C_c^∞((99/100, 101/100))` equal to `1` on `[199/200, 201/200]`. -/
def energyWinBand (r : ℝ) : ℝ :=
  Real.smoothTransition (200 * (r - 99 / 100)) * (1 - Real.smoothTransition (200 * (r - 201 / 200)))

theorem energyWinBand_contDiff : ContDiff ℝ ∞ energyWinBand := by
  unfold energyWinBand
  exact (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))))

theorem energyWinBand_nonneg (r : ℝ) : 0 ≤ energyWinBand r :=
  mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr (Real.smoothTransition.le_one _))

theorem energyWinBand_le_one (r : ℝ) : energyWinBand r ≤ 1 := by
  unfold energyWinBand
  calc _ ≤ 1 * (1 - Real.smoothTransition (200 * (r - 201 / 200))) :=
        mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _)
          (sub_nonneg.mpr (Real.smoothTransition.le_one _))
    _ ≤ 1 := by linarith [Real.smoothTransition.nonneg (200 * (r - 201 / 200))]

theorem energyWinBand_eq_one {r : ℝ} (hr : r ∈ Icc (199 / 200 : ℝ) (201 / 200)) :
    energyWinBand r = 1 := by
  unfold energyWinBand
  rw [Real.smoothTransition.one_of_one_le (by linarith [hr.1]),
    Real.smoothTransition.zero_of_nonpos (by linarith [hr.2])]
  ring

theorem energyWinBand_eq_zero_of_le {r : ℝ} (hr : r ≤ 99 / 100) : energyWinBand r = 0 := by
  unfold energyWinBand
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

theorem energyWinBand_eq_zero_of_ge {r : ℝ} (hr : 101 / 100 ≤ r) : energyWinBand r = 0 := by
  unfold energyWinBand
  rw [Real.smoothTransition.one_of_one_le (x := 200 * (r - 201 / 200)) (by linarith), sub_self, mul_zero]

/-- Centered narrow energy cutoff error: replacing `1` by `energyWinBand (h² μ_j / E)` in the medium-time
spectral sum incurs error `≤ C * h ^ M` uniformly for `E ∈ [1/2, 2]` and `0 < h ≤ 1`! -/
theorem med_time_energy_cutoff_error_band {Ω D : Set (V (n + 1))} {S : Spectrum (n + 1)}
    (hΩ : Domain Ω) (hD : Partition Ω D) (hS : BasisFor Ω D 0 S)
    {ψ : Func (n + 1)} (hψ : ContDiff ℝ ∞ ψ)
    {s₀ ε : ℝ} (hs₀ : 0 < s₀) (hε : 0 < ε) (hε_le : ε ≤ 1 / 4) (M : ℕ) :
    ∃ C > 0, ∀ {h E : ℝ}, 0 < h → h ≤ 1 → E ∈ Icc (1 / 2 : ℝ) 2 →
      let T₁ : ℝ := h ^ (1 - ε)
      let χ_med : ℝ → ℂ := fun t => ((1 - hsCutoff (t / T₁) : ℝ) : ℂ) * dampedWin s₀ h t
      ‖(∑' j : ℕ, (1 - ((energyWinBand (h ^ 2 * S.μ j / E) : ℝ) : ℂ)) *
          ((Real.exp (-h ^ 2 * S.μ j) : ℝ) : ℂ) *
          inner ℂ (modeVec hS j) (mulOp hΩ ψ hψ.continuous (modeVec hS j)) *
          ∫ t : ℝ, Complex.exp (Complex.I * ((t * (E - h ^ 2 * S.μ j) / h : ℝ) : ℂ)) * χ_med t)‖ ≤
        C * h ^ M := by
  let m : ℕ := Nat.ceil (((M + n + 4 : ℕ) : ℝ) / ε) + 1
  have hm_eps : ((M + n + 4 : ℕ) : ℝ) ≤ (m : ℝ) * ε := by
    have h1 : ((M + n + 4 : ℕ) : ℝ) / ε ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by dsimp only [m]; exact_mod_cast Nat.le_succ _)
    exact (div_le_iff₀ hε).mp h1
  obtain ⟨B, hB_pos, hgrowth⟩ := count_growth_partition hΩ hD hS
  obtain ⟨C_ht, hCht_pos, hht⟩ := cHeatOp_isHS_bound (n + 1) hΩ.1
  obtain ⟨M₀, hM₀⟩ := hΩ.2.2.2.1.isCompact_closure.exists_bound_of_continuousOn hψ.continuous.continuousOn
  let M_ψ : ℝ := max M₀ 0
  have hMψ_nn : 0 ≤ M_ψ := le_max_right _ _
  have hhs_bd : ∀ k : ℕ, ∃ C_k > 0, ∀ {T : ℝ}, 0 < T → T ≤ 1 → ∀ t : ℝ,
      ‖iteratedDeriv k (fun r => ((1 - hsCutoff (r / T) : ℝ) : ℂ)) t‖ ≤ C_k * (T⁻¹) ^ k := fun k => by
    have hcd_k : ContDiff ℝ ∞ (iteratedDeriv k hsCutoff) := by
      induction k with
      | zero => simpa [iteratedDeriv_zero] using hsCutoff_contDiff
      | succ r ihr =>
        rw [iteratedDeriv_succ]
        have hd : deriv (iteratedDeriv r hsCutoff) = fun x => fderiv ℝ (iteratedDeriv r hsCutoff) x 1 := funext fun _ => rfl
        rw [hd]; exact (ihr.fderiv_right (by simp)).clm_apply contDiff_const
    obtain ⟨K, hK⟩ := isCompact_Icc (a := (-1 : ℝ)) (b := 1) |>.exists_bound_of_continuousOn hcd_k.continuous.continuousOn
    refine ⟨max K 0 + 2, by positivity, fun {T} hT _hT1 t => ?_⟩
    have hcd_f : ContDiff ℝ ∞ (fun r : ℝ => 1 - hsCutoff (r / T)) :=
      contDiff_const.sub (hsCutoff_contDiff.comp (contDiff_id.div_const T))
    rw [iteratedDeriv_ofReal_at k hcd_f.contDiffAt]
    rw [Complex.norm_real, Real.norm_eq_abs]
    cases k with
    | zero =>
      simp only [iteratedDeriv_zero, pow_zero, mul_one]
      have h1 : |1 - hsCutoff (t / T)| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hsCutoff_nonneg (t / T), hsCutoff_le_one (t / T)]
      linarith [le_max_right K 0]
    | succ r =>
      have hsub : iteratedDeriv (r + 1) (fun x : ℝ => (1 : ℝ) - hsCutoff (x / T)) t =
          iteratedDeriv (r + 1) (fun _ : ℝ => (1 : ℝ)) t -
          iteratedDeriv (r + 1) (fun x : ℝ => hsCutoff (x / T)) t :=
        iteratedDeriv_sub (f := fun _ : ℝ => (1 : ℝ)) (g := fun x : ℝ => hsCutoff (x / T))
          contDiff_const.contDiffAt
          ((hsCutoff_contDiff.comp (contDiff_id.div_const T)).of_le (by simp : ((r + 1 : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).contDiffAt
      have hzero : iteratedDeriv (r + 1) (fun _ : ℝ => (1 : ℝ)) t = 0 := by
        simp [iteratedDeriv_const]
      rw [hsub, hzero, zero_sub, abs_neg,
        iteratedDeriv_comp_div (r + 1) hsCutoff_contDiff hT.ne' t, abs_mul, abs_of_nonneg (by positivity)]
      have hpt : |iteratedDeriv (r + 1) hsCutoff (t / T)| ≤ max K 0 := by
        by_cases hs : t / T ∈ Icc (-1 : ℝ) 1
        · simpa only [Real.norm_eq_abs] using (hK (t / T) hs).trans (le_max_left K 0)
        · have hgt : 1 < |t / T| := by
            rw [mem_Icc, not_and_or, not_le, not_le] at hs
            rcases hs with h1 | h2
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
          have hev : hsCutoff =ᶠ[𝓝 (t / T)] fun _ => 0 :=
            Filter.Eventually.mono ((isOpen_lt continuous_const continuous_abs).mem_nhds hgt)
              fun x hx => hsCutoff_eq_zero_of_abs_ge hx.le
          have hstep : ∀ l, iteratedDeriv l hsCutoff =ᶠ[𝓝 (t / T)] fun _ => 0 := fun l => by
            induction l with
            | zero => simpa [iteratedDeriv_zero] using hev
            | succ q ihq =>
              filter_upwards [ihq.eventuallyEq_nhds] with x hx
              rw [iteratedDeriv_succ, hx.deriv_eq, deriv_const]
          rw [(hstep (r + 1)).eq_of_nhds, abs_zero]; exact le_max_right _ _
      have h1 := mul_le_mul_of_nonneg_left hpt (by positivity : 0 ≤ (T⁻¹) ^ (r + 1))
      nlinarith [pow_nonneg (inv_nonneg.mpr hT.le) (r + 1), le_max_right K 0]
  choose C_hs hChs_pos hChs using fun k : Fin (m + 1) => hhs_bd k.1
  choose C_dw hCdw_pos hCdw using fun k : Fin (m + 1) => exists_dampedWin_deriv_bound hs₀ k.1
  let M_hs : ℝ := ∑ k : Fin (m + 1), C_hs k + 1
  let M_dw : ℝ := ∑ k : Fin (m + 1), C_dw k + 1
  let C_der : ℝ := (2 : ℝ) ^ m * M_hs * M_dw
  have hMhs_pos : 0 < M_hs := by
    dsimp only [M_hs]; linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => (hChs_pos k).le]
  have hMdw_pos : 0 < M_dw := by
    dsimp only [M_dw]; linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => (hCdw_pos k).le]
  have hCder_pos : 0 < C_der := by dsimp only [C_der]; positivity
  let C_tot : ℝ := M_ψ * (C_ht * B * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) * ((400 : ℝ) ^ m * (2 * s₀ * C_der)) + 1
  refine ⟨C_tot, by dsimp only [C_tot]; positivity, fun {h E} hh hh1 hE => ?_⟩
  intro T₁ χ_med
  have hE_pos : 0 < E := by linarith [hE.1]
  have hT₁_pos : 0 < T₁ := Real.rpow_pos_of_pos hh (1 - ε)
  have hT₁_le1 : T₁ ≤ 1 := Real.rpow_le_one hh.le hh1 (by linarith)
  have hT₁_inv_ge1 : 1 ≤ T₁⁻¹ := (one_le_inv₀ hT₁_pos).mpr hT₁_le1
  have hdw_cd : ContDiff ℝ ∞ (dampedWin s₀ h) := by
    have hf_cd : ContDiff ℝ ∞ (fun r => kHat (r / s₀)) := kHat_contDiff.comp (contDiff_id.div_const s₀)
    have hd1 : ContDiff ℝ ∞ (deriv fun r => kHat (r / s₀)) := by
      have heq : deriv (fun r => kHat (r / s₀)) = fun x => fderiv ℝ (fun r => kHat (r / s₀)) x 1 := funext fun _ => rfl
      rw [heq]; exact (hf_cd.fderiv_right (by simp)).clm_apply contDiff_const
    have hd2 : ContDiff ℝ ∞ (iteratedDeriv 2 fun r => kHat (r / s₀)) := by
      have heq : iteratedDeriv 2 (fun r => kHat (r / s₀)) = fun x => fderiv ℝ (deriv fun r => kHat (r / s₀)) x 1 := by
        ext x; rw [iteratedDeriv_succ, iteratedDeriv_one]; rfl
      rw [heq]; exact (hd1.fderiv_right (by simp)).clm_apply contDiff_const
    unfold dampedWin
    exact ((Complex.ofRealCLM.contDiff.comp hf_cd).sub
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hd1))).sub
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hd2))
  have hχ_cd : ContDiff ℝ ∞ χ_med :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (hsCutoff_contDiff.comp (contDiff_id.div_const T₁)))).mul hdw_cd
  have hχ_zero : ∀ t, s₀ ≤ |t| → χ_med t = 0 := fun t ht => by
    dsimp only [χ_med]; rw [dampedWin_eq_zero_of_abs_ge hs₀ h ht, mul_zero]
  have hχ_cs : HasCompactSupport χ_med :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -s₀) (b := s₀)) fun t ht => by
      by_contra hnot
      have hge : s₀ ≤ |t| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hnot
        rcases hnot with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      exact ht (hχ_zero t hge)
  have hder_int : (∫ t : ℝ, ‖iteratedDeriv m χ_med t‖) ≤ (2 * s₀ * C_der) * (T₁⁻¹) ^ m := by
    have hpt : ∀ t : ℝ, ‖iteratedDeriv m χ_med t‖ ≤
        (Icc (-s₀) s₀).indicator (fun _ => C_der * (T₁⁻¹) ^ m) t := fun t => by
      by_cases ht : t ∈ Icc (-s₀) s₀
      · rw [indicator_of_mem ht]
        have hleib : iteratedDeriv m χ_med t =
            ∑ k ∈ Finset.range (m + 1), (m.choose k : ℂ) *
              iteratedDeriv k (fun r : ℝ => ((1 - hsCutoff (r / T₁) : ℝ) : ℂ)) t *
              iteratedDeriv (m - k) (dampedWin s₀ h) t :=
          iteratedDeriv_mul (f := fun r : ℝ => ((1 - hsCutoff (r / T₁) : ℝ) : ℂ))
            (g := dampedWin s₀ h)
            ((Complex.ofRealCLM.contDiff.comp
              (contDiff_const (c := (1 : ℝ)).sub (hsCutoff_contDiff.comp (contDiff_id.div_const T₁)))).of_le
              (by simp : (m : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).contDiffAt
            (hdw_cd.of_le (by simp : (m : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).contDiffAt
        rw [hleib]
        refine (norm_sum_le _ _).trans ?_
        calc (∑ k ∈ Finset.range (m + 1), ‖(m.choose k : ℂ) *
              iteratedDeriv k (fun r => ((1 - hsCutoff (r / T₁) : ℝ) : ℂ)) t *
              iteratedDeriv (m - k) (dampedWin s₀ h) t‖)
            ≤ ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (M_hs * (T₁⁻¹) ^ m) * M_dw := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hk_lt : k < m + 1 := Finset.mem_range.mp hk
              have hmk_lt : m - k < m + 1 := by omega
              rw [norm_mul, norm_mul, Complex.norm_natCast]
              have h1 : ‖iteratedDeriv k (fun r => ((1 - hsCutoff (r / T₁) : ℝ) : ℂ)) t‖ ≤ M_hs * (T₁⁻¹) ^ m := by
                have hck := hChs ⟨k, hk_lt⟩ hT₁_pos hT₁_le1 t
                have hMle : C_hs ⟨k, hk_lt⟩ ≤ M_hs := by
                  have hle := Finset.single_le_sum (f := fun l : Fin (m + 1) => C_hs l)
                    (fun l _ => (hChs_pos l).le) (Finset.mem_univ ⟨k, hk_lt⟩)
                  dsimp only [M_hs]; linarith
                exact hck.trans (mul_le_mul hMle (pow_le_pow_right₀ hT₁_inv_ge1 (Nat.lt_succ_iff.mp hk_lt))
                  (by positivity) (by dsimp only [M_hs]; positivity))
              have h2 : ‖iteratedDeriv (m - k) (dampedWin s₀ h) t‖ ≤ M_dw := by
                have hcdw := hCdw ⟨m - k, hmk_lt⟩ hh hh1 t
                have hMle : C_dw ⟨m - k, hmk_lt⟩ ≤ M_dw := by
                  have hle := Finset.single_le_sum (f := fun l : Fin (m + 1) => C_dw l)
                    (fun l _ => (hCdw_pos l).le) (Finset.mem_univ ⟨m - k, hmk_lt⟩)
                  dsimp only [M_dw]; linarith
                exact hcdw.trans hMle
              exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2
                (norm_nonneg _) (by dsimp only [M_hs]; positivity)
          _ = C_der * (T₁⁻¹) ^ m := by
              rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose,
                Nat.cast_pow, Nat.cast_ofNat]
              dsimp only [C_der]; ring
      · rw [indicator_of_notMem ht]
        have hgt : s₀ < |t| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at ht
          rcases ht with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        have hev : χ_med =ᶠ[𝓝 t] fun _ => 0 :=
          Filter.Eventually.mono ((isOpen_lt continuous_const continuous_abs).mem_nhds hgt) fun r hr => hχ_zero r hr.le
        have hstep : ∀ k, iteratedDeriv k χ_med =ᶠ[𝓝 t] fun _ => 0 := fun k => by
          induction k with
          | zero => simpa [iteratedDeriv_zero] using hev
          | succ r ihr =>
            filter_upwards [ihr.eventuallyEq_nhds] with x hx
            rw [iteratedDeriv_succ, hx.deriv_eq, deriv_const]
        rw [(hstep m).eq_of_nhds, norm_zero]
    have hcd_m : ContDiff ℝ ∞ (iteratedDeriv m χ_med) := by
      clear hpt
      induction m with
      | zero => simpa [iteratedDeriv_zero] using hχ_cd
      | succ k ihk =>
        rw [iteratedDeriv_succ]
        have hd : deriv (iteratedDeriv k χ_med) = fun x => fderiv ℝ (iteratedDeriv k χ_med) x 1 := funext fun _ => rfl
        rw [hd]; exact (ihk.fderiv_right (by simp)).clm_apply contDiff_const
    have hdom : Integrable ((Icc (-s₀) s₀).indicator fun _ => C_der * (T₁⁻¹) ^ m) volume :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    have hi_m : Integrable (fun t => ‖iteratedDeriv m χ_med t‖) volume :=
      hdom.mono' hcd_m.continuous.norm.aestronglyMeasurable
        (Eventually.of_forall fun t => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt t)
    calc (∫ t : ℝ, ‖iteratedDeriv m χ_med t‖)
        ≤ ∫ t : ℝ, (Icc (-s₀) s₀).indicator (fun _ => C_der * (T₁⁻¹) ^ m) t := integral_mono hi_m hdom hpt
      _ = (2 * s₀ * C_der) * (T₁⁻¹) ^ m := by
          rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]; ring
  have hmode_bd : ∀ j : ℕ, ‖inner ℂ (modeVec hS j) (mulOp hΩ ψ hψ.continuous (modeVec hS j))‖ ≤ M_ψ := by
    intro j
    have h2 : ‖modeVec hS j‖ = 1 := (modeVec_orthonormal hS).1 j
    have h3 : ‖mulOp hΩ ψ hψ.continuous‖ ≤ M_ψ :=
      opNorm_mulOp_le hΩ hψ.continuous hMψ_nn fun x hx => (hM₀ x (subset_closure hx)).trans (le_max_left M₀ 0)
    have h1 : ‖inner ℂ (modeVec hS j) (mulOp hΩ ψ hψ.continuous (modeVec hS j))‖ ≤
        ‖modeVec hS j‖ * ‖mulOp hΩ ψ hψ.continuous (modeVec hS j)‖ := norm_inner_le_norm _ _
    have h4 : ‖mulOp hΩ ψ hψ.continuous (modeVec hS j)‖ ≤ M_ψ := by
      have hle := ContinuousLinearMap.le_opNorm (mulOp hΩ ψ hψ.continuous) (modeVec hS j)
      rw [h2, mul_one] at hle
      exact hle.trans h3
    rw [h2, one_mul] at h1
    exact h1.trans h4
  have hterm_bd : ∀ j : ℕ,
      ‖(1 - ((energyWinBand (h ^ 2 * S.μ j / E) : ℝ) : ℂ)) * ((Real.exp (-h ^ 2 * S.μ j) : ℝ) : ℂ) *
          inner ℂ (modeVec hS j) (mulOp hΩ ψ hψ.continuous (modeVec hS j)) *
          ∫ t : ℝ, Complex.exp (Complex.I * ((t * (E - h ^ 2 * S.μ j) / h : ℝ) : ℂ)) * χ_med t‖ ≤
        (M_ψ * ((400 : ℝ) ^ m * (2 * s₀ * C_der)) * h ^ (M + n + 4)) *
          Real.exp (-h ^ 2 * S.μ j) := fun j => by
    by_cases hwin : h ^ 2 * S.μ j / E ∈ Icc (199 / 200 : ℝ) (201 / 200)
    · rw [energyWinBand_eq_one hwin, Complex.ofReal_one, sub_self, zero_mul, zero_mul, zero_mul, norm_zero]
      positivity
    · have hgap : (1 / 400 : ℝ) ≤ |E - h ^ 2 * S.μ j| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hwin
        rcases hwin with h1 | h2
        · have h1' : h ^ 2 * S.μ j < (199 / 200) * E := (div_lt_iff₀ hE_pos).mp h1
          rw [abs_of_pos (by linarith)]; linarith [hE.1]
        · have h2' : (201 / 200) * E < h ^ 2 * S.μ j := (lt_div_iff₀ hE_pos).mp h2
          rw [abs_of_neg (by linarith)]; linarith [hE.1]
      let freq : ℝ := (E - h ^ 2 * S.μ j) / h
      have hω_abs : (400 * h)⁻¹ ≤ |freq| := by
        dsimp only [freq]; rw [abs_div, abs_of_pos hh, le_div_iff₀ hh]
        exact (inv_mul_le_iff₀ (by positivity)).mpr (by nlinarith)
      have hω0 : freq ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hω_abs)
      have hibp := norm_ibp_1d_exp_le m hχ_cd hχ_cs hω0
      have hrew : (fun t : ℝ => Complex.exp (Complex.I * ((t * (E - h ^ 2 * S.μ j) / h : ℝ) : ℂ)) * χ_med t) =
          fun t => Complex.exp (Complex.I * ((t * freq : ℝ) : ℂ)) * χ_med t := by
        ext t; dsimp only [freq]; rw [mul_div_assoc]
      rw [hrew]
      have hω_inv : |freq|⁻¹ ^ m * (T₁⁻¹) ^ m ≤ (400 : ℝ) ^ m * h ^ (M + n + 4) := by
        have h1 : |freq|⁻¹ * T₁⁻¹ ≤ 400 * h ^ ε := by
          have ha : |freq|⁻¹ ≤ 400 * h := (inv_le_comm₀ (abs_pos.mpr hω0) (by positivity)).mpr hω_abs
          have hmul := mul_le_mul_of_nonneg_right ha (inv_nonneg.mpr hT₁_pos.le)
          refine hmul.trans_eq ?_
          dsimp only [T₁]
          rw [← Real.rpow_neg hh.le, show 400 * h * h ^ (-(1 - ε)) = 400 * (h ^ (1 : ℝ) * h ^ (-(1 - ε))) by
            rw [Real.rpow_one]; ring, ← Real.rpow_add hh]
          congr 2; ring
        have h2 : (|freq|⁻¹ * T₁⁻¹) ^ m ≤ (400 * h ^ ε) ^ m := pow_le_pow_left₀ (by positivity) h1 m
        rw [mul_pow, mul_pow, ← Real.rpow_natCast (h ^ ε) m, ← Real.rpow_mul hh.le] at h2
        have h3 : h ^ (ε * (m : ℝ)) ≤ h ^ (M + n + 4) := by
          rw [← Real.rpow_natCast h (M + n + 4)]
          exact Real.rpow_le_rpow_of_exponent_ge hh hh1 (by linarith)
        exact h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
      have hint_le : ‖∫ t : ℝ, Complex.exp (Complex.I * ((t * freq : ℝ) : ℂ)) * χ_med t‖ ≤
          ((400 : ℝ) ^ m * (2 * s₀ * C_der)) * h ^ (M + n + 4) := by
        calc _ ≤ |freq|⁻¹ ^ m * ((2 * s₀ * C_der) * (T₁⁻¹) ^ m) :=
              hibp.trans (mul_le_mul_of_nonneg_left hder_int (by positivity))
          _ = (2 * s₀ * C_der) * (|freq|⁻¹ ^ m * (T₁⁻¹) ^ m) := by ring
          _ ≤ (2 * s₀ * C_der) * ((400 : ℝ) ^ m * h ^ (M + n + 4)) :=
              mul_le_mul_of_nonneg_left hω_inv (by positivity)
          _ = _ := by ring
      have hwin_le : ‖1 - ((energyWinBand (h ^ 2 * S.μ j / E) : ℝ) : ℂ)‖ ≤ 1 := by
        rw [show (1 : ℂ) - ((energyWinBand (h ^ 2 * S.μ j / E) : ℝ) : ℂ) =
            ((1 - energyWinBand (h ^ 2 * S.μ j / E) : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (energyWinBand_le_one _))]
        linarith [energyWinBand_nonneg (h ^ 2 * S.μ j / E)]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc ‖1 - ((energyWinBand (h ^ 2 * S.μ j / E) : ℝ) : ℂ)‖ * Real.exp (-h ^ 2 * S.μ j) *
            ‖inner ℂ (modeVec hS j) (mulOp hΩ ψ hψ.continuous (modeVec hS j))‖ *
            ‖∫ t : ℝ, Complex.exp (Complex.I * ((t * freq : ℝ) : ℂ)) * χ_med t‖
          ≤ 1 * Real.exp (-h ^ 2 * S.μ j) * M_ψ * (((400 : ℝ) ^ m * (2 * s₀ * C_der)) * h ^ (M + n + 4)) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hwin_le (Real.exp_pos _).le) (hmode_bd j)
              (norm_nonneg _) (by positivity)) hint_le (norm_nonneg _) (by positivity)
        _ = _ := by ring
  have hα_pos : (0 : ℝ) < ((h ^ 2 / 2 : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; positivity
  have hα_le1 : ((h ^ 2 / 2 : ℝ) : ℂ).re ≤ 1 := by rw [Complex.ofReal_re]; nlinarith
  obtain ⟨hhs_heat, hhs_bd⟩ := hht hΩ hD hS hB_pos hgrowth hα_pos hα_le1
  have hexp_eq : ∀ j : ℕ, Real.exp (-h ^ 2 * S.μ j) =
      ‖cHeatOp hS ((h ^ 2 / 2 : ℝ) : ℂ) hα_pos.le (modeVec hS j)‖ ^ 2 := fun j => by
    rw [← tsum_coeff_sq hS]
    have hcoeff : ∀ i, ‖coeff hS (cHeatOp hS ((h ^ 2 / 2 : ℝ) : ℂ) hα_pos.le (modeVec hS j)) i‖ ^ 2 =
        if i = j then (Real.exp (-(h ^ 2 / 2) * S.μ j)) ^ 2 else 0 := fun i => by
      rw [coeff_cHeatOp, coeff_eq_inner, (orthonormal_iff_ite.mp (modeVec_orthonormal hS)) i j]
      split_ifs with hij
      · subst hij; rw [mul_one, norm_cHeatMul, Complex.ofReal_re]
      · simp
    simp_rw [hcoeff, tsum_ite_eq, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hexp_summ : Summable fun j : ℕ => Real.exp (-h ^ 2 * S.μ j) := by
    simp_rw [hexp_eq]; exact hhs_heat
  have hexp_sum_le : (∑' j : ℕ, Real.exp (-h ^ 2 * S.μ j)) ≤
      (C_ht * B * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) * h ^ (-((n + 1 : ℕ) : ℝ)) := by
    simp_rw [hexp_eq]
    refine hhs_bd.trans_eq ?_
    simp only [Complex.ofReal_re]
    rw [div_eq_mul_inv, Real.mul_rpow (sq_nonneg h) (by positivity),
      Real.inv_rpow zero_le_two, neg_div, Real.rpow_neg zero_le_two, inv_inv,
      ← Real.rpow_natCast h 2, ← Real.rpow_mul hh.le]
    have hexp_n : ((2 : ℕ) : ℝ) * -(((n + 1 : ℕ) : ℝ) / 2) = -((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp_n]; ring
  have hnorm_summ : Summable fun j : ℕ =>
      ‖(1 - ((energyWinBand (h ^ 2 * S.μ j / E) : ℝ) : ℂ)) * ((Real.exp (-h ^ 2 * S.μ j) : ℝ) : ℂ) *
          inner ℂ (modeVec hS j) (mulOp hΩ ψ hψ.continuous (modeVec hS j)) *
          ∫ t : ℝ, Complex.exp (Complex.I * ((t * (E - h ^ 2 * S.μ j) / h : ℝ) : ℂ)) * χ_med t‖ :=
    (hexp_summ.mul_left _).of_nonneg_of_le (fun _ => norm_nonneg _) hterm_bd
  calc ‖∑' j : ℕ, _‖
      ≤ ∑' j : ℕ, ‖_‖ := norm_tsum_le_tsum_norm hnorm_summ
    _ ≤ ∑' j : ℕ, (M_ψ * ((400 : ℝ) ^ m * (2 * s₀ * C_der)) * h ^ (M + n + 4)) * Real.exp (-h ^ 2 * S.μ j) :=
        hnorm_summ.tsum_le_tsum hterm_bd (hexp_summ.mul_left _)
    _ = (M_ψ * ((400 : ℝ) ^ m * (2 * s₀ * C_der)) * h ^ (M + n + 4)) * ∑' j : ℕ, Real.exp (-h ^ 2 * S.μ j) :=
        tsum_mul_left
    _ ≤ (M_ψ * ((400 : ℝ) ^ m * (2 * s₀ * C_der)) * h ^ (M + n + 4)) *
          ((C_ht * B * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) * h ^ (-((n + 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hexp_sum_le (by positivity)
    _ ≤ C_tot * h ^ M := by
        have hpow : h ^ (M + n + 4) * h ^ (-((n + 1 : ℕ) : ℝ)) ≤ h ^ M := by
          rw [← Real.rpow_natCast h (M + n + 4), ← Real.rpow_add hh, ← Real.rpow_natCast h M]
          exact Real.rpow_le_rpow_of_exponent_ge hh hh1 (by push_cast; linarith)
        have hfac_nn : 0 ≤ M_ψ * (C_ht * B * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) * ((400 : ℝ) ^ m * (2 * s₀ * C_der)) := by
          positivity
        calc (M_ψ * ((400 : ℝ) ^ m * (2 * s₀ * C_der)) * h ^ (M + n + 4)) *
              ((C_ht * B * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) * h ^ (-((n + 1 : ℕ) : ℝ)))
            = (M_ψ * (C_ht * B * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) * ((400 : ℝ) ^ m * (2 * s₀ * C_der))) *
                (h ^ (M + n + 4) * h ^ (-((n + 1 : ℕ) : ℝ))) := by ring
          _ ≤ (M_ψ * (C_ht * B * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) * ((400 : ℝ) ^ m * (2 * s₀ * C_der))) * h ^ M :=
              mul_le_mul_of_nonneg_left hpow hfac_nn
          _ ≤ C_tot * h ^ M := by dsimp only [C_tot]; nlinarith [pow_nonneg hh.le M]

/-- Semiclassical 1D wave transform kernel `(2π h)⁻¹ ∫ exp(-i τ k / h) g(k) dk`. -/
def waveKernel (h : ℝ) (g : ℝ → ℂ) (τ : ℝ) : ℂ :=
  ((2 * Real.pi * h : ℝ) : ℂ)⁻¹ * ∫ k : ℝ, Complex.exp (-Complex.I * ((τ * k / h : ℝ) : ℂ)) * g k

/-- Package any smooth compactly supported `g : ℝ → ℂ` as a 1D Schwartz function. -/
def ccToSchwartz1D {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hcs : HasCompactSupport g) : 𝓢(ℝ, ℂ) where
  toFun := g
  smooth' := hg
  decay' k m := by
    obtain ⟨R, hR⟩ := hcs.isBounded.subset_closedBall (0 : ℝ)
    let M : ℝ := max R 1
    have hcd_m : ContDiff ℝ ∞ (iteratedFDeriv ℝ m g) := hg.iteratedFDeriv_right (by simp)
    obtain ⟨C, hC⟩ := isCompact_Icc (a := -M) (b := M) |>.exists_bound_of_continuousOn
      ((continuous_norm.pow k).mul hcd_m.continuous.norm).continuousOn
    refine ⟨max C 0, fun x => ?_⟩
    by_cases hx : x ∈ Icc (-M) M
    · have h1 := hC x hx
      dsimp only [Pi.mul_apply, Pi.pow_apply] at h1
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))] at h1
      exact h1.trans (le_max_left C 0)
    · have hgt : M < |x| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hx
        rcases hx with h1 | h2
        · rw [abs_of_neg (by linarith [le_max_right R 1])]; linarith
        · rw [abs_of_pos (by linarith [le_max_right R 1])]; linarith
      have hev : g =ᶠ[𝓝 x] fun _ => 0 :=
        Filter.Eventually.mono ((isOpen_lt continuous_const continuous_abs).mem_nhds hgt) fun y hy => by
          apply image_eq_zero_of_notMem_tsupport
          intro hm
          have hb := hR hm
          rw [mem_closedBall, Real.dist_eq, sub_zero] at hb
          linarith [le_max_left R 1]
      have hz : iteratedFDeriv ℝ m g x = 0 := by
        rw [eventuallyEq_iteratedFDeriv_eq hev m]; simp
      rw [hz, norm_zero, mul_zero]; exact le_max_right C 0

theorem waveKernel_even {h : ℝ} {g : ℝ → ℂ} (heven : ∀ k, g (-k) = g k) (τ : ℝ) :
    waveKernel h g (-τ) = waveKernel h g τ := by
  unfold waveKernel; congr 1
  have h1 := MeasureTheory.integral_neg_eq_self
    (fun k : ℝ => Complex.exp (-Complex.I * (((-τ) * k / h : ℝ) : ℂ)) * g k) volume
  rw [← h1]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  dsimp only
  rw [heven k]; congr 3; push_cast; ring

/-- Exact 1D Fourier-cosine inversion for any even smooth compactly supported `g : ℝ → ℂ`! -/
theorem even_cos_fourier_inversion {h : ℝ} (hh : 0 < h) {g : ℝ → ℂ}
    (hg : ContDiff ℝ ∞ g) (hcs : HasCompactSupport g) (heven : ∀ k, g (-k) = g k) (k : ℝ) :
    Integrable (waveKernel h g) volume ∧
      g k = ∫ τ : ℝ, waveKernel h g τ * ((Real.cos (τ * k / h) : ℝ) : ℂ) := by
  let G : 𝓢(ℝ, ℂ) := ccToSchwartz1D hg hcs
  let Fhat : 𝓢(ℝ, ℂ) := 𝓕 G
  have hwk_eq : ∀ τ : ℝ, waveKernel h g τ = ((2 * Real.pi * h : ℝ) : ℂ)⁻¹ * Fhat (τ / (2 * Real.pi * h)) := fun τ => by
    unfold waveKernel; congr 1
    dsimp only [Fhat]
    rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    dsimp only
    rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
    congr 2
    have hpiC : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast; field_simp [hpiC, hhC]
  have hpi_pos : 0 < 2 * Real.pi * h := by positivity
  have hwk_int : Integrable (waveKernel h g) volume := by
    have h1 : Integrable (fun τ : ℝ => Fhat (τ / (2 * Real.pi * h))) volume := by
      have := (Fhat.integrable).comp_mul_left' (inv_ne_zero hpi_pos.ne')
      exact this.congr (Eventually.of_forall fun τ => by simp [div_eq_inv_mul])
    exact (h1.const_mul _).congr (Eventually.of_forall fun τ => (hwk_eq τ).symm)
  refine ⟨hwk_int, ?_⟩
  have hinv : g k = (𝓕⁻ Fhat) k := by
    change G k = (𝓕⁻ (𝓕 G)) k
    rw [FourierTransform.fourierInv_fourier_eq]
  have hexp_form : g k = ∫ τ : ℝ, waveKernel h g τ * Complex.exp (Complex.I * ((τ * k / h : ℝ) : ℂ)) := by
    rw [hinv, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
    have hch := Measure.integral_comp_mul_left
      (fun ξ : ℝ => Real.fourierChar (inner ℝ ξ k) • Fhat ξ) (2 * Real.pi * h)⁻¹
    rw [inv_inv, abs_of_pos hpi_pos] at hch
    have h1 : (∫ ξ : ℝ, Real.fourierChar (inner ℝ ξ k) • Fhat ξ) =
        ((2 * Real.pi * h : ℝ) : ℂ)⁻¹ * ∫ τ : ℝ, Real.fourierChar (inner ℝ (τ / (2 * Real.pi * h)) k) • Fhat (τ / (2 * Real.pi * h)) := by
      have hch' : (∫ τ : ℝ, Real.fourierChar (inner ℝ (τ / (2 * Real.pi * h)) k) • Fhat (τ / (2 * Real.pi * h))) =
          (2 * Real.pi * h) • ∫ ξ : ℝ, Real.fourierChar (inner ℝ ξ k) • Fhat ξ := by
        simpa [div_eq_inv_mul] using hch
      rw [hch', Complex.real_smul, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hpi_pos.ne', Complex.ofReal_one, one_mul]
    rw [h1, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    dsimp only
    rw [hwk_eq τ, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
    have hpiC : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
    have hexp : Complex.exp (((2 * Real.pi * inner ℝ (τ / (2 * Real.pi * h)) k : ℝ) : ℂ) * Complex.I) =
        Complex.exp (Complex.I * ((τ * k / h : ℝ) : ℂ)) := by
      congr 1; simp only [RCLike.inner_apply, conj_trivial]; push_cast; field_simp [hpiC, hhC]
    rw [hexp]; ring
  have hexp_neg : g k = ∫ τ : ℝ, waveKernel h g τ * Complex.exp (-Complex.I * ((τ * k / h : ℝ) : ℂ)) := by
    rw [hexp_form]
    have h1 := MeasureTheory.integral_neg_eq_self
      (fun τ : ℝ => waveKernel h g τ * Complex.exp (Complex.I * ((τ * k / h : ℝ) : ℂ))) volume
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    dsimp only
    rw [waveKernel_even heven τ]; congr 2; push_cast; ring
  have hi_pos : Integrable (fun τ => waveKernel h g τ * Complex.exp (Complex.I * ((τ * k / h : ℝ) : ℂ))) volume := by
    refine hwk_int.norm.mono' (hwk_int.aestronglyMeasurable.mul (by fun_prop)) (Eventually.of_forall fun τ => ?_)
    rw [norm_mul, show Complex.I * ((τ * k / h : ℝ) : ℂ) = ((τ * k / h : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hi_neg : Integrable (fun τ => waveKernel h g τ * Complex.exp (-Complex.I * ((τ * k / h : ℝ) : ℂ))) volume := by
    refine hwk_int.norm.mono' (hwk_int.aestronglyMeasurable.mul (by fun_prop)) (Eventually.of_forall fun τ => ?_)
    rw [norm_mul, show -Complex.I * ((τ * k / h : ℝ) : ℂ) = ((-(τ * k / h) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have havg : g k = ((2 : ℂ)⁻¹) *
      ((∫ τ : ℝ, waveKernel h g τ * Complex.exp (Complex.I * ((τ * k / h : ℝ) : ℂ))) +
       (∫ τ : ℝ, waveKernel h g τ * Complex.exp (-Complex.I * ((τ * k / h : ℝ) : ℂ)))) := by
    rw [← hexp_form, ← hexp_neg]; ring
  rw [havg, ← integral_add hi_pos hi_neg, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
  dsimp only
  rw [Complex.ofReal_cos, Complex.cos]
  have h1 : Complex.I * ((τ * k / h : ℝ) : ℂ) = ((τ * k / h : ℝ) : ℂ) * Complex.I := by ring
  have h2 : -Complex.I * ((τ * k / h : ℝ) : ℂ) = -((τ * k / h : ℝ) : ℂ) * Complex.I := by ring
  rw [h1, h2]; ring

/-- Closed-form `j`-th derivative of `k ↦ (τ + 2 t k)⁻¹` on any nonvanishing point! -/
theorem iteratedDeriv_inv_affine (j : ℕ) {τ t k : ℝ} (h0 : τ + 2 * t * k ≠ 0) :
    iteratedDeriv j (fun r : ℝ => (τ + 2 * t * r)⁻¹) k =
      (-1 : ℝ) ^ j * (Nat.factorial j : ℝ) * (2 * t) ^ j / (τ + 2 * t * k) ^ (j + 1) := by
  induction j generalizing k with
  | zero => simp [iteratedDeriv_zero]
  | succ j ih =>
    have hopen : IsOpen {r : ℝ | τ + 2 * t * r ≠ 0} :=
      isOpen_ne.preimage (continuous_const.add (continuous_const.mul continuous_id))
    have hev : iteratedDeriv j (fun r : ℝ => (τ + 2 * t * r)⁻¹) =ᶠ[𝓝 k]
        fun r : ℝ => (-1 : ℝ) ^ j * (Nat.factorial j : ℝ) * (2 * t) ^ j / (τ + 2 * t * r) ^ (j + 1) :=
      Filter.Eventually.mono (hopen.mem_nhds h0) fun r hr => ih hr
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hd_aff : HasDerivAt (fun r : ℝ => τ + 2 * t * r) (2 * t) k := by
      simpa using ((hasDerivAt_id k).const_mul (2 * t)).const_add τ
    have hd_pow : HasDerivAt (fun r : ℝ => (τ + 2 * t * r) ^ (j + 1))
        (((j + 1 : ℕ) : ℝ) * (τ + 2 * t * k) ^ j * (2 * t)) k :=
      hd_aff.pow (j + 1)
    have hd_inv : HasDerivAt (fun r : ℝ => ((τ + 2 * t * r) ^ (j + 1))⁻¹)
        (-(((j + 1 : ℕ) : ℝ) * (τ + 2 * t * k) ^ j * (2 * t)) / ((τ + 2 * t * k) ^ (j + 1)) ^ 2) k :=
      hd_pow.inv (pow_ne_zero _ h0)
    have hd_tot := hd_inv.const_mul ((-1 : ℝ) ^ j * (Nat.factorial j : ℝ) * (2 * t) ^ j)
    have hrew : (fun r : ℝ => (-1 : ℝ) ^ j * (Nat.factorial j : ℝ) * (2 * t) ^ j / (τ + 2 * t * r) ^ (j + 1)) =
        fun r => ((-1 : ℝ) ^ j * (Nat.factorial j : ℝ) * (2 * t) ^ j) * ((τ + 2 * t * r) ^ (j + 1))⁻¹ := by
      ext r; rw [div_eq_mul_inv]
    rw [hrew, hd_tot.deriv, Nat.factorial_succ, Nat.cast_mul, pow_succ, pow_succ]
    field_simp [h0]
    ring

/-- Quadratic-phase 1D IBP operator `L(ψ)(k) = d/dk (ψ(k) / (τ + 2 t k))` (with zero convention at `τ + 2 t k = 0`). -/
def quadIBPOp (τ t : ℝ) (ψ : ℝ → ℂ) (k : ℝ) : ℂ :=
  deriv (fun r : ℝ => ψ r * (((τ + 2 * t * r)⁻¹ : ℝ) : ℂ)) k

/-- Single 1D quadratic-phase integration by parts step for `∫ exp(-i (τ k + t k²) / h) ψ(k) dk`. -/
theorem quad_phase_ibp_one {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hcs : HasCompactSupport ψ)
    {h τ t : ℝ} (hh : 0 < h) (hlow : ∀ k ∈ tsupport ψ, τ + 2 * t * k ≠ 0) :
    (∫ k : ℝ, Complex.exp (-Complex.I * (((τ * k + t * k ^ 2) / h : ℝ) : ℂ)) * ψ k) =
      (-Complex.I * (h : ℂ)) *
        ∫ k : ℝ, Complex.exp (-Complex.I * (((τ * k + t * k ^ 2) / h : ℝ) : ℂ)) * quadIBPOp τ t ψ k := by
  let g : ℝ → ℂ := fun r => ψ r * (((τ + 2 * t * r)⁻¹ : ℝ) : ℂ)
  have hg_cs : HasCompactSupport g := hcs.mul_right
  have hg_cd : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro k
    by_cases hk : k ∈ tsupport ψ
    · have h0 := hlow k hk
      have haff : ContDiffAt ℝ ∞ (fun r : ℝ => τ + 2 * t * r) k :=
        (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffAt
      exact hψ.contDiffAt.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp k (haff.inv h0))
    · have hev : g =ᶠ[𝓝 k] fun _ => 0 :=
        Filter.Eventually.mono (isClosed_closure.isOpen_compl.mem_nhds hk) fun r hr => by
          dsimp only [g]; rw [image_eq_zero_of_notMem_tsupport hr, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  obtain ⟨R, hR⟩ := hcs.isBounded.subset_closedBall (0 : ℝ)
  let M : ℝ := max R 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hψ0 : ∀ k : ℝ, M < |k| → ψ k = 0 := fun k hk => by
    apply image_eq_zero_of_notMem_tsupport
    intro hm; have hb := hR hm; rw [mem_closedBall, Real.dist_eq, sub_zero] at hb
    linarith [le_max_left R 1]
  have hg0 : ∀ k : ℝ, M < |k| → g k = 0 := fun k hk => by dsimp only [g]; rw [hψ0 k hk, zero_mul]
  have hdg0 : ∀ k : ℝ, M < |k| → deriv g k = 0 := fun k hk => by
    have hev : g =ᶠ[𝓝 k] fun _ => 0 :=
      Filter.Eventually.mono ((isOpen_lt continuous_const continuous_abs).mem_nhds hk) hg0
    rw [hev.deriv_eq, deriv_const]
  have hred : ∀ (φ : ℝ → ℂ), (∀ k : ℝ, M < |k| → φ k = 0) →
      (∫ k : ℝ, Complex.exp (-Complex.I * (((τ * k + t * k ^ 2) / h : ℝ) : ℂ)) * φ k) =
        ∫ k in (-(M + 1))..(M + 1), Complex.exp (-Complex.I * (((τ * k + t * k ^ 2) / h : ℝ) : ℂ)) * φ k := fun φ hφ0 => by
    rw [intervalIntegral.integral_of_le (by linarith), setIntegral_congr_set Ioc_ae_eq_Icc,
      ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    by_cases hk : k ∈ Icc (-(M + 1)) (M + 1)
    · rw [indicator_of_mem hk]
    · rw [indicator_of_notMem hk]
      have hgt : M < |k| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hk
        rcases hk with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      dsimp only
      rw [hφ0 k hgt, mul_zero]
  change (∫ k : ℝ, Complex.exp (-Complex.I * (((τ * k + t * k ^ 2) / h : ℝ) : ℂ)) * ψ k) =
    (-Complex.I * (h : ℂ)) *
      ∫ k : ℝ, Complex.exp (-Complex.I * (((τ * k + t * k ^ 2) / h : ℝ) : ℂ)) * deriv g k
  rw [hred ψ hψ0, hred (deriv g) hdg0]
  have hprod_d : ∀ k : ℝ, HasDerivAt
      (fun r : ℝ => Complex.exp (-Complex.I * (((τ * r + t * r ^ 2) / h : ℝ) : ℂ)) * g r)
      ((-Complex.I / (h : ℂ)) * (Complex.exp (-Complex.I * (((τ * k + t * k ^ 2) / h : ℝ) : ℂ)) * ψ k) +
        Complex.exp (-Complex.I * (((τ * k + t * k ^ 2) / h : ℝ) : ℂ)) * deriv g k) k := fun k => by
    have hd_ph : HasDerivAt (fun r : ℝ => (τ * r + t * r ^ 2) / h) ((τ + 2 * t * k) / h) k := by
      have h1 : HasDerivAt (fun r : ℝ => τ * r + t * r ^ 2) (τ + 2 * t * k) k := by
        have ha := (hasDerivAt_id k).const_mul τ
        have hb := (hasDerivAt_pow 2 k).const_mul t
        exact (ha.add hb).congr_deriv (by ring)
      exact h1.div_const h
    have hd_exp : HasDerivAt (fun r : ℝ => Complex.exp (-Complex.I * (((τ * r + t * r ^ 2) / h : ℝ) : ℂ)))
        (Complex.exp (-Complex.I * (((τ * k + t * k ^ 2) / h : ℝ) : ℂ)) *
          (-Complex.I * (((τ + 2 * t * k) / h : ℝ) : ℂ))) k :=
      (hd_ph.ofReal_comp.const_mul (-Complex.I)).cexp
    have hd_g : HasDerivAt g (deriv g k) k := (hg_cd.differentiable (by simp) k).hasDerivAt
    refine (hd_exp.mul hd_g).congr_deriv ?_
    by_cases hk : k ∈ tsupport ψ
    · have h1 : ((τ + 2 * t * k : ℝ) : ℂ) * (((τ + 2 * t * k)⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ (hlow k hk), Complex.ofReal_one]
      have h2 : (((τ + 2 * t * k) / h : ℝ) : ℂ) * (((τ + 2 * t * k)⁻¹ : ℝ) : ℂ) = 1 / (h : ℂ) := by
        rw [Complex.ofReal_div, div_mul_eq_mul_div, h1]
      dsimp only [g]
      linear_combination (Complex.exp (-Complex.I * (((τ * k + t * k ^ 2) / h : ℝ) : ℂ)) * (-Complex.I) * ψ k) * h2
    · have hψk : ψ k = 0 := image_eq_zero_of_notMem_tsupport hk
      dsimp only [g]; rw [hψk, zero_mul, mul_zero, mul_zero, mul_zero, zero_add]
  have hc1 : Continuous (fun k : ℝ => (-Complex.I / (h : ℂ)) * (Complex.exp (-Complex.I * (((τ * k + t * k ^ 2) / h : ℝ) : ℂ)) * ψ k)) := by
    have := hψ.continuous; fun_prop
  have hdg_cd : ContDiff ℝ ∞ (deriv g) := by
    have heq : deriv g = fun x => fderiv ℝ g x 1 := funext fun _ => rfl
    rw [heq]; exact (hg_cd.fderiv_right (by simp)).clm_apply contDiff_const
  have hc2 : Continuous (fun k : ℝ => Complex.exp (-Complex.I * (((τ * k + t * k ^ 2) / h : ℝ) : ℂ)) * deriv g k) := by
    have := hdg_cd.continuous; fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -(M + 1)) (b := M + 1)
    (fun k _ => hprod_d k) ((hc1.add hc2).intervalIntegrable _ _)
  have hb1 : g (M + 1) = 0 := hg0 (M + 1) (by rw [abs_of_pos (by linarith)]; linarith)
  have hb2 : g (-(M + 1)) = 0 := hg0 (-(M + 1)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
  rw [hb1, hb2, mul_zero, mul_zero, sub_self,
    intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at hftc
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hsol : (-Complex.I / (h : ℂ)) * (∫ k in (-(M + 1))..(M + 1), Complex.exp (-Complex.I * (((τ * k + t * k ^ 2) / h : ℝ) : ℂ)) * ψ k) =
      -(∫ k in (-(M + 1))..(M + 1), Complex.exp (-Complex.I * (((τ * k + t * k ^ 2) / h : ℝ) : ℂ)) * deriv g k) := by
    linear_combination hftc
  have hmul := congrArg ((-Complex.I * (h : ℂ)) * ·) hsol
  have hcoeff : (-Complex.I * (h : ℂ)) * (-Complex.I / (h : ℂ)) = -1 := by
    field_simp [hhC]; linear_combination hI2
  rw [← mul_assoc, hcoeff, neg_one_mul, mul_neg] at hmul
  exact neg_inj.mp hmul

/-- Uniform `m`-fold 1D quadratic-phase non-stationary IBP bound!
Whenever `δ ≤ |τ + 2 t k|` on `tsupport φ` and `|2 t| ≤ 16 * δ`, every iterated operator
`(quadIBPOp τ t)^[m] φ` satisfies `‖∫ exp(-i (τ k + t k²) / h) φ(k) dk‖ ≤ C * (h / δ)^m`! -/
theorem exists_quad_phase_ibp_bound {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (m : ℕ) :
    ∃ C > 0, ∀ {h τ t δ : ℝ}, 0 < h → 0 < δ → |2 * t| ≤ 16 * δ →
      (∀ k ∈ tsupport φ, δ ≤ |τ + 2 * t * k|) →
      ‖∫ k : ℝ, Complex.exp (-Complex.I * (((τ * k + t * k ^ 2) / h : ℝ) : ℂ)) * φ k‖ ≤
        C * (h / δ) ^ m := by
  -- Induction on r: for every r and j, ∃ C_{r, j} > 0 bounding ‖iteratedDeriv j ((quadIBPOp τ t)^[r] φ) k‖ ≤ C_{r, j} * δ^(-r)!
  have hiter_bd : ∀ r : ℕ, ∀ j : ℕ, ∃ C > 0, ∀ {τ t δ : ℝ}, 0 < δ → |2 * t| ≤ 16 * δ →
      (∀ k ∈ tsupport φ, δ ≤ |τ + 2 * t * k|) →
      ContDiff ℝ ∞ ((quadIBPOp τ t)^[r] φ) ∧
      tsupport ((quadIBPOp τ t)^[r] φ) ⊆ tsupport φ ∧
      ∀ k : ℝ, ‖iteratedDeriv j ((quadIBPOp τ t)^[r] φ) k‖ ≤ C * (δ⁻¹) ^ r := by
    intro r
    induction r with
    | zero =>
      intro j
      have hcd_j : ContDiff ℝ ∞ (iteratedDeriv j φ) := by
        induction j with
        | zero => simpa [iteratedDeriv_zero] using hφ
        | succ l ihl =>
          rw [iteratedDeriv_succ]
          have hd : deriv (iteratedDeriv l φ) = fun x => fderiv ℝ (iteratedDeriv l φ) x 1 := funext fun _ => rfl
          rw [hd]; exact (ihl.fderiv_right (by simp)).clm_apply contDiff_const
      obtain ⟨R, hR⟩ := hcs.isBounded.subset_closedBall (0 : ℝ)
      let M : ℝ := max R 1
      obtain ⟨B, hB⟩ := isCompact_Icc (a := -M) (b := M) |>.exists_bound_of_continuousOn hcd_j.continuous.norm.continuousOn
      refine ⟨max B 0 + 1, by positivity, fun {τ t δ} _ _ _ => ⟨hφ, Subset.rfl, fun k => ?_⟩⟩
      simp only [Function.iterate_zero_apply, pow_zero, mul_one]
      by_cases hk : k ∈ Icc (-M) M
      · have h1 := hB k hk
        rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
        exact h1.trans (by linarith [le_max_left B 0])
      · have hgt : M < |k| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hk
          rcases hk with h1 | h2
          · rw [abs_of_neg (by linarith [le_max_right R 1])]; linarith
          · rw [abs_of_pos (by linarith [le_max_right R 1])]; linarith
        have hev : φ =ᶠ[𝓝 k] fun _ => 0 :=
          Filter.Eventually.mono ((isOpen_lt continuous_const continuous_abs).mem_nhds hgt) fun x hx => by
            apply image_eq_zero_of_notMem_tsupport
            intro hm; have hb := hR hm; rw [mem_closedBall, Real.dist_eq, sub_zero] at hb
            linarith [le_max_left R 1]
        have hstep : ∀ l, iteratedDeriv l φ =ᶠ[𝓝 k] fun _ => 0 := fun l => by
          induction l with
          | zero => simpa [iteratedDeriv_zero] using hev
          | succ q ihq =>
            filter_upwards [ihq.eventuallyEq_nhds] with x hx
            rw [iteratedDeriv_succ, hx.deriv_eq, deriv_const]
        rw [(hstep j).eq_of_nhds, norm_zero]; positivity
    | succ r ih =>
      intro j
      choose C_prev hCp_pos hCp using fun l : Fin (j + 2) => ih l.1
      let C_new : ℝ := ∑ l : Fin (j + 2), ((j + 1).choose l.1 : ℝ) * C_prev l *
        (Nat.factorial (j + 1 - l.1) : ℝ) * (16 : ℝ) ^ (j + 1 - l.1) + 1
      refine ⟨C_new, by
        dsimp only [C_new]
        have hnn : 0 ≤ ∑ l : Fin (j + 2), ((j + 1).choose l.1 : ℝ) * C_prev l *
            (Nat.factorial (j + 1 - l.1) : ℝ) * (16 : ℝ) ^ (j + 1 - l.1) :=
          Finset.sum_nonneg fun l _ => mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCp_pos l).le)
            (Nat.cast_nonneg _)) (by positivity)
        linarith, fun {τ t δ} hδ h2t hlow => ?_⟩
      have hprev0 := hCp ⟨0, by omega⟩ hδ h2t hlow
      let ψ : ℝ → ℂ := (quadIBPOp τ t)^[r] φ
      have hψ_cd : ContDiff ℝ ∞ ψ := hprev0.1
      have hψ_sub : tsupport ψ ⊆ tsupport φ := hprev0.2.1
      have hstep_eq : (quadIBPOp τ t)^[r + 1] φ = quadIBPOp τ t ψ := Function.iterate_succ_apply' _ r φ
      let g : ℝ → ℂ := fun k => ψ k * (((τ + 2 * t * k)⁻¹ : ℝ) : ℂ)
      have hg_cd : ContDiff ℝ ∞ g := by
        rw [contDiff_iff_contDiffAt]; intro k
        by_cases hk : k ∈ tsupport ψ
        · have h0 : τ + 2 * t * k ≠ 0 := abs_pos.mp (lt_of_lt_of_le hδ (hlow k (hψ_sub hk)))
          have haff : ContDiffAt ℝ ∞ (fun x : ℝ => τ + 2 * t * x) k :=
            (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffAt
          exact hψ_cd.contDiffAt.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp k (haff.inv h0))
        · have hev : g =ᶠ[𝓝 k] fun _ => 0 :=
            Filter.Eventually.mono (isClosed_closure.isOpen_compl.mem_nhds hk) fun x hx => by
              dsimp only [g]; rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
          exact contDiffAt_const.congr_of_eventuallyEq hev
      have hq_cd : ContDiff ℝ ∞ (quadIBPOp τ t ψ) := by
        have heq : quadIBPOp τ t ψ = fun x => fderiv ℝ g x 1 := funext fun _ => rfl
        rw [heq]; exact (hg_cd.fderiv_right (by simp)).clm_apply contDiff_const
      have hq_sub : tsupport (quadIBPOp τ t ψ) ⊆ tsupport φ := by
        have hg_sub : tsupport g ⊆ tsupport ψ := tsupport_mul_subset_left
        exact (tsupport_deriv_subset (f := g)).trans (hg_sub.trans hψ_sub)
      rw [hstep_eq]
      refine ⟨hq_cd, hq_sub, fun k => ?_⟩
      by_cases hk : k ∈ tsupport φ
      · have hlow_k : δ ≤ |τ + 2 * t * k| := hlow k hk
        have h0_k : τ + 2 * t * k ≠ 0 := abs_pos.mp (lt_of_lt_of_le hδ hlow_k)
        have hinv_cd : ContDiffAt ℝ (j + 1) (fun x : ℝ => (((τ + 2 * t * x)⁻¹ : ℝ) : ℂ)) k := by
          have haff : ContDiffAt ℝ ∞ (fun x : ℝ => τ + 2 * t * x) k :=
            (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffAt
          exact (Complex.ofRealCLM.contDiff.contDiffAt.comp k (haff.inv h0_k)).of_le (by simp)
        have hiter : iteratedDeriv j (quadIBPOp τ t ψ) k = iteratedDeriv (j + 1) (ψ * fun x : ℝ => (((τ + 2 * t * x)⁻¹ : ℝ) : ℂ)) k := by
          rw [iteratedDeriv_succ']; rfl
        rw [hiter, iteratedDeriv_mul (hψ_cd.of_le (by simp : ((j + 1 : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).contDiffAt hinv_cd]
        refine (norm_sum_le _ _).trans ?_
        have hsum_le : (∑ l ∈ Finset.range (j + 2), ‖((j + 1).choose l : ℂ) * iteratedDeriv l ψ k *
              iteratedDeriv (j + 1 - l) (fun x : ℝ => (((τ + 2 * t * x)⁻¹ : ℝ) : ℂ)) k‖) ≤
            (∑ l : Fin (j + 2), ((j + 1).choose l.1 : ℝ) * C_prev l *
              (Nat.factorial (j + 1 - l.1) : ℝ) * (16 : ℝ) ^ (j + 1 - l.1)) * (δ⁻¹) ^ (r + 1) := by
          rw [← Fin.sum_univ_eq_sum_range, Finset.sum_mul]
          refine Finset.sum_le_sum fun l _ => ?_
          rw [norm_mul, norm_mul, Complex.norm_natCast]
          have hψ_l := (hCp l hδ h2t hlow).2.2 k
          have hinv_l : ‖iteratedDeriv (j + 1 - l.1) (fun x : ℝ => (((τ + 2 * t * x)⁻¹ : ℝ) : ℂ)) k‖ ≤
              (Nat.factorial (j + 1 - l.1) : ℝ) * (16 : ℝ) ^ (j + 1 - l.1) * δ⁻¹ := by
            have haff : ContDiffAt ℝ ∞ (fun x : ℝ => τ + 2 * t * x) k :=
              (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffAt
            have hinv_eq : iteratedDeriv (j + 1 - l.1) (fun x : ℝ => (((τ + 2 * t * x)⁻¹ : ℝ) : ℂ)) k =
                ((iteratedDeriv (j + 1 - l.1) (fun x : ℝ => (τ + 2 * t * x)⁻¹) k : ℝ) : ℂ) :=
              iteratedDeriv_ofReal_at (j + 1 - l.1) (haff.inv h0_k)
            rw [hinv_eq]
            rw [Complex.norm_real, Real.norm_eq_abs, iteratedDeriv_inv_affine (j + 1 - l.1) h0_k,
              abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
              abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_pow]
            have hpow_l : |2 * t| ^ (j + 1 - l.1) / |τ + 2 * t * k| ^ (j + 1 - l.1 + 1) ≤
                (16 : ℝ) ^ (j + 1 - l.1) * δ⁻¹ := by
              rw [pow_succ, ← div_div, ← div_pow, div_eq_mul_inv]
              have hq : |2 * t| / |τ + 2 * t * k| ≤ 16 := by
                rw [div_le_iff₀ (lt_of_lt_of_le hδ hlow_k)]
                exact h2t.trans (mul_le_mul_of_nonneg_left hlow_k (by norm_num))
              exact mul_le_mul (pow_le_pow_left₀ (by positivity) hq _)
                ((inv_le_inv₀ (lt_of_lt_of_le hδ hlow_k) hδ).mpr hlow_k) (by positivity) (by positivity)
            calc (Nat.factorial (j + 1 - l.1) : ℝ) * |2 * t| ^ (j + 1 - l.1) / |τ + 2 * t * k| ^ (j + 1 - l.1 + 1)
                = (Nat.factorial (j + 1 - l.1) : ℝ) * (|2 * t| ^ (j + 1 - l.1) / |τ + 2 * t * k| ^ (j + 1 - l.1 + 1)) := by ring
              _ ≤ (Nat.factorial (j + 1 - l.1) : ℝ) * ((16 : ℝ) ^ (j + 1 - l.1) * δ⁻¹) :=
                  mul_le_mul_of_nonneg_left hpow_l (Nat.cast_nonneg _)
              _ = _ := by ring
          calc ((j + 1).choose l.1 : ℝ) * ‖iteratedDeriv l.1 ψ k‖ *
                ‖iteratedDeriv (j + 1 - l.1) (fun x : ℝ => (((τ + 2 * t * x)⁻¹ : ℝ) : ℂ)) k‖
              ≤ ((j + 1).choose l.1 : ℝ) * (C_prev l * (δ⁻¹) ^ r) *
                  ((Nat.factorial (j + 1 - l.1) : ℝ) * (16 : ℝ) ^ (j + 1 - l.1) * δ⁻¹) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hψ_l (Nat.cast_nonneg _)) hinv_l
                  (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hCp_pos l).le (by positivity)))
            _ = ((j + 1).choose l.1 : ℝ) * C_prev l * (Nat.factorial (j + 1 - l.1) : ℝ) *
                  (16 : ℝ) ^ (j + 1 - l.1) * (δ⁻¹) ^ (r + 1) := by rw [pow_succ]; ring
        refine hsum_le.trans ?_
        exact mul_le_mul_of_nonneg_right (by dsimp only [C_new]; linarith) (by positivity)
      · have hev : quadIBPOp τ t ψ =ᶠ[𝓝 k] fun _ => 0 :=
          Filter.Eventually.mono (isClosed_closure.isOpen_compl.mem_nhds hk) fun x hx =>
            image_eq_zero_of_notMem_tsupport (fun hm => hx (hq_sub hm))
        have hstep : ∀ l, iteratedDeriv l (quadIBPOp τ t ψ) =ᶠ[𝓝 k] fun _ => 0 := fun l => by
          induction l with
          | zero => simpa [iteratedDeriv_zero] using hev
          | succ q ihq =>
            filter_upwards [ihq.eventuallyEq_nhds] with x hx
            rw [iteratedDeriv_succ, hx.deriv_eq, deriv_const]
        rw [(hstep j).eq_of_nhds, norm_zero]
        have hCnn : 0 ≤ C_new := by
          dsimp only [C_new]
          have hnn : 0 ≤ ∑ l : Fin (j + 2), ((j + 1).choose l.1 : ℝ) * C_prev l *
              (Nat.factorial (j + 1 - l.1) : ℝ) * (16 : ℝ) ^ (j + 1 - l.1) :=
            Finset.sum_nonneg fun l _ => mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCp_pos l).le)
              (Nat.cast_nonneg _)) (by positivity)
          linarith
        exact mul_nonneg hCnn (by positivity)
  obtain ⟨R, hR⟩ := hcs.isBounded.subset_closedBall (0 : ℝ)
  let M : ℝ := max R 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  obtain ⟨C_m, hCm_pos, hCm⟩ := hiter_bd m 0
  refine ⟨2 * M * C_m + 1, by positivity, fun {h τ t δ} hh hδ h2t hlow => ?_⟩
  -- Iterate quad_phase_ibp_one m times!
  have hrec : ∀ r : ℕ, r ≤ m →
      (∫ k : ℝ, Complex.exp (-Complex.I * (((τ * k + t * k ^ 2) / h : ℝ) : ℂ)) * φ k) =
        (-Complex.I * (h : ℂ)) ^ r *
          ∫ k : ℝ, Complex.exp (-Complex.I * (((τ * k + t * k ^ 2) / h : ℝ) : ℂ)) *
            ((quadIBPOp τ t)^[r] φ) k := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ihr =>
      intro hr
      rw [ihr (by omega)]
      obtain ⟨_, _, hprev⟩ := hiter_bd r 0
      obtain ⟨hcd_r, hsub_r, _⟩ := hprev hδ h2t hlow
      have hcs_r : HasCompactSupport ((quadIBPOp τ t)^[r] φ) :=
        HasCompactSupport.of_support_subset_isCompact hcs (subset_tsupport _ |>.trans hsub_r)
      have hlow_r : ∀ k ∈ tsupport ((quadIBPOp τ t)^[r] φ), τ + 2 * t * k ≠ 0 := fun k hk =>
        abs_pos.mp (lt_of_lt_of_le hδ (hlow k (hsub_r hk)))
      rw [quad_phase_ibp_one hcd_r hcs_r hh hlow_r, ← mul_assoc, ← pow_succ, Function.iterate_succ_apply']
  rw [hrec m le_rfl, norm_mul, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_of_nonneg hh.le]
  obtain ⟨hcd_m, hsub_m, hbd_m⟩ := hCm hδ h2t hlow
  have hpt_le : ∀ k : ℝ,
      ‖Complex.exp (-Complex.I * (((τ * k + t * k ^ 2) / h : ℝ) : ℂ)) * ((quadIBPOp τ t)^[m] φ) k‖ ≤
        (Icc (-M) M).indicator (fun _ => C_m * (δ⁻¹) ^ m) k := fun k => by
    rw [norm_mul, show -Complex.I * (((τ * k + t * k ^ 2) / h : ℝ) : ℂ) =
      ((-((τ * k + t * k ^ 2) / h) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
    by_cases hk : k ∈ Icc (-M) M
    · rw [indicator_of_mem hk]
      simpa [iteratedDeriv_zero] using hbd_m k
    · rw [indicator_of_notMem hk]
      have hgt : M < |k| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hk
        rcases hk with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hnot : k ∉ tsupport φ := fun hm => by
        have hb := hR hm; rw [mem_closedBall, Real.dist_eq, sub_zero] at hb
        linarith [le_max_left R 1]
      rw [image_eq_zero_of_notMem_tsupport (fun hm => hnot (hsub_m hm)), norm_zero]
  have hdom : Integrable ((Icc (-M) M).indicator fun _ => C_m * (δ⁻¹) ^ m) volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hi_l : Integrable (fun k => ‖Complex.exp (-Complex.I * (((τ * k + t * k ^ 2) / h : ℝ) : ℂ)) *
      ((quadIBPOp τ t)^[m] φ) k‖) volume := by
    refine hdom.mono' ((Continuous.mul (by fun_prop) hcd_m.continuous).norm.aestronglyMeasurable)
      (Eventually.of_forall fun k => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt_le k)
  have hint_le : ‖∫ k : ℝ, Complex.exp (-Complex.I * (((τ * k + t * k ^ 2) / h : ℝ) : ℂ)) * ((quadIBPOp τ t)^[m] φ) k‖ ≤
      (2 * M * C_m) * (δ⁻¹) ^ m := by
    calc _ ≤ ∫ k : ℝ, ‖Complex.exp (-Complex.I * (((τ * k + t * k ^ 2) / h : ℝ) : ℂ)) * ((quadIBPOp τ t)^[m] φ) k‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ k : ℝ, (Icc (-M) M).indicator (fun _ => C_m * (δ⁻¹) ^ m) k := integral_mono hi_l hdom hpt_le
      _ = (2 * M * C_m) * (δ⁻¹) ^ m := by
          rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]; ring
  calc h ^ m * ‖∫ k : ℝ, Complex.exp (-Complex.I * (((τ * k + t * k ^ 2) / h : ℝ) : ℂ)) * ((quadIBPOp τ t)^[m] φ) k‖
      ≤ h ^ m * ((2 * M * C_m) * (δ⁻¹) ^ m) := mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = (2 * M * C_m) * (h / δ) ^ m := by rw [div_eq_mul_inv, mul_pow]; ring
    _ ≤ (2 * M * C_m + 1) * (h / δ) ^ m := by nlinarith [pow_nonneg (div_nonneg hh.le hδ.le) m]

/-- Dyadic-shell Schrödinger spectral multiplier `eCut(k) ∫ exp(i t (E - k²)/h) shellCut(T, t) dampedWin(s₀, h, t) dt`. -/
def schrodShellMul (s₀ h E T : ℝ) (eCut : ℝ → ℝ) (k : ℝ) : ℂ :=
  ((eCut k : ℝ) : ℂ) *
    ∫ t : ℝ, Complex.exp (Complex.I * ((t * (E - k ^ 2) / h : ℝ) : ℂ)) *
      (((shellCut T t : ℝ) : ℂ) * dampedWin s₀ h t)

/-- **1D Wave-Schrödinger Spectral Conversion for a Dyadic Shell `T ∈ [h^{1-ε}, 2 s₀]`**:
For ANY even smooth cutoff `eCut : ℝ → ℝ` supported on `1/2 ≤ |k| ≤ 2`, `0 < s₀`, `0 < ε ≤ 1/4`, and ANY `M : ℕ`:
the wave kernel `W_T = waveKernel h (schrodShellMul s₀ h E T eCut)` satisfies:
1. Exact cosine representation: for EVERY `λ ≥ 0`,
   `schrodShellMul s₀ h E T eCut (h * √λ) = ∫ τ, W_T τ * cos(τ √λ) dτ`;
2. Super-polynomial tail decay outside `[T / 4, 16 T]`:
   `∫_{τ : |τ| < T/4 ∨ 16 T < |τ|} ‖W_T τ‖ dτ ≤ C * h ^ M`;
3. Polynomial kept-window `L¹` bound:
   `∫_{τ : T/4 ≤ |τ| ∧ |τ| ≤ 16 T} ‖W_T τ‖ dτ ≤ C * h⁻¹`! -/
theorem schrod_shell_wave_transform {eCut : ℝ → ℝ} (heCut_cd : ContDiff ℝ ∞ eCut)
    (heCut_even : ∀ k, eCut (-k) = eCut k)
    (heCut_supp : tsupport eCut ⊆ {k : ℝ | 1 / 2 ≤ |k| ∧ |k| ≤ 2})
    {s₀ ε : ℝ} (hs₀ : 0 < s₀) (hε : 0 < ε) (hε_le : ε ≤ 1 / 4) (M : ℕ) :
    ∃ C > 0, ∀ {h E T : ℝ}, 0 < h → h ≤ 1 → E ∈ Icc (1 / 2 : ℝ) 2 →
      h ^ (1 - ε) ≤ T → T ≤ 2 * s₀ →
      let W_T : ℝ → ℂ := waveKernel h (schrodShellMul s₀ h E T eCut)
      Integrable W_T volume ∧
      (∀ lam : ℝ, 0 ≤ lam →
        schrodShellMul s₀ h E T eCut (h * Real.sqrt lam) =
          ∫ τ : ℝ, W_T τ * ((Real.cos (τ * Real.sqrt lam) : ℝ) : ℂ)) ∧
      (∫ τ in {τ : ℝ | |τ| < T / 4 ∨ 16 * T < |τ|}, ‖W_T τ‖) ≤ C * h ^ M ∧
      (∫ τ in {τ : ℝ | T / 4 ≤ |τ| ∧ |τ| ≤ 16 * T}, ‖W_T τ‖) ≤ C * h⁻¹ := by
  let m : ℕ := Nat.ceil (((M + 2 : ℕ) : ℝ) / ε) + 2
  have hm_ge2 : 2 ≤ m := by dsimp only [m]; omega
  have hm1_eps : ((M + 1 : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) * ε := by
    have h1 : ((M + 2 : ℕ) : ℝ) / ε ≤ ((m - 1 : ℕ) : ℝ) := by
      have hc := Nat.le_ceil (((M + 2 : ℕ) : ℝ) / ε)
      have hm_eq : m - 1 = Nat.ceil (((M + 2 : ℕ) : ℝ) / ε) + 1 := by dsimp only [m]; omega
      rw [hm_eq]; exact hc.trans (by exact_mod_cast Nat.le_succ _)
    have h2 := (div_le_iff₀ hε).mp h1
    push_cast at h2 ⊢; linarith
  have heCut_cs : HasCompactSupport eCut :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2 : ℝ)) (b := 2)) fun k hk =>
      abs_le.mp (heCut_supp (subset_tsupport _ hk)).2
  have heCutC_cd : ContDiff ℝ ∞ (fun k => (eCut k : ℂ)) := Complex.ofRealCLM.contDiff.comp heCut_cd
  have heCutC_cs : HasCompactSupport (fun k => (eCut k : ℂ)) := heCut_cs.comp_left Complex.ofReal_zero
  obtain ⟨C_ibp, hCibp_pos, hCibp⟩ := exists_quad_phase_ibp_bound heCutC_cd heCutC_cs m
  obtain ⟨M_dw, hMdw_pos, hMdw⟩ := exists_dampedWin_deriv_bound hs₀ 0
  obtain ⟨M_e, hMe⟩ := isCompact_Icc (a := (-2 : ℝ)) (b := 2) |>.exists_bound_of_continuousOn heCut_cd.continuous.norm.continuousOn
  let B_e : ℝ := max M_e 0 + 1
  have hBe_pos : 0 < B_e := by dsimp only [B_e]; positivity
  have heCut_le : ∀ k : ℝ, |eCut k| ≤ B_e := fun k => by
    by_cases hk : k ∈ Icc (-2 : ℝ) 2
    · have h1 := hMe k hk
      rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs] at h1
      dsimp only [B_e]; linarith [le_max_left M_e 0]
    · have hnot : k ∉ tsupport eCut := fun hm => hk (abs_le.mp (heCut_supp hm).2)
      rw [image_eq_zero_of_notMem_tsupport hnot, abs_zero]; exact hBe_pos.le
  let C_tail : ℝ := (2 * Real.pi)⁻¹ * (4 * M_dw * C_ibp) * (2 * s₀) * ((4 : ℝ) ^ m * (1 / 2) + (2 : ℝ) ^ m * 2)
  let C_kept : ℝ := (2 * Real.pi)⁻¹ * (4 * M_dw * (4 * B_e)) * (2 * s₀) * (32 * (2 * s₀))
  refine ⟨C_tail + C_kept + 1, by dsimp only [C_tail, C_kept]; positivity, fun {h E T} hh hh1 hE hT_lo hT_hi => ?_⟩
  intro W_T
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.rpow_pos_of_pos hh (1 - ε)) hT_lo
  -- Smoothness, compact support, and evenness of g = schrodShellMul s₀ h E T eCut!
  let χ_T : ℝ → ℂ := fun t => ((shellCut T t : ℝ) : ℂ) * dampedWin s₀ h t
  have hχT_cont : Continuous χ_T := by
    have hdw_c : Continuous (dampedWin s₀ h) := by
      have hf : ContDiff ℝ ∞ (fun r => kHat (r / s₀)) := kHat_contDiff.comp (contDiff_id.div_const s₀)
      have hd1 : ContDiff ℝ ∞ (deriv fun r => kHat (r / s₀)) := by
        have h : deriv (fun r => kHat (r / s₀)) = fun x => fderiv ℝ (fun r => kHat (r / s₀)) x 1 := funext fun _ => rfl
        rw [h]; exact (hf.fderiv_right (by simp)).clm_apply contDiff_const
      have hd2 : ContDiff ℝ ∞ (iteratedDeriv 2 fun r => kHat (r / s₀)) := by
        have h : iteratedDeriv 2 (fun r => kHat (r / s₀)) = fun x => fderiv ℝ (deriv fun r => kHat (r / s₀)) x 1 := by
          ext x; rw [iteratedDeriv_succ, iteratedDeriv_one]; rfl
        rw [h]; exact (hd1.fderiv_right (by simp)).clm_apply contDiff_const
      unfold dampedWin
      exact ((Complex.ofRealCLM.contDiff.comp hf).sub (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hd1))).sub
        (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hd2)) |>.continuous
    exact (Complex.continuous_ofReal.comp (shellCut_contDiff T).continuous).mul hdw_c
  have hχT_zero : ∀ t, (|t| < T / 2 ∨ 2 * T < |t|) → χ_T t = 0 := fun t ht => by
    dsimp only [χ_T]
    rcases ht with hlt | hgt
    · rw [shellCut_eq_zero_of_abs_le hT_pos hlt.le, Complex.ofReal_zero, zero_mul]
    · rw [shellCut_eq_zero_of_abs_ge hT_pos hgt.le, Complex.ofReal_zero, zero_mul]
  have hχT_bd : ∀ t : ℝ, ‖χ_T t‖ ≤ M_dw := fun t => by
    dsimp only [χ_T]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hsc_le : |shellCut T t| ≤ 1 := by
      unfold shellCut; rw [abs_le]
      constructor <;> linarith [hsCutoff_nonneg (t / (2 * T)), hsCutoff_le_one (t / (2 * T)),
        hsCutoff_nonneg (t / T), hsCutoff_le_one (t / T)]
    have hdw0 : ‖dampedWin s₀ h t‖ ≤ M_dw := by simpa [iteratedDeriv_zero] using hMdw hh hh1 t
    exact (mul_le_of_le_one_left (norm_nonneg _) hsc_le).trans hdw0
  have hχT_cs : HasCompactSupport χ_T :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(2 * T)) (b := 2 * T)) fun t ht => by
      by_contra hnot
      have hgt : 2 * T < |t| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hnot
        rcases hnot with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      exact ht (hχT_zero t (Or.inr hgt))
  have hχT_int : Integrable χ_T volume := hχT_cont.integrable_of_hasCompactSupport hχT_cs
  -- Smoothness of g(k) = eCut(k) * ∫ exp(i t (E - k²)/h) χ_T(t) dt (via parameter-dependent smooth integral on [-2T, 2T])
  have hg_cd : ContDiff ℝ ∞ (schrodShellMul s₀ h E T eCut) := by
    have hint_cd : ContDiff ℝ ∞ (fun k : ℝ => ∫ t : ℝ, Complex.exp (Complex.I * ((t * (E - k ^ 2) / h : ℝ) : ℂ)) * χ_T t) := by
      -- Express as compactly supported integral over Icc (-2T) (2T) and differentiate infinitely under the integral!
      have hI : ∀ k : ℝ, (∫ t : ℝ, Complex.exp (Complex.I * ((t * (E - k ^ 2) / h : ℝ) : ℂ)) * χ_T t) =
          ∫ t in Icc (-(2 * T)) (2 * T), Complex.exp (Complex.I * ((t * (E - k ^ 2) / h : ℝ) : ℂ)) * χ_T t := fun k => by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
        intro t ht
        have hgt : 2 * T < |t| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at ht
          rcases ht with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        rw [hχT_zero t (Or.inr hgt), mul_zero]
      simp_rw [hI]
      have hcd_p : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Complex.exp (Complex.I * ((p.2 * (E - p.1 ^ 2) / h : ℝ) : ℂ))) := by
        have harg : ContDiff ℝ ∞ (fun p : ℝ × ℝ => p.2 * (E - p.1 ^ 2) / h) :=
          (contDiff_snd.mul (contDiff_const.sub (contDiff_fst.pow 2))).div_const h
        exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp harg)).cexp
      -- Prove ContDiff ℝ m for every natural m by induction using hasDerivAt_integral_of_dominated_loc_of_deriv_le!
      rw [contDiff_infty]
      intro r
      -- Notice: ∂_k^r [exp(i t (E - k²)/h)] is a polynomial in (t, k) times exp(i t (E - k²)/h),
      -- smooth and bounded on compact [-2T, 2T] × [k₀-1, k₀+1]!
      have hgen : ∀ (q : ℕ) (P : ℝ → ℝ → ℂ), ContDiff ℝ ∞ (fun p : ℝ × ℝ => P p.1 p.2) →
          ContDiff ℝ q (fun k : ℝ => ∫ t in Icc (-(2 * T)) (2 * T),
            P k t * Complex.exp (Complex.I * ((t * (E - k ^ 2) / h : ℝ) : ℂ)) * χ_T t) := by
        intro q
        induction q with
        | zero =>
          intro P hP
          simp only [Nat.cast_zero, contDiff_zero]
          refine continuous_iff_continuousAt.mpr fun k₀ => ?_
          have hcomp : IsCompact (closedBall k₀ 1 ×ˢ Icc (-(2 * T)) (2 * T)) :=
            (isCompact_closedBall k₀ 1).prod isCompact_Icc
          obtain ⟨B_P, hBP⟩ := hcomp.exists_bound_of_continuousOn hP.continuous.continuousOn
          refine continuousAt_of_dominated (bound := fun _ => max B_P 0 * M_dw) ?_ ?_
            (integrableOn_const (hs := measure_Icc_lt_top.ne)) ?_
          · exact Eventually.of_forall fun k =>
              ((hP.continuous.comp (continuous_const.prodMk continuous_id)).mul
                ((hcd_p.continuous.comp (continuous_const.prodMk continuous_id))) |>.mul hχT_cont).aestronglyMeasurable
          · filter_upwards [closedBall_mem_nhds k₀ zero_lt_one] with k hk
            filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
            rw [norm_mul, norm_mul,
              show Complex.I * ((t * (E - k ^ 2) / h : ℝ) : ℂ) = ((t * (E - k ^ 2) / h : ℝ) : ℂ) * Complex.I by ring,
              Complex.norm_exp_ofReal_mul_I, mul_one]
            exact mul_le_mul ((hBP (k, t) ⟨hk, ht⟩).trans (le_max_left _ _)) (hχT_bd t) (norm_nonneg _) (le_max_right _ _)
          · exact Eventually.of_forall fun t =>
              ((hP.continuous.comp (continuous_id.prodMk continuous_const)).mul
                (hcd_p.continuous.comp (continuous_id.prodMk continuous_const)) |>.mul continuous_const).continuousAt
        | succ q ihq =>
          intro P hP
          let P' : ℝ → ℝ → ℂ := fun k t =>
            fderiv ℝ (fun p : ℝ × ℝ => P p.1 p.2) (k, t) (1, 0) +
              P k t * (-2 * Complex.I * ((t * k / h : ℝ) : ℂ))
          have hP'_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ => P' p.1 p.2) := by
            have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => fderiv ℝ (fun q : ℝ × ℝ => P q.1 q.2) p (1, 0)) :=
              (hP.fderiv_right (by simp)).clm_apply contDiff_const
            have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => P p.1 p.2 * (-2 * Complex.I * ((p.2 * p.1 / h : ℝ) : ℂ))) :=
              hP.mul (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ((contDiff_snd.mul contDiff_fst).div_const h)))
            exact h1.add h2
          have hderiv_all : ∀ k₀ : ℝ, HasDerivAt
              (fun k : ℝ => ∫ t in Icc (-(2 * T)) (2 * T),
                P k t * Complex.exp (Complex.I * ((t * (E - k ^ 2) / h : ℝ) : ℂ)) * χ_T t)
              (∫ t in Icc (-(2 * T)) (2 * T),
                P' k₀ t * Complex.exp (Complex.I * ((t * (E - k₀ ^ 2) / h : ℝ) : ℂ)) * χ_T t) k₀ := fun k₀ => by
            have hcomp : IsCompact (closedBall k₀ 1 ×ˢ Icc (-(2 * T)) (2 * T)) :=
              (isCompact_closedBall k₀ 1).prod isCompact_Icc
            obtain ⟨B_P, hBP⟩ := hcomp.exists_bound_of_continuousOn hP.continuous.continuousOn
            obtain ⟨B_P', hBP'⟩ := hcomp.exists_bound_of_continuousOn hP'_cd.continuous.continuousOn
            refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
              (F := fun k t => P k t * Complex.exp (Complex.I * ((t * (E - k ^ 2) / h : ℝ) : ℂ)) * χ_T t)
              (F' := fun k t => P' k t * Complex.exp (Complex.I * ((t * (E - k ^ 2) / h : ℝ) : ℂ)) * χ_T t)
              (ball_mem_nhds k₀ zero_lt_one)
              (Eventually.of_forall fun k =>
                ((hP.continuous.comp (continuous_const.prodMk continuous_id)).mul
                  (hcd_p.continuous.comp (continuous_const.prodMk continuous_id)) |>.mul hχT_cont).aestronglyMeasurable)
              ((integrableOn_const (hs := measure_Icc_lt_top.ne) (C := max B_P 0 * M_dw)).mono'
                ((hP.continuous.comp (continuous_const.prodMk continuous_id)).mul
                  (hcd_p.continuous.comp (continuous_const.prodMk continuous_id)) |>.mul hχT_cont).aestronglyMeasurable
                ((ae_restrict_mem measurableSet_Icc).mono fun t ht => by
                  rw [norm_mul, norm_mul,
                    show Complex.I * ((t * (E - k₀ ^ 2) / h : ℝ) : ℂ) = ((t * (E - k₀ ^ 2) / h : ℝ) : ℂ) * Complex.I by ring,
                    Complex.norm_exp_ofReal_mul_I, mul_one]
                  exact mul_le_mul ((hBP (k₀, t) ⟨mem_closedBall_self zero_le_one, ht⟩).trans (le_max_left _ _))
                    (hχT_bd t) (norm_nonneg _) (le_max_right _ _)))
              ((hP'_cd.continuous.comp (continuous_const.prodMk continuous_id)).mul
                (hcd_p.continuous.comp (continuous_const.prodMk continuous_id)) |>.mul hχT_cont).aestronglyMeasurable
              ((ae_restrict_mem measurableSet_Icc).mono fun t ht k hk => by
                rw [norm_mul, norm_mul,
                  show Complex.I * ((t * (E - k ^ 2) / h : ℝ) : ℂ) = ((t * (E - k ^ 2) / h : ℝ) : ℂ) * Complex.I by ring,
                  Complex.norm_exp_ofReal_mul_I, mul_one]
                exact mul_le_mul ((hBP' (k, t) ⟨ball_subset_closedBall hk, ht⟩).trans (le_max_left _ _))
                  (hχT_bd t) (norm_nonneg _) (le_max_right _ _))
              (integrableOn_const (hs := measure_Icc_lt_top.ne))
              (Eventually.of_forall fun t k _ => by
                have hd1 : HasDerivAt (fun r : ℝ => P r t) (fderiv ℝ (fun p : ℝ × ℝ => P p.1 p.2) (k, t) (1, 0)) k := by
                  have hpair : HasDerivAt (fun r : ℝ => (r, t)) (1, 0) k := (hasDerivAt_id k).prodMk (hasDerivAt_const k t)
                  exact (hP.differentiable (by simp) (k, t)).hasFDerivAt.comp_hasDerivAt k hpair
                have hd2 : HasDerivAt (fun r : ℝ => Complex.exp (Complex.I * ((t * (E - r ^ 2) / h : ℝ) : ℂ)))
                    (Complex.exp (Complex.I * ((t * (E - k ^ 2) / h : ℝ) : ℂ)) * (-2 * Complex.I * ((t * k / h : ℝ) : ℂ))) k := by
                  have ha : HasDerivAt (fun r : ℝ => t * (E - r ^ 2) / h) (-2 * (t * k / h)) k := by
                    have hq := (((hasDerivAt_const k E).sub (hasDerivAt_pow 2 k)).const_mul t).div_const h
                    refine hq.congr_deriv ?_; ring
                  refine (ha.ofReal_comp.const_mul Complex.I).cexp.congr_deriv ?_
                  push_cast; ring
                refine ((hd1.mul hd2).mul_const (χ_T t)).congr_deriv ?_
                dsimp only [P']; ring)).2
          simp only [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
          refine ⟨fun k => (hderiv_all k).differentiableAt, ?_, ?_⟩
          · simp
          · have heq : deriv (fun k : ℝ => ∫ t in Icc (-(2 * T)) (2 * T),
                P k t * Complex.exp (Complex.I * ((t * (E - k ^ 2) / h : ℝ) : ℂ)) * χ_T t) =
                fun k => ∫ t in Icc (-(2 * T)) (2 * T),
                  P' k t * Complex.exp (Complex.I * ((t * (E - k ^ 2) / h : ℝ) : ℂ)) * χ_T t :=
              funext fun k => (hderiv_all k).deriv
            rw [heq]
            exact ihq P' hP'_cd
      simpa using hgen r (fun _ _ => 1) contDiff_const
    exact heCutC_cd.mul hint_cd
  have hg_cs : HasCompactSupport (schrodShellMul s₀ h E T eCut) := heCutC_cs.mul_right
  have hg_even : ∀ k, schrodShellMul s₀ h E T eCut (-k) = schrodShellMul s₀ h E T eCut k := fun k => by
    unfold schrodShellMul; rw [heCut_even k, neg_sq]
  obtain ⟨hWT_int, hinv_all⟩ := even_cos_fourier_inversion hh hg_cd hg_cs hg_even 0
  refine ⟨hWT_int, fun lam hlam => ?_, ?_, ?_⟩
  · have hinv := (even_cos_fourier_inversion hh hg_cd hg_cs hg_even (h * Real.sqrt lam)).2
    rw [hinv]
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    dsimp only [W_T]
    have hmul : τ * (h * Real.sqrt lam) / h = τ * Real.sqrt lam := by field_simp [hh.ne']
    rw [hmul]
  -- Fubini representation of W_T(τ) for pointwise bounds!
  all_goals
    have hWT_fub : ∀ τ : ℝ, W_T τ = ((2 * Real.pi * h : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, χ_T t * Complex.exp (Complex.I * ((t * E / h : ℝ) : ℂ)) *
          ∫ k : ℝ, Complex.exp (-Complex.I * (((τ * k + t * k ^ 2) / h : ℝ) : ℂ)) * ((eCut k : ℝ) : ℂ) := fun τ => by
      dsimp only [W_T]; unfold waveKernel schrodShellMul; congr 1
      have hprod : Integrable (fun p : ℝ × ℝ =>
          Complex.exp (-Complex.I * ((τ * p.1 / h : ℝ) : ℂ)) * ((eCut p.1 : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((p.2 * (E - p.1 ^ 2) / h : ℝ) : ℂ)) * χ_T p.2))
          (volume.prod volume) := by
        have hdom : Integrable (fun p : ℝ × ℝ => ‖(eCut p.1 : ℂ)‖ * ‖χ_T p.2‖) (volume.prod volume) :=
          (heCutC_cd.continuous.integrable_of_hasCompactSupport heCutC_cs).norm.mul_prod hχT_int.norm
        refine hdom.mono' (by fun_prop) (Eventually.of_forall fun p => ?_)
        rw [norm_mul, norm_mul, norm_mul,
          show -Complex.I * ((τ * p.1 / h : ℝ) : ℂ) = ((-(τ * p.1 / h) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          show Complex.I * ((p.2 * (E - p.1 ^ 2) / h : ℝ) : ℂ) = ((p.2 * (E - p.1 ^ 2) / h : ℝ) : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, one_mul, one_mul]
      have h1 : (∫ k : ℝ, Complex.exp (-Complex.I * ((τ * k / h : ℝ) : ℂ)) *
            (((eCut k : ℝ) : ℂ) * ∫ t : ℝ, Complex.exp (Complex.I * ((t * (E - k ^ 2) / h : ℝ) : ℂ)) * χ_T t)) =
          ∫ k : ℝ, ∫ t : ℝ, Complex.exp (-Complex.I * ((τ * k / h : ℝ) : ℂ)) * ((eCut k : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((t * (E - k ^ 2) / h : ℝ) : ℂ)) * χ_T t) := by
        refine integral_congr_ae (Eventually.of_forall fun k => ?_)
        dsimp only
        rw [← mul_assoc, ← integral_const_mul]
      rw [h1, integral_integral_swap hprod]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun k => ?_)
      dsimp only
      have hexp : Complex.exp (-Complex.I * ((τ * k / h : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((t * (E - k ^ 2) / h : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((t * E / h : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * (((τ * k + t * k ^ 2) / h : ℝ) : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination ((eCut k : ℝ) : ℂ) * χ_T t * hexp
  · -- Tail bound: ∫_{|τ| < T/4 ∨ 16 T < |τ|} ‖W_T τ‖ dτ ≤ C * h^M!
    have hpt_small : ∀ τ : ℝ, |τ| < T / 4 →
        ‖W_T τ‖ ≤ (2 * Real.pi * h)⁻¹ * (4 * T * M_dw * (C_ibp * (h / (T / 4)) ^ m)) := fun τ hτ => by
      rw [hWT_fub τ, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hinner : ∀ t : ℝ, ‖χ_T t * Complex.exp (Complex.I * ((t * E / h : ℝ) : ℂ)) *
            ∫ k : ℝ, Complex.exp (-Complex.I * (((τ * k + t * k ^ 2) / h : ℝ) : ℂ)) * ((eCut k : ℝ) : ℂ)‖ ≤
          (Icc (-(2 * T)) (2 * T)).indicator (fun _ => M_dw * (C_ibp * (h / (T / 4)) ^ m)) t := fun t => by
        by_cases ht : T / 2 ≤ |t| ∧ |t| ≤ 2 * T
        · rw [indicator_of_mem (abs_le.mp ht.2), norm_mul, norm_mul,
            show Complex.I * ((t * E / h : ℝ) : ℂ) = ((t * E / h : ℝ) : ℂ) * Complex.I by ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          have hlow_k : ∀ k ∈ tsupport (fun r => (eCut r : ℂ)), T / 4 ≤ |τ + 2 * t * k| := fun k hk => by
            have hk_e : k ∈ tsupport eCut := tsupport_comp_subset Complex.ofReal_zero eCut hk
            have hk_lo := (heCut_supp hk_e).1
            have h2tk : T / 2 ≤ |2 * t * k| := by
              rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
              nlinarith [ht.1, hk_lo]
            have htri := abs_sub_abs_le_abs_sub (2 * t * k) (-τ)
            rw [sub_neg_eq_add, abs_neg, add_comm] at htri
            linarith
          have hibp := hCibp hh (by positivity : 0 < T / 4)
            (by rw [abs_mul, abs_of_pos zero_lt_two]; linarith [ht.2]) hlow_k
          exact mul_le_mul (hχT_bd t) hibp (norm_nonneg _) hMdw_pos.le
        · have h0 : χ_T t = 0 := by
            by_cases h1 : |t| < T / 2
            · exact hχT_zero t (Or.inl h1)
            · have h2 : 2 * T < |t| := by push Not at ht h1; exact ht h1
              exact hχT_zero t (Or.inr h2)
          rw [h0, zero_mul, zero_mul, norm_zero]
          exact indicator_nonneg (fun _ _ => by positivity) _
      have hdom : Integrable ((Icc (-(2 * T)) (2 * T)).indicator fun _ => M_dw * (C_ibp * (h / (T / 4)) ^ m)) volume :=
        (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
      have hi_t : Integrable (fun t => ‖χ_T t * Complex.exp (Complex.I * ((t * E / h : ℝ) : ℂ)) *
          ∫ k : ℝ, Complex.exp (-Complex.I * (((τ * k + t * k ^ 2) / h : ℝ) : ℂ)) * ((eCut k : ℝ) : ℂ)‖) volume :=
        hdom.mono' (by
          have hc_k : Continuous fun t : ℝ => ∫ k : ℝ, Complex.exp (-Complex.I * (((τ * k + t * k ^ 2) / h : ℝ) : ℂ)) * ((eCut k : ℝ) : ℂ) := by
            refine continuous_iff_continuousAt.mpr fun t₀ => continuousAt_of_dominated
              (bound := fun k => ‖(eCut k : ℂ)‖)
              (Eventually.of_forall fun t =>
                ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
                  (((continuous_const.mul continuous_id).add (continuous_const.mul (continuous_id.pow 2))).div_const h)))).mul
                  heCutC_cd.continuous).aestronglyMeasurable)
              (Eventually.of_forall fun t => Eventually.of_forall fun k => by
                rw [norm_mul, show -Complex.I * (((τ * k + t * k ^ 2) / h : ℝ) : ℂ) =
                  ((-((τ * k + t * k ^ 2) / h) : ℝ) : ℂ) * Complex.I by push_cast; ring,
                  Complex.norm_exp_ofReal_mul_I, one_mul])
              (heCutC_cd.continuous.integrable_of_hasCompactSupport heCutC_cs).norm
              (Eventually.of_forall fun k =>
                ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
                  (((continuous_const.add (continuous_id.mul continuous_const)).div_const h))))).mul continuous_const).continuousAt)
          exact ((hχT_cont.mul (by fun_prop)).mul hc_k).norm.aestronglyMeasurable)
          (Eventually.of_forall fun t => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hinner t)
      calc _ ≤ ∫ t : ℝ, ‖_‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t : ℝ, (Icc (-(2 * T)) (2 * T)).indicator (fun _ => M_dw * (C_ibp * (h / (T / 4)) ^ m)) t :=
            integral_mono hi_t hdom hinner
        _ = 4 * T * M_dw * (C_ibp * (h / (T / 4)) ^ m) := by
            rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]; ring
    have hpt_large : ∀ τ : ℝ, 16 * T < |τ| →
        ‖W_T τ‖ ≤ (2 * Real.pi * h)⁻¹ * (4 * T * M_dw * (C_ibp * (h / (|τ| / 2)) ^ m)) := fun τ hτ => by
      rw [hWT_fub τ, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hinner : ∀ t : ℝ, ‖χ_T t * Complex.exp (Complex.I * ((t * E / h : ℝ) : ℂ)) *
            ∫ k : ℝ, Complex.exp (-Complex.I * (((τ * k + t * k ^ 2) / h : ℝ) : ℂ)) * ((eCut k : ℝ) : ℂ)‖ ≤
          (Icc (-(2 * T)) (2 * T)).indicator (fun _ => M_dw * (C_ibp * (h / (|τ| / 2)) ^ m)) t := fun t => by
        by_cases ht : T / 2 ≤ |t| ∧ |t| ≤ 2 * T
        · rw [indicator_of_mem (abs_le.mp ht.2), norm_mul, norm_mul,
            show Complex.I * ((t * E / h : ℝ) : ℂ) = ((t * E / h : ℝ) : ℂ) * Complex.I by ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          have hlow_k : ∀ k ∈ tsupport (fun r => (eCut r : ℂ)), |τ| / 2 ≤ |τ + 2 * t * k| := fun k hk => by
            have hk_e : k ∈ tsupport eCut := tsupport_comp_subset Complex.ofReal_zero eCut hk
            have hk_hi := (heCut_supp hk_e).2
            have h2tk : |2 * t * k| ≤ 8 * T := by
              rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
              nlinarith [ht.2, hk_hi, abs_nonneg t, abs_nonneg k]
            have htri := abs_sub_abs_le_abs_sub τ (-(2 * t * k))
            rw [sub_neg_eq_add, abs_neg] at htri
            linarith
          have hibp := hCibp hh (by linarith : 0 < |τ| / 2)
            (by rw [abs_mul, abs_of_pos zero_lt_two]; linarith [ht.2]) hlow_k
          exact mul_le_mul (hχT_bd t) hibp (norm_nonneg _) hMdw_pos.le
        · have h0 : χ_T t = 0 := by
            by_cases h1 : |t| < T / 2
            · exact hχT_zero t (Or.inl h1)
            · have h2 : 2 * T < |t| := by push Not at ht h1; exact ht h1
              exact hχT_zero t (Or.inr h2)
          rw [h0, zero_mul, zero_mul, norm_zero]
          exact indicator_nonneg (fun _ _ => by positivity) _
      have hdom : Integrable ((Icc (-(2 * T)) (2 * T)).indicator fun _ => M_dw * (C_ibp * (h / (|τ| / 2)) ^ m)) volume :=
        (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
      have hi_t : Integrable (fun t => ‖χ_T t * Complex.exp (Complex.I * ((t * E / h : ℝ) : ℂ)) *
          ∫ k : ℝ, Complex.exp (-Complex.I * (((τ * k + t * k ^ 2) / h : ℝ) : ℂ)) * ((eCut k : ℝ) : ℂ)‖) volume :=
        hdom.mono' (by
          have hc_k : Continuous fun t : ℝ => ∫ k : ℝ, Complex.exp (-Complex.I * (((τ * k + t * k ^ 2) / h : ℝ) : ℂ)) * ((eCut k : ℝ) : ℂ) := by
            refine continuous_iff_continuousAt.mpr fun t₀ => continuousAt_of_dominated
              (bound := fun k => ‖(eCut k : ℂ)‖)
              (Eventually.of_forall fun t =>
                ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
                  (((continuous_const.mul continuous_id).add (continuous_const.mul (continuous_id.pow 2))).div_const h)))).mul
                  heCutC_cd.continuous).aestronglyMeasurable)
              (Eventually.of_forall fun t => Eventually.of_forall fun k => by
                rw [norm_mul, show -Complex.I * (((τ * k + t * k ^ 2) / h : ℝ) : ℂ) =
                  ((-((τ * k + t * k ^ 2) / h) : ℝ) : ℂ) * Complex.I by push_cast; ring,
                  Complex.norm_exp_ofReal_mul_I, one_mul])
              (heCutC_cd.continuous.integrable_of_hasCompactSupport heCutC_cs).norm
              (Eventually.of_forall fun k =>
                ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
                  (((continuous_const.add (continuous_id.mul continuous_const)).div_const h))))).mul continuous_const).continuousAt)
          exact ((hχT_cont.mul (by fun_prop)).mul hc_k).norm.aestronglyMeasurable)
          (Eventually.of_forall fun t => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hinner t)
      calc _ ≤ ∫ t : ℝ, ‖_‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t : ℝ, (Icc (-(2 * T)) (2 * T)).indicator (fun _ => M_dw * (C_ibp * (h / (|τ| / 2)) ^ m)) t :=
            integral_mono hi_t hdom hinner
        _ = 4 * T * M_dw * (C_ibp * (h / (|τ| / 2)) ^ m) := by
            rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]; ring
    -- Integrate both tail pieces!
    have hpow_gain : (h / T) ^ (m - 1) ≤ h ^ M := by
      have h1 : h / T ≤ h ^ ε := by
        rw [div_le_iff₀ hT_pos]
        calc h = h ^ (1 : ℝ) := (Real.rpow_one h).symm
          _ = h ^ ε * h ^ (1 - ε) := by rw [← Real.rpow_add hh]; congr 1; ring
          _ ≤ h ^ ε * T := mul_le_mul_of_nonneg_left hT_lo (by positivity)
      have h2 := pow_le_pow_left₀ (by positivity) h1 (m - 1)
      rw [← Real.rpow_natCast (h ^ ε) (m - 1), ← Real.rpow_mul hh.le] at h2
      have h3 : h ^ (ε * ((m - 1 : ℕ) : ℝ)) ≤ h ^ M := by
        rw [← Real.rpow_natCast h M]
        exact Real.rpow_le_rpow_of_exponent_ge hh hh1 (by push_cast at hm1_eps ⊢; linarith)
      exact h2.trans h3
    let S1 : Set ℝ := {τ : ℝ | |τ| < T / 4}
    let S2 : Set ℝ := {τ : ℝ | 16 * T < |τ|}
    have hS1_meas : MeasurableSet S1 := (isOpen_lt continuous_abs continuous_const).measurableSet
    have hS2_meas : MeasurableSet S2 := (isOpen_lt continuous_const continuous_abs).measurableSet
    have hI1 : (∫ τ in S1, ‖W_T τ‖) ≤ (2 * Real.pi)⁻¹ * (4 * M_dw * C_ibp) * (2 * s₀) * ((4 : ℝ) ^ m * (1 / 2)) * h ^ M := by
      have hS1_sub : S1 ⊆ Icc (-(T / 4)) (T / 4) := fun τ hτ => abs_le.mp hτ.le
      have hvol1 : volume.real S1 ≤ T / 2 := by
        calc volume.real S1 ≤ volume.real (Icc (-(T / 4)) (T / 4)) := measureReal_mono hS1_sub
          _ = T / 2 := by rw [Real.volume_real_Icc_of_le (by linarith)]; ring
      have hconst1 : IntegrableOn (fun _ : ℝ => (2 * Real.pi * h)⁻¹ * (4 * T * M_dw * (C_ibp * (h / (T / 4)) ^ m))) S1 volume :=
        integrableOn_const (hs := (measure_mono hS1_sub |>.trans_lt measure_Icc_lt_top).ne)
      calc (∫ τ in S1, ‖W_T τ‖)
          ≤ ∫ _τ in S1, (2 * Real.pi * h)⁻¹ * (4 * T * M_dw * (C_ibp * (h / (T / 4)) ^ m)) :=
            setIntegral_mono_on hWT_int.norm.integrableOn hconst1 hS1_meas fun τ hτ => hpt_small τ hτ
        _ = volume.real S1 * ((2 * Real.pi * h)⁻¹ * (4 * T * M_dw * (C_ibp * (h / (T / 4)) ^ m))) := by
            rw [setIntegral_const, smul_eq_mul]
        _ ≤ (T / 2) * ((2 * Real.pi * h)⁻¹ * (4 * T * M_dw * (C_ibp * (h / (T / 4)) ^ m))) :=
            mul_le_mul_of_nonneg_right hvol1 (by positivity)
        _ = (2 * Real.pi)⁻¹ * (4 * M_dw * C_ibp) * T * ((4 : ℝ) ^ m * (1 / 2)) * (h / T) ^ (m - 1) := by
            have h4 : h / (T / 4) = 4 * (h / T) := by ring
            rw [h4, mul_pow, show (h / T) ^ m = (h / T) ^ (m - 1) * (h / T) by
              rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
            field_simp [hh.ne', hT_pos.ne']
        _ ≤ (2 * Real.pi)⁻¹ * (4 * M_dw * C_ibp) * (2 * s₀) * ((4 : ℝ) ^ m * (1 / 2)) * h ^ M := by
            have hfac : (2 * Real.pi)⁻¹ * (4 * M_dw * C_ibp) * T * ((4 : ℝ) ^ m * (1 / 2)) ≤
                (2 * Real.pi)⁻¹ * (4 * M_dw * C_ibp) * (2 * s₀) * ((4 : ℝ) ^ m * (1 / 2)) := by
              have hnn : 0 ≤ (2 * Real.pi)⁻¹ * (4 * M_dw * C_ibp) := by positivity
              have hnn2 : 0 ≤ (4 : ℝ) ^ m * (1 / 2) := by positivity
              nlinarith [mul_le_mul_of_nonneg_left hT_hi hnn]
            exact mul_le_mul hfac hpow_gain (by positivity) (by positivity)
    have hI2 : (∫ τ in S2, ‖W_T τ‖) ≤ (2 * Real.pi)⁻¹ * (4 * M_dw * C_ibp) * (2 * s₀) * ((2 : ℝ) ^ m * 2) * h ^ M := by
      have hpow_int_pos : IntegrableOn (fun τ : ℝ => τ ^ (-(m : ℝ))) (Ioi (16 * T)) volume :=
        integrableOn_Ioi_rpow_of_lt (by linarith [show (2 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm_ge2]) (by positivity)
      have hval_pos : (∫ τ in Ioi (16 * T), τ ^ (-(m : ℝ))) = (16 * T) ^ (-(m : ℝ) + 1) / ((m : ℝ) - 1) := by
        rw [integral_Ioi_rpow_of_lt (by linarith [show (2 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm_ge2]) (by positivity)]
        have hm1_ne : (m : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm_ge2]
        have hneg_m : (-(m : ℝ) + 1) = -((m : ℝ) - 1) := by ring
        rw [hneg_m]; field_simp [hm1_ne]
      have hS2_eq : S2 = Iio (-(16 * T)) ∪ Ioi (16 * T) := by
        ext τ; simp only [S2, mem_ofPred_eq, mem_union, mem_Iio, mem_Ioi, lt_abs]
        constructor <;> intro h <;> rcases h with h | h
        · exact Or.inr h
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
        · exact Or.inl h
      have hdisj : Disjoint (Iio (-(16 * T))) (Ioi (16 * T)) :=
        Set.disjoint_left.mpr fun τ h1 h2 => by simp only [mem_Iio, mem_Ioi] at h1 h2; linarith
      have hmp_neg := Measure.measurePreserving_neg (volume : Measure ℝ)
      have hpre_neg : Neg.neg ⁻¹' Ioi (16 * T) = Iio (-(16 * T)) := by ext τ; simp [lt_neg]
      have hneg_eq : (∫ τ in Iio (-(16 * T)), (|τ|⁻¹) ^ m) = ∫ τ in Ioi (16 * T), (|τ|⁻¹) ^ m := by
        rw [← hpre_neg]
        have hcomp := hmp_neg.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
          (fun τ : ℝ => (|τ|⁻¹) ^ m) (Ioi (16 * T))
        simpa [MeasurableEquiv.neg_apply, abs_neg] using hcomp
      have hi_pos : IntegrableOn (fun τ : ℝ => (|τ|⁻¹) ^ m) (Ioi (16 * T)) volume := by
        refine hpow_int_pos.congr_fun (fun τ hτ => ?_) measurableSet_Ioi
        dsimp only
        rw [abs_of_pos (lt_trans (by positivity) hτ), Real.rpow_neg (lt_trans (by positivity) hτ).le,
          Real.rpow_natCast, inv_pow]
      have hi_neg : IntegrableOn (fun τ : ℝ => (|τ|⁻¹) ^ m) (Iio (-(16 * T))) volume := by
        have hcomp : IntegrableOn ((fun τ : ℝ => (|τ|⁻¹) ^ m) ∘ Neg.neg) (Neg.neg ⁻¹' Ioi (16 * T)) volume :=
          (hmp_neg.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hi_pos
        rw [hpre_neg] at hcomp
        exact hcomp.congr_fun (fun τ _ => by simp [abs_neg]) measurableSet_Iio
      have hsum_inv : (∫ τ in S2, (|τ|⁻¹) ^ m) ≤ 2 * (T⁻¹) ^ (m - 1) := by
        rw [hS2_eq, setIntegral_union hdisj measurableSet_Ioi hi_neg hi_pos, hneg_eq, ← two_mul]
        have heq_pos : (∫ τ in Ioi (16 * T), (|τ|⁻¹) ^ m) = ∫ τ in Ioi (16 * T), τ ^ (-(m : ℝ)) :=
          setIntegral_congr_fun measurableSet_Ioi fun τ hτ => by
            rw [abs_of_pos (lt_trans (by positivity) hτ), Real.rpow_neg (lt_trans (by positivity) hτ).le,
              Real.rpow_natCast, inv_pow]
        rw [heq_pos, hval_pos]
        have hm1_ge1 : (1 : ℝ) ≤ (m : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
          linarith
        have hdiv_le : (16 * T) ^ (-(m : ℝ) + 1) / ((m : ℝ) - 1) ≤ (T⁻¹) ^ (m - 1) := by
          have hexp : -(m : ℝ) + 1 = -(((m - 1 : ℕ) : ℝ)) := by
            rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; ring
          rw [hexp, Real.rpow_neg (by positivity), Real.rpow_natCast, ← inv_pow]
          have h1 : ((16 * T)⁻¹) ^ (m - 1) ≤ (T⁻¹) ^ (m - 1) :=
            pow_le_pow_left₀ (by positivity) ((inv_le_inv₀ (by positivity) hT_pos).mpr (by linarith)) _
          exact (div_le_self (by positivity) hm1_ge1).trans h1
        linarith
      have hi_S2 : IntegrableOn (fun τ : ℝ => (2 * Real.pi * h)⁻¹ * (4 * T * M_dw * (C_ibp * (2 * h) ^ m)) * (|τ|⁻¹) ^ m) S2 volume := by
        rw [hS2_eq]
        exact (hi_neg.union hi_pos).const_mul _
      calc (∫ τ in S2, ‖W_T τ‖)
          ≤ ∫ τ in S2, (2 * Real.pi * h)⁻¹ * (4 * T * M_dw * (C_ibp * (2 * h) ^ m)) * (|τ|⁻¹) ^ m := by
            refine setIntegral_mono_on hWT_int.norm.integrableOn hi_S2 hS2_meas fun τ hτ => ?_
            refine (hpt_large τ hτ).trans_eq ?_
            rw [div_div_eq_mul_div, mul_comm h 2, div_eq_mul_inv, mul_pow]; ring
        _ = (2 * Real.pi * h)⁻¹ * (4 * T * M_dw * (C_ibp * (2 * h) ^ m)) * ∫ τ in S2, (|τ|⁻¹) ^ m :=
            integral_const_mul _ _
        _ ≤ (2 * Real.pi * h)⁻¹ * (4 * T * M_dw * (C_ibp * (2 * h) ^ m)) * (2 * (T⁻¹) ^ (m - 1)) :=
            mul_le_mul_of_nonneg_left hsum_inv (by positivity)
        _ = (2 * Real.pi)⁻¹ * (4 * M_dw * C_ibp) * T * ((2 : ℝ) ^ m * 2) * (h / T) ^ (m - 1) := by
            rw [mul_pow, show h ^ m = h ^ (m - 1) * h by rw [← pow_succ, Nat.sub_add_cancel (by omega)],
              div_eq_mul_inv, mul_pow]
            field_simp [hh.ne', hT_pos.ne']
        _ ≤ (2 * Real.pi)⁻¹ * (4 * M_dw * C_ibp) * (2 * s₀) * ((2 : ℝ) ^ m * 2) * h ^ M := by
            have hfac : (2 * Real.pi)⁻¹ * (4 * M_dw * C_ibp) * T * ((2 : ℝ) ^ m * 2) ≤
                (2 * Real.pi)⁻¹ * (4 * M_dw * C_ibp) * (2 * s₀) * ((2 : ℝ) ^ m * 2) := by
              have hnn : 0 ≤ (2 * Real.pi)⁻¹ * (4 * M_dw * C_ibp) := by positivity
              have hnn2 : 0 ≤ (2 : ℝ) ^ m * 2 := by positivity
              nlinarith [mul_le_mul_of_nonneg_left hT_hi hnn]
            exact mul_le_mul hfac hpow_gain (by positivity) (by positivity)
    have hdisj12 : Disjoint S1 S2 := Set.disjoint_left.mpr fun τ h1 h2 => by
      simp only [S1, S2, mem_ofPred_eq] at h1 h2; linarith
    have hunion : {τ : ℝ | |τ| < T / 4 ∨ 16 * T < |τ|} = S1 ∪ S2 := rfl
    rw [hunion, setIntegral_union hdisj12 hS2_meas hWT_int.norm.integrableOn hWT_int.norm.integrableOn]
    have hsum12 := add_le_add hI1 hI2
    refine hsum12.trans ?_
    have heq : (2 * Real.pi)⁻¹ * (4 * M_dw * C_ibp) * (2 * s₀) * ((4 : ℝ) ^ m * (1 / 2)) * h ^ M +
        (2 * Real.pi)⁻¹ * (4 * M_dw * C_ibp) * (2 * s₀) * ((2 : ℝ) ^ m * 2) * h ^ M = C_tail * h ^ M := by
      dsimp only [C_tail]; ring
    rw [heq]
    have hCkept_nn : 0 ≤ C_kept := by dsimp only [C_kept]; positivity
    nlinarith [pow_nonneg hh.le M]
  · -- Kept-window crude L¹ bound: ∫_{T/4 ≤ |τ| ≤ 16 T} ‖W_T τ‖ dτ ≤ C * h⁻¹!
    have hpt_crude : ∀ τ : ℝ, ‖W_T τ‖ ≤ (2 * Real.pi * h)⁻¹ * (4 * T * M_dw * (4 * B_e)) := fun τ => by
      rw [hWT_fub τ, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hk_bd : ∀ t : ℝ, ‖∫ k : ℝ, Complex.exp (-Complex.I * (((τ * k + t * k ^ 2) / h : ℝ) : ℂ)) * ((eCut k : ℝ) : ℂ)‖ ≤ 4 * B_e := fun t => by
        have hdom_k : Integrable ((Icc (-2 : ℝ) 2).indicator fun _ => B_e) volume :=
          (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
        have hpt_k : ∀ k : ℝ, ‖Complex.exp (-Complex.I * (((τ * k + t * k ^ 2) / h : ℝ) : ℂ)) * ((eCut k : ℝ) : ℂ)‖ ≤
            (Icc (-2 : ℝ) 2).indicator (fun _ => B_e) k := fun k => by
          rw [norm_mul, show -Complex.I * (((τ * k + t * k ^ 2) / h : ℝ) : ℂ) =
            ((-((τ * k + t * k ^ 2) / h) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          by_cases hk : k ∈ Icc (-2 : ℝ) 2
          · rw [indicator_of_mem hk]; exact heCut_le k
          · rw [indicator_of_notMem hk]
            have hnot : k ∉ tsupport eCut := fun hm => hk (abs_le.mp (heCut_supp hm).2)
            rw [image_eq_zero_of_notMem_tsupport hnot, abs_zero]
        have hi_k : Integrable (fun k => ‖Complex.exp (-Complex.I * (((τ * k + t * k ^ 2) / h : ℝ) : ℂ)) * ((eCut k : ℝ) : ℂ)‖) volume :=
          hdom_k.mono'
            (((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
              (((continuous_const.mul continuous_id).add (continuous_const.mul (continuous_id.pow 2))).div_const h)))).mul
              heCutC_cd.continuous).norm.aestronglyMeasurable)
            (Eventually.of_forall fun k => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt_k k)
        calc _ ≤ ∫ k : ℝ, ‖_‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ k : ℝ, (Icc (-2 : ℝ) 2).indicator (fun _ => B_e) k := integral_mono hi_k hdom_k hpt_k
          _ = 4 * B_e := by
              rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul]; ring
      have hdom_t : Integrable ((Icc (-(2 * T)) (2 * T)).indicator fun _ => M_dw * (4 * B_e)) volume :=
        (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
      have hpt_t : ∀ t : ℝ, ‖χ_T t * Complex.exp (Complex.I * ((t * E / h : ℝ) : ℂ)) *
            ∫ k : ℝ, Complex.exp (-Complex.I * (((τ * k + t * k ^ 2) / h : ℝ) : ℂ)) * ((eCut k : ℝ) : ℂ)‖ ≤
          (Icc (-(2 * T)) (2 * T)).indicator (fun _ => M_dw * (4 * B_e)) t := fun t => by
        by_cases ht : t ∈ Icc (-(2 * T)) (2 * T)
        · rw [indicator_of_mem ht, norm_mul, norm_mul,
            show Complex.I * ((t * E / h : ℝ) : ℂ) = ((t * E / h : ℝ) : ℂ) * Complex.I by ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          exact mul_le_mul (hχT_bd t) (hk_bd t) (norm_nonneg _) hMdw_pos.le
        · rw [indicator_of_notMem ht]
          have hgt : 2 * T < |t| := by
            rw [mem_Icc, not_and_or, not_le, not_le] at ht
            rcases ht with h1 | h2
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
          rw [hχT_zero t (Or.inr hgt), zero_mul, zero_mul, norm_zero]
      have hi_t : Integrable (fun t => ‖χ_T t * Complex.exp (Complex.I * ((t * E / h : ℝ) : ℂ)) *
          ∫ k : ℝ, Complex.exp (-Complex.I * (((τ * k + t * k ^ 2) / h : ℝ) : ℂ)) * ((eCut k : ℝ) : ℂ)‖) volume :=
        hdom_t.mono' (by
          have hc_k : Continuous fun t : ℝ => ∫ k : ℝ, Complex.exp (-Complex.I * (((τ * k + t * k ^ 2) / h : ℝ) : ℂ)) * ((eCut k : ℝ) : ℂ) := by
            refine continuous_iff_continuousAt.mpr fun t₀ => continuousAt_of_dominated
              (bound := fun k => ‖(eCut k : ℂ)‖)
              (Eventually.of_forall fun t =>
                ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
                  (((continuous_const.mul continuous_id).add (continuous_const.mul (continuous_id.pow 2))).div_const h)))).mul
                  heCutC_cd.continuous).aestronglyMeasurable)
              (Eventually.of_forall fun t => Eventually.of_forall fun k => by
                rw [norm_mul, show -Complex.I * (((τ * k + t * k ^ 2) / h : ℝ) : ℂ) =
                  ((-((τ * k + t * k ^ 2) / h) : ℝ) : ℂ) * Complex.I by push_cast; ring,
                  Complex.norm_exp_ofReal_mul_I, one_mul])
              (heCutC_cd.continuous.integrable_of_hasCompactSupport heCutC_cs).norm
              (Eventually.of_forall fun k =>
                ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
                  (((continuous_const.add (continuous_id.mul continuous_const)).div_const h))))).mul continuous_const).continuousAt)
          exact ((hχT_cont.mul (by fun_prop)).mul hc_k).norm.aestronglyMeasurable)
          (Eventually.of_forall fun t => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt_t t)
      calc _ ≤ ∫ t : ℝ, ‖_‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t : ℝ, (Icc (-(2 * T)) (2 * T)).indicator (fun _ => M_dw * (4 * B_e)) t := integral_mono hi_t hdom_t hpt_t
        _ = 4 * T * M_dw * (4 * B_e) := by
            rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]; ring
    let K : Set ℝ := {τ : ℝ | T / 4 ≤ |τ| ∧ |τ| ≤ 16 * T}
    have hK_meas : MeasurableSet K :=
      (isClosed_le continuous_const continuous_abs).measurableSet.inter
        (isClosed_le continuous_abs continuous_const).measurableSet
    have hK_sub : K ⊆ Icc (-(16 * T)) (16 * T) := fun τ hτ => abs_le.mp hτ.2
    have hvolK : volume.real K ≤ 32 * T := by
      calc volume.real K ≤ volume.real (Icc (-(16 * T)) (16 * T)) := measureReal_mono hK_sub
        _ = 32 * T := by rw [Real.volume_real_Icc_of_le (by linarith)]; ring
    have hconstK : IntegrableOn (fun _ : ℝ => (2 * Real.pi * h)⁻¹ * (4 * T * M_dw * (4 * B_e))) K volume :=
      integrableOn_const (hs := (measure_mono hK_sub |>.trans_lt measure_Icc_lt_top).ne)
    calc (∫ τ in K, ‖W_T τ‖)
        ≤ ∫ _τ in K, (2 * Real.pi * h)⁻¹ * (4 * T * M_dw * (4 * B_e)) :=
          setIntegral_mono_on hWT_int.norm.integrableOn hconstK hK_meas fun τ _ => hpt_crude τ
      _ = volume.real K * ((2 * Real.pi * h)⁻¹ * (4 * T * M_dw * (4 * B_e))) := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ (32 * T) * ((2 * Real.pi * h)⁻¹ * (4 * T * M_dw * (4 * B_e))) :=
          mul_le_mul_of_nonneg_right hvolK (by positivity)
      _ = (2 * Real.pi)⁻¹ * (4 * M_dw * (4 * B_e)) * T * (32 * T) * h⁻¹ := by
          rw [mul_inv]; ring
      _ ≤ C_kept * h⁻¹ := by
          have hT2 : T * (32 * T) ≤ (2 * s₀) * (32 * (2 * s₀)) :=
            mul_le_mul hT_hi (by linarith) (by positivity) (by positivity)
          have hfac : (2 * Real.pi)⁻¹ * (4 * M_dw * (4 * B_e)) * (T * (32 * T)) ≤ C_kept := by
            dsimp only [C_kept]
            have h1 := mul_le_mul_of_nonneg_left hT2 (by positivity : 0 ≤ (2 * Real.pi)⁻¹ * (4 * M_dw * (4 * B_e)))
            linarith
          have h2 : (2 * Real.pi)⁻¹ * (4 * M_dw * (4 * B_e)) * T * (32 * T) * h⁻¹ =
              ((2 * Real.pi)⁻¹ * (4 * M_dw * (4 * B_e)) * (T * (32 * T))) * h⁻¹ := by ring
          rw [h2]; exact mul_le_mul_of_nonneg_right hfac (by positivity)
      _ ≤ (C_tail + C_kept + 1) * h⁻¹ := by
          have hCtail_nn : 0 ≤ C_tail := by dsimp only [C_tail]; positivity
          nlinarith [inv_nonneg.mpr hh.le]

/-! ## Section 3: Non-Stationary Orthogonality Decay for Reflected Wavepackets (`packet_reflected_ortho_decay`) -/

/-- Uniform sup bound on `freeEvol τ F Z` independent of BOTH `τ : ℝ` AND `Z : V d`! -/
theorem norm_freeEvol_le_integral_fourier (τ : ℝ) (F : 𝓢(V d, ℂ)) (Z : V d) :
    ‖freeEvol τ F Z‖ ≤ ∫ ξ : V d, ‖(𝓕 F) ξ‖ := by
  rw [freeEvol_apply, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, norm_mul,
    Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [SchwartzMap.smulLeftCLM_apply_apply (freePhase_hasTemperateGrowth τ), smul_eq_mul, norm_mul]
  unfold freePhase
  rw [mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Exact 1D integration by parts on `ℝ` for rapidly decaying smooth functions (`φ(t) → 0` at `±∞`, `φ, deriv φ ∈ L¹`). -/
theorem ibp_1d_exp_decay_one {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hi0 : Integrable φ volume) (hi1 : Integrable (deriv φ) volume)
    (hlim_pos : Tendsto φ atTop (𝓝 0)) (hlim_neg : Tendsto φ atBot (𝓝 0))
    {freq : ℝ} (hω : freq ≠ 0) :
    (∫ t : ℝ, Complex.exp (Complex.I * ((t * freq : ℝ) : ℂ)) * φ t) =
      (Complex.I / (freq : ℂ)) * ∫ t : ℝ, Complex.exp (Complex.I * ((t * freq : ℝ) : ℂ)) * deriv φ t := by
  have hprod_d : ∀ t : ℝ, HasDerivAt
      (fun r : ℝ => Complex.exp (Complex.I * ((r * freq : ℝ) : ℂ)) * φ r)
      (Complex.I * (freq : ℂ) * (Complex.exp (Complex.I * ((t * freq : ℝ) : ℂ)) * φ t) +
        Complex.exp (Complex.I * ((t * freq : ℝ) : ℂ)) * deriv φ t) t := fun t => by
    have hd1 : HasDerivAt (fun r : ℝ => Complex.exp (Complex.I * ((r * freq : ℝ) : ℂ)))
        (Complex.exp (Complex.I * ((t * freq : ℝ) : ℂ)) * (Complex.I * (freq : ℂ))) t := by
      have hl : HasDerivAt (fun r : ℝ => Complex.I * ((r * freq : ℝ) : ℂ)) (Complex.I * (freq : ℂ)) t := by
        simpa [Complex.ofReal_mul] using (((hasDerivAt_id t).mul_const freq).ofReal_comp).const_mul Complex.I
      exact hl.cexp
    have hd2 : HasDerivAt φ (deriv φ t) t := (hφ.differentiable (by simp) t).hasDerivAt
    refine (hd1.mul hd2).congr_deriv ?_; ring
  have hφ_cd1 : ContDiff ℝ ∞ (deriv φ) := by
    have heq : deriv φ = fun x => fderiv ℝ φ x 1 := funext fun _ => rfl
    rw [heq]; exact (hφ.fderiv_right (by simp)).clm_apply contDiff_const
  have hc1 : Continuous (fun t : ℝ => Complex.I * (freq : ℂ) * (Complex.exp (Complex.I * ((t * freq : ℝ) : ℂ)) * φ t)) := by
    have := hφ.continuous; fun_prop
  have hc2 : Continuous (fun t : ℝ => Complex.exp (Complex.I * ((t * freq : ℝ) : ℂ)) * deriv φ t) := by
    have := hφ_cd1.continuous; fun_prop
  have hI0 : Integrable (fun t : ℝ => Complex.exp (Complex.I * ((t * freq : ℝ) : ℂ)) * φ t) volume :=
    hi0.norm.mono' (by have := hφ.continuous; fun_prop) (Eventually.of_forall fun t => by
      rw [norm_mul, show Complex.I * ((t * freq : ℝ) : ℂ) = ((t * freq : ℝ) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, one_mul])
  have hI1 : Integrable (fun t : ℝ => Complex.exp (Complex.I * ((t * freq : ℝ) : ℂ)) * deriv φ t) volume :=
    hi1.norm.mono' (by have := hφ_cd1.continuous; fun_prop) (Eventually.of_forall fun t => by
      rw [norm_mul, show Complex.I * ((t * freq : ℝ) : ℂ) = ((t * freq : ℝ) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, one_mul])
  have hR_eq : ∀ R : ℝ,
      (Complex.I * (freq : ℂ)) * (∫ t in (-R)..R, Complex.exp (Complex.I * ((t * freq : ℝ) : ℂ)) * φ t) +
        (∫ t in (-R)..R, Complex.exp (Complex.I * ((t * freq : ℝ) : ℂ)) * deriv φ t) =
      Complex.exp (Complex.I * ((R * freq : ℝ) : ℂ)) * φ R -
        Complex.exp (Complex.I * (((-R) * freq : ℝ) : ℂ)) * φ (-R) := fun R => by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -R) (b := R)
      (fun t _ => hprod_d t) ((hc1.add hc2).intervalIntegrable _ _)
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul] at hftc
    exact hftc
  have hlim_L : Tendsto (fun R : ℝ =>
      (Complex.I * (freq : ℂ)) * (∫ t in (-R)..R, Complex.exp (Complex.I * ((t * freq : ℝ) : ℂ)) * φ t) +
        (∫ t in (-R)..R, Complex.exp (Complex.I * ((t * freq : ℝ) : ℂ)) * deriv φ t))
      atTop (𝓝 ((Complex.I * (freq : ℂ)) * (∫ t : ℝ, Complex.exp (Complex.I * ((t * freq : ℝ) : ℂ)) * φ t) +
        (∫ t : ℝ, Complex.exp (Complex.I * ((t * freq : ℝ) : ℂ)) * deriv φ t))) := by
    have ht0 := MeasureTheory.intervalIntegral_tendsto_integral hI0 tendsto_neg_atTop_atBot tendsto_id
    have ht1 := MeasureTheory.intervalIntegral_tendsto_integral hI1 tendsto_neg_atTop_atBot tendsto_id
    exact (ht0.const_mul _).add ht1
  have hlim_R : Tendsto (fun R : ℝ =>
      Complex.exp (Complex.I * ((R * freq : ℝ) : ℂ)) * φ R -
        Complex.exp (Complex.I * (((-R) * freq : ℝ) : ℂ)) * φ (-R)) atTop (𝓝 0) := by
    have ha : Tendsto (fun R : ℝ => Complex.exp (Complex.I * ((R * freq : ℝ) : ℂ)) * φ R) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h1 : (fun R : ℝ => ‖Complex.exp (Complex.I * ((R * freq : ℝ) : ℂ)) * φ R‖) = fun R => ‖φ R‖ := by
        ext R; rw [norm_mul, show Complex.I * ((R * freq : ℝ) : ℂ) = ((R * freq : ℝ) : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, one_mul]
      rw [h1]; exact tendsto_zero_iff_norm_tendsto_zero.mp hlim_pos
    have hb : Tendsto (fun R : ℝ => Complex.exp (Complex.I * (((-R) * freq : ℝ) : ℂ)) * φ (-R)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h1 : (fun R : ℝ => ‖Complex.exp (Complex.I * (((-R) * freq : ℝ) : ℂ)) * φ (-R)‖) = fun R => ‖φ (-R)‖ := by
        ext R; rw [norm_mul, show Complex.I * (((-R) * freq : ℝ) : ℂ) = (((-R) * freq : ℝ) : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, one_mul]
      rw [h1]; exact tendsto_zero_iff_norm_tendsto_zero.mp (hlim_neg.comp tendsto_neg_atTop_atBot)
    simpa using ha.sub hb
  have hzero : (Complex.I * (freq : ℂ)) * (∫ t : ℝ, Complex.exp (Complex.I * ((t * freq : ℝ) : ℂ)) * φ t) +
      (∫ t : ℝ, Complex.exp (Complex.I * ((t * freq : ℝ) : ℂ)) * deriv φ t) = 0 :=
    tendsto_nhds_unique (hlim_L.congr hR_eq) hlim_R
  have hωC : (freq : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hmul : (Complex.I / (freq : ℂ)) * (Complex.I * (freq : ℂ)) = -1 := by
    field_simp [hωC]; linear_combination hI2
  have h1 := congrArg ((Complex.I / (freq : ℂ)) * ·) hzero
  rw [mul_add, ← mul_assoc, hmul, neg_one_mul, mul_zero] at h1
  linear_combination -h1

/-- **Non-Stationary Reflected Wavepacket Orthogonality Decay (`O(h^{m/2})`)**:
For ANY Schwartz profile `F`, ANY smooth `ψ` with globally bounded derivatives of all orders,
ANY momentum separation `α > 0`, and ANY `m : ℕ`:
`‖∫_y conj(packet h x p y) * ψ y * freeWave h x_r p_r t₀ F t y dy‖ ≤ C * (√h)^m`
uniformly for ALL `0 < h ≤ 1`, ALL `x, x_r, p, p_r` with `α ≤ ‖p_r - p‖`, and ALL `t, t₀ : ℝ`! -/
theorem packet_reflected_ortho_decay (F : 𝓢(V (n + 1), ℂ)) {ψ : Func (n + 1)} (hψ : ContDiff ℝ ∞ ψ)
    (hψ_bd : ∀ k : ℕ, ∃ M ≥ 0, ∀ y : V (n + 1), ‖iteratedFDeriv ℝ k ψ y‖ ≤ M)
    {α : ℝ} (hα : 0 < α) (m : ℕ) :
    ∃ C > 0, ∀ {h : ℝ}, 0 < h → h ≤ 1 →
      ∀ (x x_r p p_r : V (n + 1)), α ≤ ‖p_r - p‖ → ∀ (t t₀ : ℝ),
        ‖∫ y : V (n + 1), conj (packet h x p y) * ψ y * freeWave h x_r p_r t₀ F t y‖ ≤
          C * (Real.sqrt h) ^ m := by
  -- Bounds for derivatives of gaussSchwartz, ψ, and freeEvol (t - t₀) F along any coordinate axis i!
  have hG_bd : ∀ k : ℕ, ∃ C_k ≥ 0, ∀ (i : Fin (n + 1)) (z : V (n + 1)),
      ‖iteratedDeriv k (fun s : ℝ => gauss (z + s • axis i)) 0‖ ≤ C_k * (1 + ‖z‖) ^ (-(n + 3 : ℤ)) := fun k => by
    obtain ⟨B0, hB0⟩ := (gaussSchwartz (d := n + 1)).decay' 0 k
    obtain ⟨B1, hB1⟩ := (gaussSchwartz (d := n + 1)).decay' (n + 3) k
    refine ⟨(2 : ℝ) ^ (n + 3) * (max B0 0 + max B1 0) + 1, by positivity, fun i z => ?_⟩
    have hline : ‖iteratedDeriv k (fun s : ℝ => (gauss (z + s • axis i) : ℂ)) 0‖ ≤
        ‖iteratedFDeriv ℝ k (gaussSchwartz (d := n + 1) : V (n + 1) → ℂ) z‖ := by
      have haff : (fun s : ℝ => (gauss (z + s • axis i) : ℂ)) =
          (gaussSchwartz (d := n + 1) : V (n + 1) → ℂ) ∘ fun s : ℝ => z + s • axis i := by
        ext s; rfl
      rw [haff, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      have hlin : (fun s : ℝ => z + s • axis i) = (fun w => z + w) ∘ (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (axis i)) := by
        ext s; simp
      rw [hlin]
      have hcomp := ContinuousLinearMap.iteratedFDeriv_comp_right
        (f := fun w : V (n + 1) => (gaussSchwartz (d := n + 1) : V (n + 1) → ℂ) (z + w))
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (axis i))
        ((gaussSchwartz (d := n + 1)).smooth'.comp (contDiff_const.add contDiff_id)) (0 : ℝ) (i := k) (by simp)
      have hshift : iteratedFDeriv ℝ k (fun w : V (n + 1) => (gaussSchwartz (d := n + 1) : V (n + 1) → ℂ) (z + w)) 0 =
          iteratedFDeriv ℝ k (gaussSchwartz (d := n + 1) : V (n + 1) → ℂ) z := by
        simpa using iteratedFDeriv_comp_add_left k z (f := (gaussSchwartz (d := n + 1) : V (n + 1) → ℂ)) 0
      change ‖iteratedFDeriv ℝ k ((fun w : V (n + 1) => (gaussSchwartz (d := n + 1) : V (n + 1) → ℂ) (z + w)) ∘
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (axis i)) 0‖ ≤ _
      rw [hcomp, map_zero, hshift]
      have hclm_le : ‖ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (axis i)‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => ?_
        have hax : ‖axis i‖ = 1 := by
          rw [axis, PiLp.norm_single]; simp
        simp [ContinuousLinearMap.smulRight_apply, norm_smul, hax]
      have hprod_clm : (∏ _ : Fin k, ‖ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (axis i)‖) ≤ 1 := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact pow_le_one₀ (norm_nonneg _) hclm_le
      calc ‖(iteratedFDeriv ℝ k (gaussSchwartz (d := n + 1) : V (n + 1) → ℂ) z).compContinuousLinearMap
              fun _ => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (axis i)‖
          ≤ ‖iteratedFDeriv ℝ k (gaussSchwartz (d := n + 1) : V (n + 1) → ℂ) z‖ *
              ∏ _ : Fin k, ‖ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (axis i)‖ :=
            ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
        _ ≤ ‖iteratedFDeriv ℝ k (gaussSchwartz (d := n + 1) : V (n + 1) → ℂ) z‖ * 1 :=
            mul_le_mul_of_nonneg_left hprod_clm (norm_nonneg _)
        _ = _ := mul_one _
    have hreal : ‖iteratedDeriv k (fun s : ℝ => gauss (z + s • axis i)) 0‖ =
        ‖iteratedDeriv k (fun s : ℝ => (gauss (z + s • axis i) : ℂ)) 0‖ := by
      have hcd : ContDiff ℝ ∞ (fun s : ℝ => gauss (z + s • axis i)) :=
        gauss_contDiff.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
      rw [iteratedDeriv_ofReal_at k hcd.contDiffAt, Complex.norm_real]
    rw [hreal]
    have h1_pos : (0 : ℝ) < 1 + ‖z‖ := by positivity
    have hpow_le : (1 + ‖z‖) ^ (n + 3) ≤ (2 : ℝ) ^ (n + 3) * (1 + ‖z‖ ^ (n + 3)) := by
      rcases le_or_gt ‖z‖ 1 with hle | hgt
      · have h1 : (1 + ‖z‖) ^ (n + 3) ≤ (2 : ℝ) ^ (n + 3) :=
          pow_le_pow_left₀ (by positivity) (by linarith) _
        nlinarith [pow_nonneg (norm_nonneg z) (n + 3), pow_pos (zero_lt_two (α := ℝ)) (n + 3)]
      · have h1 : (1 + ‖z‖) ^ (n + 3) ≤ (2 * ‖z‖) ^ (n + 3) :=
          pow_le_pow_left₀ (by positivity) (by linarith) _
        rw [mul_pow] at h1
        nlinarith [pow_pos (zero_lt_two (α := ℝ)) (n + 3)]
    have hb0 : ‖iteratedFDeriv ℝ k (gaussSchwartz (d := n + 1) : V (n + 1) → ℂ) z‖ ≤ max B0 0 := by
      have h := hB0 z; simp only [pow_zero, one_mul] at h; exact h.trans (le_max_left _ _)
    have hb1 : ‖z‖ ^ (n + 3) * ‖iteratedFDeriv ℝ k (gaussSchwartz (d := n + 1) : V (n + 1) → ℂ) z‖ ≤ max B1 0 :=
      (hB1 z).trans (le_max_left _ _)
    have hprod_le : (1 + ‖z‖) ^ (n + 3) * ‖iteratedFDeriv ℝ k (gaussSchwartz (d := n + 1) : V (n + 1) → ℂ) z‖ ≤
        (2 : ℝ) ^ (n + 3) * (max B0 0 + max B1 0) := by
      calc (1 + ‖z‖) ^ (n + 3) * ‖iteratedFDeriv ℝ k (gaussSchwartz (d := n + 1) : V (n + 1) → ℂ) z‖
          ≤ ((2 : ℝ) ^ (n + 3) * (1 + ‖z‖ ^ (n + 3))) * ‖iteratedFDeriv ℝ k (gaussSchwartz (d := n + 1) : V (n + 1) → ℂ) z‖ :=
            mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)
        _ = (2 : ℝ) ^ (n + 3) * (‖iteratedFDeriv ℝ k (gaussSchwartz (d := n + 1) : V (n + 1) → ℂ) z‖ +
              ‖z‖ ^ (n + 3) * ‖iteratedFDeriv ℝ k (gaussSchwartz (d := n + 1) : V (n + 1) → ℂ) z‖) := by ring
        _ ≤ (2 : ℝ) ^ (n + 3) * (max B0 0 + max B1 0) :=
            mul_le_mul_of_nonneg_left (add_le_add hb0 hb1) (by positivity)
    rw [show (-(n + 3 : ℤ)) = -((n + 3 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
      ← div_eq_mul_inv, le_div_iff₀ (pow_pos h1_pos _)]
    calc ‖iteratedDeriv k (fun s : ℝ => (gauss (z + s • axis i) : ℂ)) 0‖ * (1 + ‖z‖) ^ (n + 3)
        ≤ ‖iteratedFDeriv ℝ k (gaussSchwartz (d := n + 1) : V (n + 1) → ℂ) z‖ * (1 + ‖z‖) ^ (n + 3) :=
          mul_le_mul_of_nonneg_right hline (by positivity)
      _ = (1 + ‖z‖) ^ (n + 3) * ‖iteratedFDeriv ℝ k (gaussSchwartz (d := n + 1) : V (n + 1) → ℂ) z‖ := mul_comm _ _
      _ ≤ (2 : ℝ) ^ (n + 3) * (max B0 0 + max B1 0) := hprod_le
      _ ≤ ((2 : ℝ) ^ (n + 3) * (max B0 0 + max B1 0) + 1) := by linarith
  -- Uniform derivative bound for ψ(x + √h • (z + s • axis i))!
  choose M_ψ hMψ_nn hMψ using fun k : Fin (m + 1) => hψ_bd k.1
  have hψ_line : ∀ (k : Fin (m + 1)) {h : ℝ}, 0 < h → h ≤ 1 →
      ∀ (i : Fin (n + 1)) (x z : V (n + 1)),
        ‖iteratedDeriv k.1 (fun s : ℝ => ψ (x + Real.sqrt h • (z + s • axis i))) 0‖ ≤ M_ψ k := by
    intro k h hh hh1 i x z
    let L : ℝ →L[ℝ] V (n + 1) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.sqrt h • axis i)
    have hrew : (fun s : ℝ => ψ (x + Real.sqrt h • (z + s • axis i))) =
        (fun w : V (n + 1) => ψ ((x + Real.sqrt h • z) + w)) ∘ L := by
      ext s; dsimp only [L]; simp [smul_add, smul_smul, add_assoc, mul_comm]
    rw [hrew, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have hcomp := ContinuousLinearMap.iteratedFDeriv_comp_right
      (f := fun w : V (n + 1) => ψ ((x + Real.sqrt h • z) + w)) L
      (hψ.comp (contDiff_const.add contDiff_id)) (0 : ℝ) (i := k.1) (by simp)
    have hshift : iteratedFDeriv ℝ k.1 (fun w : V (n + 1) => ψ ((x + Real.sqrt h • z) + w)) 0 =
        iteratedFDeriv ℝ k.1 ψ (x + Real.sqrt h • z) := by
      simpa using iteratedFDeriv_comp_add_left k.1 (x + Real.sqrt h • z) (f := ψ) 0
    rw [hcomp, map_zero, hshift]
    have hL_le : ‖L‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => ?_
      dsimp only [L]
      have hax : ‖axis i‖ = 1 := by rw [axis, PiLp.norm_single]; simp
      simp only [ContinuousLinearMap.smulRight_apply, norm_smul,
        hax, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg h), one_mul]
      exact mul_le_of_le_one_right (norm_nonneg r) (Real.sqrt_le_one.mpr hh1)
    have hprod_L : (∏ _ : Fin k.1, ‖L‖) ≤ 1 := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_one₀ (norm_nonneg L) hL_le
    calc _ ≤ ‖iteratedFDeriv ℝ k.1 ψ (x + Real.sqrt h • z)‖ * ∏ _ : Fin k.1, ‖L‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ M_ψ k * 1 := mul_le_mul (hMψ k _) hprod_L (by positivity) (hMψ_nn k)
      _ = M_ψ k := mul_one _
  -- Uniform derivative bound for freeEvol τ F (w + s • axis i), independent of τ and w!
  let F_iter : Fin (n + 1) → ℕ → 𝓢(V (n + 1), ℂ) := fun i k =>
    (LineDeriv.lineDerivOp (axis i))^[k] F
  have hFE_deriv : ∀ (k : ℕ) (i : Fin (n + 1)) (τ : ℝ) (w : V (n + 1)),
      iteratedDeriv k (fun s : ℝ => freeEvol τ F (w + s • axis i)) 0 = freeEvol τ (F_iter i k) w := by
    intro k
    have hgen : ∀ (r : ℕ) (i : Fin (n + 1)) (τ : ℝ) (G : 𝓢(V (n + 1), ℂ)) (w' : V (n + 1)),
        iteratedDeriv r (fun s : ℝ => freeEvol τ G (w' + s • axis i)) 0 =
          freeEvol τ ((LineDeriv.lineDerivOp (axis i))^[r] G) w' := by
      intro r
      induction r with
      | zero => intro i τ G w'; simp [iteratedDeriv_zero]
      | succ r ihr =>
        intro i τ G w'
        rw [iteratedDeriv_succ']
        have hdG : deriv (fun s : ℝ => freeEvol τ G (w' + s • axis i)) =
            fun s => freeEvol τ (LineDeriv.lineDerivOp (axis i) G) (w' + s • axis i) := by
          ext s
          have h1 : HasDerivAt (fun q : ℝ => w' + q • axis i) (axis i) s := by
            simpa using ((hasDerivAt_id s).smul_const (axis i)).const_add w'
          have h2 := ((freeEvol τ G).smooth'.differentiable (by simp) (w' + s • axis i)).hasFDerivAt.comp_hasDerivAt s h1
          change deriv (((freeEvol τ G).toFun ∘ fun q : ℝ => w' + q • axis i)) s = _
          rw [h2.deriv]
          change (fderiv ℝ ⇑(freeEvol τ G) (w' + s • axis i)) (axis i) = _
          rw [← SchwartzMap.lineDerivOp_apply_eq_fderiv, ← lineDerivOp_freeEvol τ (axis i) G]
        rw [hdG, ihr i τ (LineDeriv.lineDerivOp (axis i) G) w', ← Function.iterate_succ_apply]
    intro i τ w
    exact hgen k i τ F w
  let M_FE : ℝ := (∑ i : Fin (n + 1), ∑ k : Fin (m + 1), ∫ ξ : V (n + 1), ‖(𝓕 (F_iter i k.1)) ξ‖) + 1
  have hMFE_pos : 0 < M_FE := by
    dsimp only [M_FE]
    have hnn : 0 ≤ ∑ i : Fin (n + 1), ∑ k : Fin (m + 1), ∫ ξ : V (n + 1), ‖(𝓕 (F_iter i k.1)) ξ‖ :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => integral_nonneg fun _ => norm_nonneg _
    linarith
  have hFE_bd : ∀ (k : Fin (m + 1)) (i : Fin (n + 1)) (τ : ℝ) (w : V (n + 1)),
      ‖iteratedDeriv k.1 (fun s : ℝ => freeEvol τ F (w + s • axis i)) 0‖ ≤ M_FE := fun k i τ w => by
    rw [hFE_deriv k.1 i τ w]
    refine (norm_freeEvol_le_integral_fourier τ (F_iter i k.1) w).trans ?_
    have h1 := Finset.single_le_sum (f := fun l : Fin (m + 1) => ∫ ξ : V (n + 1), ‖(𝓕 (F_iter i l.1)) ξ‖)
      (fun _ _ => integral_nonneg fun _ => norm_nonneg _) (Finset.mem_univ k)
    have h2 := Finset.single_le_sum
      (f := fun j : Fin (n + 1) => ∑ l : Fin (m + 1), ∫ ξ : V (n + 1), ‖(𝓕 (F_iter j l.1)) ξ‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _) (Finset.mem_univ i)
    dsimp only [M_FE]; linarith
  -- Global decay constant for m-th derivative along any coordinate axis i!
  choose C_G hCG_nn hCG using fun k : Fin (m + 1) => hG_bd k.1
  let B_G : ℝ := ∑ k : Fin (m + 1), C_G k + 1
  let B_ψ : ℝ := ∑ k : Fin (m + 1), M_ψ k + 1
  have hBG_pos : 0 < B_G := by
    dsimp only [B_G]; linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hCG_nn k]
  have hBψ_pos : 0 < B_ψ := by
    dsimp only [B_ψ]; linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hMψ_nn k]
  let B_der : ℝ := (3 : ℝ) ^ m * B_G * B_ψ * M_FE
  have hBder_pos : 0 < B_der := by dsimp only [B_der]; positivity
  -- Integrability of (1 + ‖z‖)^(-(n+3)) on V (n+1)!
  have hdecay_int : Integrable (fun z : V (n + 1) => (1 + ‖z‖) ^ (-(n + 3 : ℤ))) volume := by
    have h := integrable_one_add_norm (E := V (n + 1)) (μ := volume) (r := ((n + 3 : ℕ) : ℝ))
      (by rw [finrank_euclideanSpace_fin]; push_cast; linarith)
    exact h.congr (Eventually.of_forall fun z => by
      dsimp only
      rw [show (-(n + 3 : ℤ)) = -((n + 3 : ℕ) : ℤ) by push_cast; ring,
        Real.rpow_neg (by positivity), Real.rpow_natCast, zpow_neg, zpow_natCast])
  let I_dec : ℝ := ∫ z : V (n + 1), (1 + ‖z‖) ^ (-(n + 3 : ℤ))
  have hIdec_nn : 0 ≤ I_dec := integral_nonneg fun _ => by positivity
  let C_tot : ℝ := (Real.sqrt ((n + 1 : ℕ) : ℝ) / α) ^ m * (B_der * I_dec) + 1
  refine ⟨C_tot, by dsimp only [C_tot]; positivity, fun {h} hh hh1 x x_r p p_r hsep t t₀ => ?_⟩
  -- Pick coordinate i with α / √(n + 1) ≤ |(p_r - p) i|!
  have hex_i : ∃ i : Fin (n + 1), α / Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ |(p_r - p) i| := by
    by_contra hall; push Not at hall
    have hsq : ‖p_r - p‖ ^ 2 < α ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc (∑ i : Fin (n + 1), ‖(p_r - p) i‖ ^ 2)
          < ∑ _i : Fin (n + 1), (α / Real.sqrt ((n + 1 : ℕ) : ℝ)) ^ 2 := by
            refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
            rw [Real.norm_eq_abs]
            exact sq_lt_sq' (by linarith [abs_nonneg ((p_r - p) i), div_pos hα (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (n + 1 : ℕ)))]) (hall i)
        _ = ((n + 1 : ℕ) : ℝ) * (α ^ 2 / ((n + 1 : ℕ) : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
              Real.sq_sqrt (by positivity)]
        _ = α ^ 2 := mul_div_cancel₀ _ (by positivity)
    nlinarith [norm_nonneg (p_r - p)]
  obtain ⟨i, hi_sep⟩ := hex_i
  -- Change of variable y = x + √h • z!
  let δ : ℝ := Real.sqrt h
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hh
  let w₀ : V (n + 1) := δ⁻¹ • (x - x_r - (2 * (t - t₀)) • p_r)
  let φ₀ : ℝ := (inner ℝ p_r (x - x_r) - ‖p_r‖ ^ 2 * (t - t₀)) / h
  let Φ : V (n + 1) → ℂ := fun z =>
    ((gauss z : ℝ) : ℂ) * ψ (x + δ • z) * freeEvol (t - t₀) F (z + w₀)
  have hchg : (∫ y : V (n + 1), conj (packet h x p y) * ψ y * freeWave h x_r p_r t₀ F t y) =
      Complex.exp (Complex.I * (φ₀ : ℂ)) *
        ∫ z : V (n + 1), Complex.exp (Complex.I * ((inner ℝ (p_r - p) z / δ : ℝ) : ℂ)) * Φ z := by
    have htr := MeasureTheory.integral_add_left_eq_self (μ := volume)
      (fun y : V (n + 1) => conj (packet h x p y) * ψ y * freeWave h x_r p_r t₀ F t y) x
    rw [← htr]
    have hsc := Measure.integral_comp_smul (μ := (volume : Measure (V (n + 1))))
      (fun w : V (n + 1) => conj (packet h x p (x + w)) * ψ (x + w) * freeWave h x_r p_r t₀ F t (x + w)) δ
    have hdet : |(δ ^ Module.finrank ℝ (V (n + 1)))⁻¹| = δ ^ (-((n + 1 : ℕ) : ℝ)) := by
      rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hδ_pos _)),
        ← Real.rpow_natCast δ (n + 1), ← Real.rpow_neg hδ_pos.le]
    have hinv_sc : (∫ w : V (n + 1), conj (packet h x p (x + w)) * ψ (x + w) * freeWave h x_r p_r t₀ F t (x + w)) =
        δ ^ (n + 1) • ∫ z : V (n + 1), conj (packet h x p (x + δ • z)) * ψ (x + δ • z) * freeWave h x_r p_r t₀ F t (x + δ • z) := by
      rw [hsc, hdet, smul_smul, ← Real.rpow_natCast δ (n + 1), ← Real.rpow_add hδ_pos, add_neg_cancel,
        Real.rpow_zero, one_smul]
    rw [hinv_sc, Complex.real_smul, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    unfold packet freeWave
    have h1 : x + δ • z - x = δ • z := by abel
    have h2 : δ⁻¹ • (δ • z) = z := by rw [smul_smul, inv_mul_cancel₀ hδ_pos.ne', one_smul]
    have h3 : δ⁻¹ • (x + δ • z - x_r - (2 * (t - t₀)) • p_r) = z + w₀ := by
      dsimp only [w₀]
      rw [show x + δ • z - x_r - (2 * (t - t₀)) • p_r = δ • z + (x - x_r - (2 * (t - t₀)) • p_r) by abel,
        smul_add, h2]
    have h4 : (δ ^ (n + 1) : ℝ) * (δ ^ (-((n + 1 : ℕ) : ℝ) / 2) * δ ^ (-((n + 1 : ℕ) : ℝ) / 2)) = 1 := by
      rw [← Real.rpow_natCast δ (n + 1), ← Real.rpow_add hδ_pos, ← Real.rpow_add hδ_pos]
      have hexp : ((n + 1 : ℕ) : ℝ) + (-((n + 1 : ℕ) : ℝ) / 2 + -((n + 1 : ℕ) : ℝ) / 2) = 0 := by ring
      rw [hexp, Real.rpow_zero]
    have hphase : conj (Complex.exp (Complex.I * ((inner ℝ p (δ • z) / h : ℝ) : ℂ))) *
          Complex.exp (Complex.I * (((inner ℝ p_r (x + δ • z - x_r) - ‖p_r‖ ^ 2 * (t - t₀)) / h : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (φ₀ : ℂ)) * Complex.exp (Complex.I * ((inner ℝ (p_r - p) z / δ : ℝ) : ℂ)) := by
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hδ2 : δ * δ = h := Real.mul_self_sqrt hh.le
      have hin_eq : -(inner ℝ p (δ • z) / h) + (inner ℝ p_r (x + δ • z - x_r) - ‖p_r‖ ^ 2 * (t - t₀)) / h =
          φ₀ + inner ℝ (p_r - p) z / δ := by
        dsimp only [φ₀]
        have hx : x + δ • z - x_r = (x - x_r) + δ • z := by abel
        rw [hx, inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_sub_left]
        rw [← hδ2]; field_simp [hδ_pos.ne']; ring
      have hinC := congrArg (fun r : ℝ => Complex.I * (r : ℂ)) hin_eq
      push_cast at hinC ⊢
      linear_combination hinC
    have hδ_eq : Real.sqrt h = δ := rfl
    simp only [hδ_eq, h1, h2, h3, map_mul, Complex.conj_ofReal]
    have h4C : ((δ ^ (n + 1) : ℝ) : ℂ) * (((δ ^ (-((n + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
        ((δ ^ (-((n + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ)) = 1 := by exact_mod_cast h4
    dsimp only [Φ]
    calc ((δ ^ (n + 1) : ℝ) : ℂ) *
          ((((δ ^ (-((n + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
            conj (Complex.exp (Complex.I * ((inner ℝ p (δ • z) / h : ℝ) : ℂ))) * ((gauss z : ℝ) : ℂ)) *
          ψ (x + δ • z) *
          (((δ ^ (-((n + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (((inner ℝ p_r (x + δ • z - x_r) - ‖p_r‖ ^ 2 * (t - t₀)) / h : ℝ) : ℂ)) *
            freeEvol (t - t₀) F (z + w₀)))
        = (((δ ^ (n + 1) : ℝ) : ℂ) * (((δ ^ (-((n + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
            ((δ ^ (-((n + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ))) *
          (conj (Complex.exp (Complex.I * ((inner ℝ p (δ • z) / h : ℝ) : ℂ))) *
            Complex.exp (Complex.I * (((inner ℝ p_r (x + δ • z - x_r) - ‖p_r‖ ^ 2 * (t - t₀)) / h : ℝ) : ℂ))) *
          (((gauss z : ℝ) : ℂ) * ψ (x + δ • z) * freeEvol (t - t₀) F (z + w₀)) := by ring
      _ = 1 * (Complex.exp (Complex.I * (φ₀ : ℂ)) * Complex.exp (Complex.I * ((inner ℝ (p_r - p) z / δ : ℝ) : ℂ))) *
          (((gauss z : ℝ) : ℂ) * ψ (x + δ • z) * freeEvol (t - t₀) F (z + w₀)) := by rw [h4C, hphase]
      _ = _ := by ring
  rw [hchg, norm_mul, show Complex.I * (φ₀ : ℂ) = (φ₀ : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]
  -- Derivative bound on 1D slices s ↦ Φ (insertV i u s)!
  have hΦ_slice_cd : ∀ u : V n, ContDiff ℝ ∞ (fun s : ℝ => Φ (insertV i u s)) := fun u => by
    have hins : ContDiff ℝ ∞ (fun s : ℝ => insertV i u s) := by
      have heq : (fun s : ℝ => insertV i u s) = fun s => insertV i u 0 + s • axis i := by
        ext s l; rcases Fin.eq_self_or_eq_succAbove i l with rfl | ⟨k, rfl⟩
        · simp [insertV_apply_self, axis, EuclideanSpace.single]
        · simp [insertV_apply_succAbove, axis, EuclideanSpace.single]
      rw [heq]; exact contDiff_const.add (contDiff_id.smul contDiff_const)
    have h1 : ContDiff ℝ ∞ (fun s : ℝ => ((gauss (insertV i u s) : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (gauss_contDiff.comp hins)
    have h2 : ContDiff ℝ ∞ (fun s : ℝ => ψ (x + δ • insertV i u s)) :=
      hψ.comp (contDiff_const.add (hins.const_smul δ))
    have h3 : ContDiff ℝ ∞ (fun s : ℝ => freeEvol (t - t₀) F (insertV i u s + w₀)) :=
      (freeEvol (t - t₀) F).smooth'.comp (hins.add contDiff_const)
    exact (h1.mul h2).mul h3
  have hΦ_slice_bd : ∀ (k : ℕ), k ≤ m → ∀ (u : V n) (s : ℝ),
      ‖iteratedDeriv k (fun r : ℝ => Φ (insertV i u r)) s‖ ≤
        B_der * (1 + ‖insertV i u s‖) ^ (-(n + 3 : ℤ)) := fun k hk u s => by
    let z : V (n + 1) := insertV i u s
    have hshift : (fun r : ℝ => Φ (insertV i u r)) = fun r => Φ (z + (r - s) • axis i) := by
      ext r; congr 1; ext l
      rcases Fin.eq_self_or_eq_succAbove i l with rfl | ⟨j, rfl⟩
      · simp [z, insertV_apply_self, axis, EuclideanSpace.single]
      · simp [z, insertV_apply_succAbove, axis, EuclideanSpace.single]
    have h0_eq : iteratedDeriv k (fun r : ℝ => Φ (insertV i u r)) s =
        iteratedDeriv k (fun r : ℝ => Φ (z + r • axis i)) 0 := by
      have hc := iteratedDeriv_comp_sub_const k (fun r : ℝ => Φ (z + r • axis i)) s s
      rw [sub_self] at hc
      rw [hshift]; exact hc
    rw [h0_eq]
    let f1 : ℝ → ℂ := fun r => (gauss (z + r • axis i) : ℂ)
    let f2 : ℝ → ℂ := fun r => ψ (x + δ • (z + r • axis i))
    let f3 : ℝ → ℂ := fun r => freeEvol (t - t₀) F ((z + w₀) + r • axis i)
    have hprod_eq : (fun r : ℝ => Φ (z + r • axis i)) = (fun r => f1 r * f2 r) * f3 := by
      ext r; dsimp only [Φ, f1, f2, f3, Pi.mul_apply]; congr 2; abel
    have hf1_cd : ContDiff ℝ ∞ f1 := Complex.ofRealCLM.contDiff.comp (gauss_contDiff.comp (contDiff_const.add (contDiff_id.smul contDiff_const)))
    have hf2_cd : ContDiff ℝ ∞ f2 := hψ.comp (contDiff_const.add ((contDiff_const.add (contDiff_id.smul contDiff_const)).const_smul δ))
    have hf3_cd : ContDiff ℝ ∞ f3 := (freeEvol (t - t₀) F).smooth'.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    have hk_le : (k : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by simp
    rw [hprod_eq, iteratedDeriv_mul ((hf1_cd.mul hf2_cd).of_le hk_le).contDiffAt (hf3_cd.of_le hk_le).contDiffAt]
    refine (norm_sum_le _ _).trans ?_
    have hsum1 : (∑ a ∈ Finset.range (k + 1), ‖(k.choose a : ℂ) * iteratedDeriv a (fun r => f1 r * f2 r) 0 *
          iteratedDeriv (k - a) f3 0‖) ≤
        ∑ a ∈ Finset.range (k + 1), (k.choose a : ℝ) * ((2 : ℝ) ^ a * (B_G * (1 + ‖z‖) ^ (-(n + 3 : ℤ))) * B_ψ) * M_FE := by
      refine Finset.sum_le_sum fun a ha => ?_
      have ha_le : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hka_lt : k - a < m + 1 := by omega
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      have h3 : ‖iteratedDeriv (k - a) f3 0‖ ≤ M_FE := hFE_bd ⟨k - a, hka_lt⟩ i (t - t₀) (z + w₀)
      have h12 : ‖iteratedDeriv a (fun r => f1 r * f2 r) 0‖ ≤
          (2 : ℝ) ^ a * (B_G * (1 + ‖z‖) ^ (-(n + 3 : ℤ))) * B_ψ := by
        change ‖iteratedDeriv a (f1 * f2) 0‖ ≤ _
        rw [iteratedDeriv_mul (hf1_cd.of_le (by simp)).contDiffAt (hf2_cd.of_le (by simp)).contDiffAt]
        refine (norm_sum_le _ _).trans ?_
        calc (∑ b ∈ Finset.range (a + 1), ‖(a.choose b : ℂ) * iteratedDeriv b f1 0 * iteratedDeriv (a - b) f2 0‖)
            ≤ ∑ b ∈ Finset.range (a + 1), (a.choose b : ℝ) * (B_G * (1 + ‖z‖) ^ (-(n + 3 : ℤ))) * B_ψ := by
              refine Finset.sum_le_sum fun b hb => ?_
              have hb_le : b ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
              have hb_lt : b < m + 1 := by omega
              have hab_lt : a - b < m + 1 := by omega
              rw [norm_mul, norm_mul, Complex.norm_natCast]
              have hg_b : ‖iteratedDeriv b f1 0‖ ≤ B_G * (1 + ‖z‖) ^ (-(n + 3 : ℤ)) := by
                have hreal_b : ‖iteratedDeriv b f1 0‖ = ‖iteratedDeriv b (fun r : ℝ => gauss (z + r • axis i)) 0‖ := by
                  have hcd_r : ContDiff ℝ ∞ (fun r : ℝ => gauss (z + r • axis i)) :=
                    gauss_contDiff.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
                  dsimp only [f1]
                  rw [iteratedDeriv_ofReal_at b hcd_r.contDiffAt, Complex.norm_real]
                rw [hreal_b]
                have hcg_le : C_G ⟨b, hb_lt⟩ ≤ B_G := by
                  have hle := Finset.single_le_sum (f := fun l : Fin (m + 1) => C_G l) (fun l _ => hCG_nn l) (Finset.mem_univ ⟨b, hb_lt⟩)
                  dsimp only [B_G]; linarith
                exact (hCG ⟨b, hb_lt⟩ i z).trans (mul_le_mul_of_nonneg_right hcg_le (by positivity))
              have hψ_b : ‖iteratedDeriv (a - b) f2 0‖ ≤ B_ψ := by
                have hm_le : M_ψ ⟨a - b, hab_lt⟩ ≤ B_ψ := by
                  have hle := Finset.single_le_sum (f := fun l : Fin (m + 1) => M_ψ l) (fun l _ => hMψ_nn l) (Finset.mem_univ ⟨a - b, hab_lt⟩)
                  dsimp only [B_ψ]; linarith
                exact (hψ_line ⟨a - b, hab_lt⟩ hh hh1 i x z).trans hm_le
              exact mul_le_mul (mul_le_mul_of_nonneg_left hg_b (Nat.cast_nonneg _)) hψ_b
                (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (by dsimp only [B_G]; positivity))
          _ = (2 : ℝ) ^ a * (B_G * (1 + ‖z‖) ^ (-(n + 3 : ℤ))) * B_ψ := by
              rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose,
                Nat.cast_pow, Nat.cast_ofNat]
      exact mul_le_mul (mul_le_mul_of_nonneg_left h12 (Nat.cast_nonneg _)) h3
        (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (by dsimp only [B_G, B_ψ]; positivity))
    refine hsum1.trans ?_
    have hsum2 : (∑ a ∈ Finset.range (k + 1), (k.choose a : ℝ) * ((2 : ℝ) ^ a * (B_G * (1 + ‖z‖) ^ (-(n + 3 : ℤ))) * B_ψ) * M_FE) =
        (3 : ℝ) ^ k * B_G * B_ψ * M_FE * (1 + ‖z‖) ^ (-(n + 3 : ℤ)) := by
      have hrew : ∀ a ∈ Finset.range (k + 1),
          (k.choose a : ℝ) * ((2 : ℝ) ^ a * (B_G * (1 + ‖z‖) ^ (-(n + 3 : ℤ))) * B_ψ) * M_FE =
            ((2 : ℝ) ^ a * (1 : ℝ) ^ (k - a) * (k.choose a : ℝ)) * (B_G * B_ψ * M_FE * (1 + ‖z‖) ^ (-(n + 3 : ℤ))) := by
        intro a _; rw [one_pow, mul_one]; ring
      rw [Finset.sum_congr rfl hrew, ← Finset.sum_mul, ← add_pow (2 : ℝ) 1 k]
      norm_num; ring
    rw [hsum2]
    have hpow3 : (3 : ℝ) ^ k ≤ (3 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hk
    dsimp only [B_der, z]
    have hnn : 0 ≤ B_G * B_ψ * M_FE * (1 + ‖insertV i u s‖) ^ (-(n + 3 : ℤ)) := by
      positivity
    have h1 := mul_le_mul_of_nonneg_right hpow3 hnn
    linarith
  -- Slice integral along coordinate i via volume_preserving_split i, apply m-fold 1D IBP!
  have hΦ_int : Integrable (fun z : V (n + 1) => Complex.exp (Complex.I * ((inner ℝ (p_r - p) z / δ : ℝ) : ℂ)) * Φ z) volume := by
    have hc_exp : Continuous (fun z : V (n + 1) => Complex.exp (Complex.I * ((inner ℝ (p_r - p) z / δ : ℝ) : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (((innerSL ℝ (p_r - p)).continuous).div_const δ)))
    have hc_Φ : Continuous Φ :=
      ((Complex.continuous_ofReal.comp gauss_contDiff.continuous).mul
        (hψ.continuous.comp (continuous_const.add (continuous_id.const_smul δ)))).mul
        ((freeEvol (t - t₀) F).smooth'.continuous.comp (continuous_id.add continuous_const))
    refine (hdecay_int.const_mul B_der).mono' (hc_exp.mul hc_Φ).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [norm_mul, show Complex.I * ((inner ℝ (p_r - p) z / δ : ℝ) : ℂ) = ((inner ℝ (p_r - p) z / δ : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
    have hz_eq : z = insertV i (projV i z) (z i) := by
      ext l; rcases Fin.eq_self_or_eq_succAbove i l with rfl | ⟨j, rfl⟩
      · exact (insertV_apply_self l _ _).symm
      · rw [insertV_apply_succAbove]; rfl
    have h0 := hΦ_slice_bd 0 (Nat.zero_le m) (projV i z) (z i)
    rw [iteratedDeriv_zero, ← hz_eq] at h0
    exact h0
  let freq : ℝ := (p_r - p) i / δ
  have hfreq_abs : α / (Real.sqrt ((n + 1 : ℕ) : ℝ) * δ) ≤ |freq| := by
    dsimp only [freq]; rw [abs_div, abs_of_pos hδ_pos, ← div_div, div_le_div_iff_of_pos_right hδ_pos]
    exact hi_sep
  have hfreq0 : freq ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hfreq_abs)
  have hslice_ibp : ∀ u : V n,
      ‖∫ s : ℝ, Complex.exp (Complex.I * ((inner ℝ (p_r - p) (insertV i u s) / δ : ℝ) : ℂ)) * Φ (insertV i u s)‖ ≤
        |freq|⁻¹ ^ m * ∫ s : ℝ, B_der * (1 + ‖insertV i u s‖) ^ (-(n + 3 : ℤ)) := fun u => by
    have hph : ∀ s : ℝ, inner ℝ (p_r - p) (insertV i u s) / δ =
        inner ℝ (p_r - p) (insertV i u 0) / δ + s * freq := fun s => by
      have hins : insertV i u s = insertV i u 0 + s • axis i := by
        ext l; rcases Fin.eq_self_or_eq_succAbove i l with rfl | ⟨j, rfl⟩
        · simp [insertV_apply_self, axis, EuclideanSpace.single]
        · simp [insertV_apply_succAbove, axis, EuclideanSpace.single]
      rw [hins, inner_add_right, real_inner_smul_right, add_div]
      have hin_ax : inner ℝ (p_r - p) (axis i) = (p_r - p) i := by
        rw [PiLp.inner_apply]; simp [axis, EuclideanSpace.single]
      rw [hin_ax]; dsimp only [freq]; ring
    have hpull : (∫ s : ℝ, Complex.exp (Complex.I * ((inner ℝ (p_r - p) (insertV i u s) / δ : ℝ) : ℂ)) * Φ (insertV i u s)) =
        Complex.exp (Complex.I * ((inner ℝ (p_r - p) (insertV i u 0) / δ : ℝ) : ℂ)) *
          ∫ s : ℝ, Complex.exp (Complex.I * ((s * freq : ℝ) : ℂ)) * Φ (insertV i u s) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      dsimp only [Φ]
      rw [hph s, Complex.ofReal_add, mul_add, Complex.exp_add]; ring
    rw [hpull, norm_mul, show Complex.I * ((inner ℝ (p_r - p) (insertV i u 0) / δ : ℝ) : ℂ) =
      ((inner ℝ (p_r - p) (insertV i u 0) / δ : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
    -- Iterated m-fold 1D IBP on ℝ using ibp_1d_exp_decay_one!
    have h1d_int : ∀ k : ℕ, k ≤ m → Integrable (fun s : ℝ => iteratedDeriv k (fun r => Φ (insertV i u r)) s) volume := fun k hk => by
      have h1d_dec : Integrable (fun s : ℝ => B_der * (1 + |s|) ^ (-(2 : ℤ))) volume := by
        have h := (integrable_one_add_norm (E := ℝ) (μ := volume) (r := (2 : ℝ)) (by simp)).const_mul B_der
        exact h.congr (Eventually.of_forall fun s => by
          dsimp only
          rw [Real.norm_eq_abs, Real.rpow_neg (by positivity), Real.rpow_two, zpow_neg, zpow_ofNat])
      have hcd_k : ContDiff ℝ ∞ (iteratedDeriv k fun r => Φ (insertV i u r)) := by
        clear hk
        induction k with
        | zero => simpa [iteratedDeriv_zero] using hΦ_slice_cd u
        | succ r ihr =>
          rw [iteratedDeriv_succ]
          have hd : deriv (iteratedDeriv r fun q => Φ (insertV i u q)) =
              fun x => fderiv ℝ (iteratedDeriv r fun q => Φ (insertV i u q)) x 1 := funext fun _ => rfl
          rw [hd]; exact (ihr.fderiv_right (by simp)).clm_apply contDiff_const
      refine h1d_dec.mono' hcd_k.continuous.aestronglyMeasurable (Eventually.of_forall fun s => ?_)
      refine (hΦ_slice_bd k hk u s).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hBder_pos.le
      have hs_le : |s| ≤ ‖insertV i u s‖ := by
        simpa [insertV_apply_self, Real.norm_eq_abs] using PiLp.norm_apply_le (insertV i u s) i
      rw [show (-(n + 3 : ℤ)) = -((n + 3 : ℕ) : ℤ) by push_cast; ring,
        zpow_neg, zpow_neg, zpow_natCast, zpow_ofNat]
      refine inv_anti₀ (by positivity) ?_
      calc (1 + |s|) ^ 2 ≤ (1 + ‖insertV i u s‖) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
        _ ≤ (1 + ‖insertV i u s‖) ^ (n + 3) := pow_le_pow_right₀ (by linarith [norm_nonneg (insertV i u s)]) (by omega)
    have h1d_lim : ∀ k : ℕ, k ≤ m →
        Tendsto (fun s : ℝ => iteratedDeriv k (fun r => Φ (insertV i u r)) s) atTop (𝓝 0) ∧
        Tendsto (fun s : ℝ => iteratedDeriv k (fun r => Φ (insertV i u r)) s) atBot (𝓝 0) := fun k hk => by
      have hbound : ∀ s : ℝ, ‖iteratedDeriv k (fun r => Φ (insertV i u r)) s‖ ≤ B_der * (1 + |s|)⁻¹ := fun s => by
        refine (hΦ_slice_bd k hk u s).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ hBder_pos.le
        have hs_le : |s| ≤ ‖insertV i u s‖ := by
          simpa [insertV_apply_self, Real.norm_eq_abs] using PiLp.norm_apply_le (insertV i u s) i
        rw [show (-(n + 3 : ℤ)) = -((n + 3 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
        refine inv_anti₀ (by positivity) ?_
        calc (1 + |s|) = (1 + |s|) ^ 1 := (pow_one _).symm
          _ ≤ (1 + ‖insertV i u s‖) ^ 1 := pow_le_pow_left₀ (by positivity) (by linarith) 1
          _ ≤ (1 + ‖insertV i u s‖) ^ (n + 3) := pow_le_pow_right₀ (by linarith [norm_nonneg (insertV i u s)]) (by omega)
      have hpos : Tendsto (fun s : ℝ => B_der * (1 + |s|)⁻¹) atTop (𝓝 0) := by
        have h1 : Tendsto (fun s : ℝ => 1 + |s|) atTop atTop :=
          tendsto_atTop_add_const_left atTop 1 (tendsto_abs_atTop_atTop)
        simpa using (tendsto_inv_atTop_zero.comp h1).const_mul B_der
      have hneg : Tendsto (fun s : ℝ => B_der * (1 + |s|)⁻¹) atBot (𝓝 0) := by
        have h1 : Tendsto (fun s : ℝ => 1 + |s|) atBot atTop :=
          tendsto_atTop_add_const_left atBot 1 (tendsto_abs_atBot_atTop)
        simpa using (tendsto_inv_atTop_zero.comp h1).const_mul B_der
      exact ⟨tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hbound hpos),
        tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hbound hneg)⟩
    have hrec : ∀ k : ℕ, k ≤ m →
        (∫ s : ℝ, Complex.exp (Complex.I * ((s * freq : ℝ) : ℂ)) * Φ (insertV i u s)) =
          (Complex.I / (freq : ℂ)) ^ k *
            ∫ s : ℝ, Complex.exp (Complex.I * ((s * freq : ℝ) : ℂ)) * iteratedDeriv k (fun r => Φ (insertV i u r)) s := by
      intro k
      induction k with
      | zero => intro _; simp [iteratedDeriv_zero]
      | succ k ihk =>
        intro hk
        rw [ihk (by omega)]
        have hcd_k : ContDiff ℝ ∞ (iteratedDeriv k fun r => Φ (insertV i u r)) := by
          clear hk ihk
          induction k with
          | zero => simpa [iteratedDeriv_zero] using hΦ_slice_cd u
          | succ r ihr =>
            rw [iteratedDeriv_succ]
            have hd : deriv (iteratedDeriv r fun q => Φ (insertV i u q)) =
                fun x => fderiv ℝ (iteratedDeriv r fun q => Φ (insertV i u q)) x 1 := funext fun _ => rfl
            rw [hd]; exact (ihr.fderiv_right (by simp)).clm_apply contDiff_const
        have hstep := ibp_1d_exp_decay_one hcd_k (h1d_int k (by omega))
          (by simpa [iteratedDeriv_succ] using h1d_int (k + 1) hk)
          (h1d_lim k (by omega)).1 (h1d_lim k (by omega)).2 hfreq0
        rw [hstep, ← mul_assoc, ← pow_succ]
        congr 2; ext s; rw [iteratedDeriv_succ]
    rw [hrec m le_rfl, norm_mul, norm_pow, norm_div, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, one_div]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hdom_s : Integrable (fun s : ℝ => B_der * (1 + ‖insertV i u s‖) ^ (-(n + 3 : ℤ))) volume := by
      have h1d_dec : Integrable (fun s : ℝ => B_der * (1 + |s|) ^ (-(2 : ℤ))) volume := by
        have h := (integrable_one_add_norm (E := ℝ) (μ := volume) (r := (2 : ℝ)) (by simp)).const_mul B_der
        exact h.congr (Eventually.of_forall fun s => by
          dsimp only
          rw [Real.norm_eq_abs, Real.rpow_neg (by positivity), Real.rpow_two, zpow_neg, zpow_ofNat])
      have hins_c : Continuous (fun s : ℝ => insertV i u s) := by
        have heq : (fun s : ℝ => insertV i u s) = fun s => insertV i u 0 + s • axis i := by
          ext s l; rcases Fin.eq_self_or_eq_succAbove i l with rfl | ⟨j, rfl⟩
          · simp [insertV_apply_self, axis, EuclideanSpace.single]
          · simp [insertV_apply_succAbove, axis, EuclideanSpace.single]
        rw [heq]; exact continuous_const.add (continuous_id.smul continuous_const)
      have hdom_c : Continuous (fun s : ℝ => B_der * (1 + ‖insertV i u s‖) ^ (-(n + 3 : ℤ))) :=
        continuous_const.mul ((continuous_const.add (continuous_norm.comp hins_c)).zpow₀ (-(n + 3 : ℤ))
          (fun s => Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 1 + ‖insertV i u s‖))))
      refine h1d_dec.mono' hdom_c.aestronglyMeasurable (Eventually.of_forall fun s => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ hBder_pos.le
      have hs_le : |s| ≤ ‖insertV i u s‖ := by
        simpa [insertV_apply_self, Real.norm_eq_abs] using PiLp.norm_apply_le (insertV i u s) i
      rw [show (-(n + 3 : ℤ)) = -((n + 3 : ℕ) : ℤ) by push_cast; ring,
        zpow_neg, zpow_neg, zpow_natCast, zpow_ofNat]
      refine inv_anti₀ (by positivity) ?_
      calc (1 + |s|) ^ 2 ≤ (1 + ‖insertV i u s‖) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
        _ ≤ (1 + ‖insertV i u s‖) ^ (n + 3) := pow_le_pow_right₀ (by linarith [norm_nonneg (insertV i u s)]) (by omega)
    have hi_norm : Integrable (fun s : ℝ => ‖Complex.exp (Complex.I * ((s * freq : ℝ) : ℂ)) *
        iteratedDeriv m (fun r => Φ (insertV i u r)) s‖) volume :=
      hdom_s.mono' (by
        have hi := (h1d_int m le_rfl).aestronglyMeasurable
        exact ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_id.mul continuous_const)))).aestronglyMeasurable.mul hi).norm)
        (Eventually.of_forall fun s => by
          rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul,
            show Complex.I * ((s * freq : ℝ) : ℂ) = ((s * freq : ℝ) : ℂ) * Complex.I by ring,
            Complex.norm_exp_ofReal_mul_I, one_mul]
          exact hΦ_slice_bd m le_rfl u s)
    calc _ ≤ ∫ s : ℝ, ‖Complex.exp (Complex.I * ((s * freq : ℝ) : ℂ)) * iteratedDeriv m (fun r => Φ (insertV i u r)) s‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ s : ℝ, B_der * (1 + ‖insertV i u s‖) ^ (-(n + 3 : ℤ)) :=
          integral_mono hi_norm hdom_s fun s => by
            rw [norm_mul, show Complex.I * ((s * freq : ℝ) : ℂ) = ((s * freq : ℝ) : ℂ) * Complex.I by ring,
              Complex.norm_exp_ofReal_mul_I, one_mul]
            exact hΦ_slice_bd m le_rfl u s
  -- Recombine over u : V n via Fubini and volume_preserving_split i!
  have hsplit_eq := ((volume_preserving_split i).symm (splitMeasEquiv i)).integral_comp'
    (g := fun z : V (n + 1) => Complex.exp (Complex.I * ((inner ℝ (p_r - p) z / δ : ℝ) : ℂ)) * Φ z)
  have hsplit_dec := ((volume_preserving_split i).symm (splitMeasEquiv i)).integral_comp'
    (g := fun z : V (n + 1) => B_der * (1 + ‖z‖) ^ (-(n + 3 : ℤ)))
  have hprod_Φ : Integrable (fun q : V n × ℝ =>
      Complex.exp (Complex.I * ((inner ℝ (p_r - p) (insertV i q.1 q.2) / δ : ℝ) : ℂ)) * Φ (insertV i q.1 q.2))
      (volume.prod volume) :=
    ((volume_preserving_split i).symm (splitMeasEquiv i)).integrable_comp_emb (splitMeasEquiv i).symm.measurableEmbedding |>.mpr hΦ_int
  have hprod_dec : Integrable (fun q : V n × ℝ => B_der * (1 + ‖insertV i q.1 q.2‖) ^ (-(n + 3 : ℤ)))
      (volume.prod volume) :=
    ((volume_preserving_split i).symm (splitMeasEquiv i)).integrable_comp_emb (splitMeasEquiv i).symm.measurableEmbedding |>.mpr
      (hdecay_int.const_mul B_der)
  have hfreq_inv : |freq|⁻¹ ≤ (Real.sqrt ((n + 1 : ℕ) : ℝ) / α) * δ := by
    have h1 := (inv_le_inv₀ (abs_pos.mpr hfreq0) (by positivity : 0 < α / (Real.sqrt ((n + 1 : ℕ) : ℝ) * δ))).mpr hfreq_abs
    refine h1.trans_eq ?_; field_simp [hα.ne']
  calc ‖∫ z : V (n + 1), Complex.exp (Complex.I * ((inner ℝ (p_r - p) z / δ : ℝ) : ℂ)) * Φ z‖
      = ‖∫ q : V n × ℝ, Complex.exp (Complex.I * ((inner ℝ (p_r - p) (insertV i q.1 q.2) / δ : ℝ) : ℂ)) *
          Φ (insertV i q.1 q.2) ∂volume.prod volume‖ := by rw [← hsplit_eq]; rfl
    _ = ‖∫ u : V n, ∫ s : ℝ, Complex.exp (Complex.I * ((inner ℝ (p_r - p) (insertV i u s) / δ : ℝ) : ℂ)) *
          Φ (insertV i u s)‖ := by rw [integral_prod _ hprod_Φ]
    _ ≤ ∫ u : V n, ‖∫ s : ℝ, Complex.exp (Complex.I * ((inner ℝ (p_r - p) (insertV i u s) / δ : ℝ) : ℂ)) *
          Φ (insertV i u s)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u : V n, |freq|⁻¹ ^ m * ∫ s : ℝ, B_der * (1 + ‖insertV i u s‖) ^ (-(n + 3 : ℤ)) :=
        integral_mono (hprod_Φ.integral_prod_left.norm) (hprod_dec.integral_prod_left.const_mul _) hslice_ibp
    _ = |freq|⁻¹ ^ m * ∫ u : V n, ∫ s : ℝ, B_der * (1 + ‖insertV i u s‖) ^ (-(n + 3 : ℤ)) :=
        integral_const_mul _ _
    _ = |freq|⁻¹ ^ m * (B_der * I_dec) := by
        rw [← integral_prod _ hprod_dec]
        have h2 : (∫ q : V n × ℝ, B_der * (1 + ‖insertV i q.1 q.2‖) ^ (-(n + 3 : ℤ)) ∂volume.prod volume) =
            ∫ z : V (n + 1), B_der * (1 + ‖z‖) ^ (-(n + 3 : ℤ)) := hsplit_dec
        rw [h2, integral_const_mul]
    _ ≤ ((Real.sqrt ((n + 1 : ℕ) : ℝ) / α) * δ) ^ m * (B_der * I_dec) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hfreq_inv m) (mul_nonneg hBder_pos.le hIdec_nn)
    _ = ((Real.sqrt ((n + 1 : ℕ) : ℝ) / α) ^ m * (B_der * I_dec)) * δ ^ m := by rw [mul_pow]; ring
    _ ≤ C_tot * δ ^ m := by dsimp only [C_tot]; nlinarith [pow_nonneg hδ_pos.le m]

end Weyl.Dyn
