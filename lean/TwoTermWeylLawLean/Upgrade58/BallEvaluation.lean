module

public import TwoTermWeylLawLean.BallDomain

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Real
open scoped Topology ComplexConjugate

namespace Weyl.Ball

/-- This coordinate separates the center from every positive radius inside the ball. -/
def cosine (x : V 3) := cos (π * ‖x‖)

theorem cosine_cont : Continuous cosine := by unfold cosine; fun_prop

theorem cosine_mem (x : V 3) : cosine x ∈ Icc (-1) 1 :=
  ⟨neg_one_le_cos _, cos_le_one _⟩

theorem wave_recurrence (k : ℕ) (x : V 3) :
    (cosine x : ℂ) * wave (k+1) x = (wave (k+2) x + wave k x) / 2 := by
  unfold wave cosine
  norm_cast
  by_cases hx : x = 0
  · simp [hx, profile, freq]
    ring
  have hr := norm_pos_iff.mpr hx
  have ha : profile k ‖x‖ = sin (freq k * ‖x‖) / (√(2 * π) * ‖x‖) := by
    cases k with
    | zero => simp [profile,freq]
    | succ k => exact profile_ne (by omega) hr
  rw [ha, profile_ne (k := k+1) (by omega) hr, profile_ne (k := k+2) (by omega) hr,
    show freq (k+2) * ‖x‖ = freq (k+1) * ‖x‖ + π * ‖x‖ by unfold freq; push_cast; ring,
    show freq k * ‖x‖ = freq (k+1) * ‖x‖ - π * ‖x‖ by unfold freq; push_cast; ring,
    sin_add,sin_sub]
  ring

variable {f : Func 3}

theorem cosine_moments (hf : MemLp f 2 (dx U))
    (hz : ∀ k : ℕ, 1 ≤ k → pair U f (wave k) = 0) (n k : ℕ) :
    Integrable (fun x => (cosine x : ℂ)^n * (f x * conj (wave k x))) (dx U) ∧
    (∫ x, (cosine x : ℂ)^n * (f x * conj (wave k x)) ∂dx U) = 0 := by
  induction n generalizing k with
  | zero =>
    simp only [pow_zero,one_mul]
    cases k with
    | zero => simp [wave,profile,freq]
    | succ k =>
      exact ⟨hf.integrable_mul (radial_mode (k := k+1) (by omega)).1.1.1.star,hz _ (by omega)⟩
  | succ n ih =>
    cases k with
    | zero => simp [wave,profile,freq]
    | succ k =>
      have he (x : V 3) :
          (cosine x : ℂ)^(n+1) * (f x * conj (wave (k+1) x)) =
          ((cosine x : ℂ)^n * (f x * conj (wave (k+2) x)) +
            (cosine x : ℂ)^n * (f x * conj (wave k x))) / 2 := by
        have h := congrArg (fun z : ℂ => conj z) (wave_recurrence k x)
        simp only [map_mul, Complex.conj_ofReal,map_div₀,map_add,map_ofNat] at h
        rw [pow_succ,mul_assoc,mul_left_comm (cosine x : ℂ),h]
        ring
      simp_rw [he]
      obtain ⟨ha,ha'⟩ := ih (k+2)
      obtain ⟨hb,hb'⟩ := ih k
      refine ⟨(ha.add hb).div_const _, ?_⟩
      rw [integral_div, integral_add ha hb,ha',hb',add_zero,zero_div]

theorem polynomial_test {g : Func 3}
    (hm : ∀ n : ℕ, Integrable (fun x => (cosine x : ℂ)^n * g x) (dx U) ∧
      (∫ x, (cosine x : ℂ)^n * g x ∂dx U) = 0) (p : Polynomial ℝ) :
    Integrable (fun x => ((p.eval (cosine x) : ℝ) : ℂ) * g x) (dx U) ∧
      (∫ x, ((p.eval (cosine x) : ℝ) : ℂ) * g x ∂dx U) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add,Complex.ofReal_add,add_mul]
    refine ⟨hp.1.add hq.1, ?_⟩
    rw [integral_add hp.1 hq.1,hp.2,hq.2,add_zero]
  | monomial n a =>
    simp only [Polynomial.eval_monomial,Complex.ofReal_mul,Complex.ofReal_pow,mul_assoc]
    refine ⟨(hm n).1.const_mul _, ?_⟩
    rw [integral_const_mul,(hm n).2,mul_zero]

theorem continuous_test {g : Func 3}
    (hm : ∀ n : ℕ, Integrable (fun x => (cosine x : ℂ)^n * g x) (dx U) ∧
      (∫ x, (cosine x : ℂ)^n * g x ∂dx U) = 0) {w : ℝ → ℝ} (hw : Continuous w) :
    Integrable (fun x => (w (cosine x) : ℂ) * g x) (dx U) ∧
      (∫ x, (w (cosine x) : ℂ) * g x ∂dx U) = 0 := by
  have hg : Integrable g (dx U) := by simpa using (hm 0).1
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hw.continuousOn (s := Icc (-1) 1))
  have hi : Integrable (fun x => (w (cosine x) : ℂ) * g x) (dx U) := by
    refine hg.bdd_mul (c := B) (hw.comp cosine_cont).ofReal.aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by rw [Complex.norm_real]; exact hB _ (cosine_mem x)
  refine ⟨hi, norm_le_zero_iff.mp (le_of_forall_pos_lt_add fun ε hε => ?_)⟩
  let M := ∫ x, ‖g x‖ ∂dx U
  have hp : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  let δ := ε / (M + 1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨p,hp'⟩ := exists_polynomial_near_of_continuousOn (-1) 1 w hw.continuousOn δ hd
  obtain ⟨hi',hz⟩ := polynomial_test hm p
  have h := norm_integral_le_of_norm_le (f := fun x =>
      (w (cosine x) : ℂ) * g x - ((p.eval (cosine x) : ℝ) : ℂ) * g x) (hg.norm.const_mul δ)
    (Eventually.of_forall fun x => by
      rw [← sub_mul,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
      exact mul_le_mul_of_nonneg_right (hp' _ (cosine_mem x)).le (norm_nonneg _))
  rw [integral_sub hi hi',hz,sub_zero,integral_const_mul] at h
  refine h.trans_lt ?_
  change δ * M < 0 + ε
  have he : δ * (M+1) = ε := div_mul_cancel₀ _ (by positivity)
  linarith


/-- A localized continuous test isolates the center. This avoids assuming a
spherical harmonic decomposition or a choice of eigenbasis adapted to rotations. -/
theorem center_of_moments {g : Func 3} (hc : ContinuousOn g U)
    (hm : ∀ n : ℕ, Integrable (fun x => (cosine x : ℂ)^n * g x) (dx U) ∧
      (∫ x, (cosine x : ℂ)^n * g x ∂dx U) = 0) : g 0 = 0 := by
  by_contra hn
  let F := fun x => (g x * conj (g 0)).re
  have h0 : (0 : V 3) ∈ U := mem_ball_self one_pos
  have hF : ContinuousOn F U := (hc.mul continuousOn_const).re
  have hp : 0 < F 0 := by
    unfold F
    rw [Complex.mul_conj,Complex.ofReal_re]
    exact Complex.normSq_pos.mpr hn
  have he := (hF.continuousAt (isOpen_ball.mem_nhds h0)).eventually (lt_mem_nhds hp)
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp he
  let s := min r 1
  have hs : 0 < s := lt_min hr one_pos
  have hs' : π * s ≤ π := mul_le_of_le_one_right pi_pos.le (min_le_right _ _)
  let w := fun y => max 0 (y - cos (π * s))
  have hw : Continuous w := by unfold w; fun_prop
  have hw0 : 0 < w (cosine 0) := by
    have ha := cos_lt_cos_of_nonneg_of_le_pi le_rfl hs' (mul_pos pi_pos hs)
    rw [cos_zero] at ha
    simpa [w,cosine] using ha
  obtain ⟨hi,hz⟩ := continuous_test hm hw
  let H := fun x => (w (cosine x) : ℂ) * g x * conj (g 0)
  have hiH : Integrable H (dx U) := hi.mul_const _
  have hh (x) : (H x).re = w (cosine x) * F x := by
    unfold H F
    rw [mul_assoc,Complex.re_ofReal_mul]
  have hnH : 0 ≤ᵐ[dx U] fun x => (H x).re := by
    filter_upwards [ae_restrict_mem (show MeasurableSet U from measurableSet_ball)] with x hx
    rw [hh]
    change 0 ≤ _
    by_cases hx' : ‖x‖ < s
    · have hb : x ∈ ball (0 : V 3) r := by
        simpa [mem_ball] using hx'.trans_le (min_le_left r 1)
      exact mul_nonneg (le_max_left _ _) (le_of_lt (show 0 < F x from hr' hb))
    · have hx1 : ‖x‖ ≤ 1 := by exact le_of_lt (by simpa [U,mem_ball] using hx)
      have hcos : cosine x ≤ cos (π * s) :=
        cos_le_cos_of_nonneg_of_le_pi (by positivity)
          (mul_le_of_le_one_right pi_pos.le hx1) (by gcongr; exact le_of_not_gt hx')
      simp [w,max_eq_left (sub_nonpos.mpr hcos)]
  have hzH : (∫ x, (H x).re ∂dx U) = 0 := by
    change (∫ x, RCLike.re (H x) ∂dx U) = 0
    rw [integral_re hiH]
    unfold H
    rw [integral_mul_const,hz,zero_mul,map_zero]
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnH hiH.re).mp hzH
  have hcont : ContinuousOn (fun x => (H x).re) U :=
    (((hw.comp cosine_cont).ofReal.continuousOn.mul hc).mul continuousOn_const).re
  have hz0 : (H 0).re = 0 := Measure.eqOn_of_ae_eq hae hcont continuousOn_const
    (by rw [unit_domain.2.2.1.interior_eq]; exact subset_closure) h0
  rw [hh] at hz0
  exact (mul_pos hw0 hp).ne' hz0

theorem center_of_radial_orthogonal (hf : MemLp f 2 (dx U)) (hc : ContinuousOn f U)
    (hz : ∀ k : ℕ, 1 ≤ k → pair U f (wave k) = 0) : f 0 = 0 := by
  have h := center_of_moments (g := fun x => f x * conj (wave 1 x))
    (hc.mul ((wave_smooth 1).continuous.star.continuousOn)) fun n => cosine_moments hf hz n 1
  apply (mul_eq_zero.mp h).resolve_right
  intro he
  have he' : wave 1 0 = 0 := (map_eq_zero_iff _ (starRingEnd ℂ).injective).mp he
  have ha := wave_zero 1
  rw [he',norm_zero,zero_pow (by decide)] at ha
  exact (show 0 < freq 1 ^ 2 / (2 * π) by have := freq_pos (k := 1) le_rfl; positivity).ne ha


theorem freq_sq_strict : StrictMono (fun k => freq k ^ 2) := by
  intro i j hij
  have h : freq i < freq j := mul_lt_mul_of_pos_right (by exact_mod_cast hij) pi_pos
  have h0 : 0 ≤ freq i := by unfold freq; positivity
  exact pow_lt_pow_left₀ h h0 (by decide)

/-- At a radial eigenvalue, center evaluation factors through the projection
onto a single normalized wave, also in a degenerate eigenspace. -/
theorem mode_center {u : Field 3} {k : ℕ} (hk : 1 ≤ k)
    (hu : ScalarMode U (frontier U) 0 (freq k ^ 2) u) :
    u.f 0 = pair U u.f (wave k) * wave k 0 := by
  let z := pair U u.f (wave k)
  have hl : MemLp (wave k) 2 (dx U) := (radial_mode hk).1.1.1
  have hc := hu.2.1.continuousOn.sub (continuousOn_const (c := z) |>.mul
    (wave_smooth k).continuous.continuousOn)
  apply sub_eq_zero.mp
  apply center_of_radial_orthogonal (f := fun x => u.f x - z * wave k x)
    (hu.1.1.1.sub (hl.const_mul z)) hc
  intro j hj
  have hl' : MemLp (wave j) 2 (dx U) := (radial_mode hj).1.1.1
  have he : pair U (fun x => u.f x - z * wave k x) (wave j) =
      pair U u.f (wave j) - z * pair U (wave k) (wave j) := by
    simp only [pair,sub_mul,mul_assoc]
    rw [← integral_const_mul]
    exact integral_sub (hu.1.1.1.integrable_mul hl'.star) ((hl.integrable_mul hl'.star).const_mul z)
  rw [he]
  by_cases h : k = j
  · subst j
    have hm : pair U (wave k) (wave k) = 1 := by
      have hm' := congrArg Complex.ofReal (wave_mass hk)
      simpa only [mass,← integral_complex_ofReal,Complex.ofReal_one,pair,
        Complex.mul_conj,Complex.sq_norm] using hm'
    rw [hm,mul_one]
    exact sub_self _
  · have hn : freq k ^ 2 ≠ freq j ^ 2 := freq_sq_strict.injective.ne h
    have h1 : pair U u.f (wave j) = 0 := mode_orthogonal hu (radial_mode hj) hn
    have h2 : pair U (wave k) (wave j) = 0 :=
      mode_orthogonal (radial_mode hk) (radial_mode hj) hn
    rw [h1,h2,mul_zero,sub_zero]

variable {S : Spectrum 3}

/-- Finite-frequency formula with either inclusion convention and unsorted spectrum. -/
theorem center_sum (hs : BasisFor U (frontier U) 0 S) (c : Cut) (t : ℝ)
    (K : Finset ℕ) (hK : ∀ k, 1 ≤ k → (k ∈ K ↔ c.test (freq k ^ 2) (t ^ 2))) :
    diagonal S c t 0 = π / 2 * ∑ j ∈ K, (j : ℝ) ^ 2 := by
  let F := finite_below hs c t
  let Z := fun i k => ‖pair U (wave k) (S.φ i).f‖ ^ 2 * ‖wave k 0‖ ^ 2
  have hz (i k : ℕ) (hne : freq k ^ 2 ≠ S.μ i) : Z i k = 0 := by
    by_cases hk : 1 ≤ k
    · have h : pair U (wave k) (S.φ i).f = 0 := mode_orthogonal (radial_mode hk) (hs.1 i) hne
      simp [Z,h]
    · have : k = 0 := by omega
      simp [Z,this,wave,profile,freq]
  have he (i) (hi : i ∈ F.toFinset) : ‖(S.φ i).f 0‖ ^ 2 = ∑ k ∈ K, Z i k := by
    by_cases h : ∃ k : ℕ, 1 ≤ k ∧ S.μ i = freq k ^ 2
    · obtain ⟨k,hk,hi'⟩ := h
      have hm : ScalarMode U (frontier U) 0 (freq k ^ 2) (S.φ i) := hi' ▸ hs.1 i
      have hk' : k ∈ K := (hK k hk).mpr (by rw [← hi']; exact F.mem_toFinset.mp hi)
      rw [Finset.sum_eq_single_of_mem k hk' (fun j _ hj =>
        hz i j (by rw [hi']; exact freq_sq_strict.injective.ne hj)),mode_center hk hm]
      unfold Z
      rw [norm_mul,mul_pow,← pair_swap U (S.φ i).f (wave k),RCLike.norm_conj]
    · have hne (k : ℕ) (hk : 1 ≤ k) : S.μ i ≠ freq k ^ 2 := fun h' => h ⟨k,hk,h'⟩
      have h0 := center_of_radial_orthogonal (hs.1 i).1.1.1 (hs.1 i).2.1.continuousOn
        (fun k hk => mode_orthogonal (hs.1 i) (radial_mode hk) (hne k hk))
      rw [h0,norm_zero,zero_pow (by decide)]
      symm
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk : 1 ≤ k
      · exact hz i k (hne k hk).symm
      · have : k = 0 := by omega
        simp [Z,this,wave,profile,freq]
  rw [diagonal_finite _ _ _ F,Finset.sum_congr rfl he,Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases hk' : 1 ≤ k
  · have hF (i) (hi : S.μ i = freq k ^ 2) : i ∈ F.toFinset := by
      apply F.mem_toFinset.mpr
      change c.test (S.μ i) (t ^ 2)
      rw [hi]
      exact (hK k hk').mp hk
    have ha : (∑ i ∈ F.toFinset, ‖pair U (wave k) (S.φ i).f‖ ^ 2) = 1 :=
      (mode_parseval hs (radial_mode hk') _ hF).trans (wave_mass hk')
    unfold Z
    rw [← Finset.sum_mul,ha,one_mul,wave_zero,freq]
    have := pi_pos
    field_simp
  · have : k = 0 := by omega
    simp [Z,this,wave,profile,freq]

theorem center_exact (hs : BasisFor U (frontier U) 0 S) (c : Cut) (k : ℕ) :
    diagonal S c (freq k) 0 = radial c k := by
  apply center_sum hs
  intro j _
  cases c
  · simp [Cut.test,freq_sq_strict.le_iff_le]
  · simp [Cut.test,freq_sq_strict.lt_iff_lt]

theorem center_remainders (hs : BasisFor U (frontier U) 0 S) (k : ℕ) :
    diagonal S .closed (freq k) 0 - a 3 * freq k ^ 3 =
      freq k ^ 2 / (4 * π) + freq k / 12 ∧
    diagonal S .strict (freq k) 0 - a 3 * freq k ^ 3 =
      -(freq k ^ 2 / (4 * π)) + freq k / 12 ∧
    diagonal S .closed (freq k) 0 - diagonal S .strict (freq k) 0 =
      freq k ^ 2 / (2 * π) := by
  rw [center_exact hs,center_exact hs]
  exact ⟨radial_closed k,radial_strict k,radial_jump k⟩


theorem center_count (hs : BasisFor U (frontier U) 0 S) {t : ℝ} (ht : 0 ≤ t) :
    diagonal S .closed t 0 = π / 2 * ∑ j ∈ Finset.range (⌊t / π⌋₊ + 1), (j : ℝ) ^ 2 := by
  apply center_sum hs
  intro j hj
  rw [Finset.mem_range,Nat.lt_succ_iff,Nat.le_floor_iff (by positivity),
    le_div_iff₀ pi_pos]
  exact (sq_le_sq₀ (freq_pos hj).le ht).symm

theorem center_count_strict (hs : BasisFor U (frontier U) 0 S) {t : ℝ} (ht : 0 ≤ t) :
    diagonal S .strict t 0 = π / 2 * ∑ j ∈ Finset.range ⌈t / π⌉₊, (j : ℝ) ^ 2 := by
  apply center_sum hs
  intro j hj
  rw [Finset.mem_range,Nat.lt_ceil,lt_div_iff₀ pi_pos]
  exact (sq_lt_sq₀ (freq_pos hj).le ht).symm

end Weyl.Ball
