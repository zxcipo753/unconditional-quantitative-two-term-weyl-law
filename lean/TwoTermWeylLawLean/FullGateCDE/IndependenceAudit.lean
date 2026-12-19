module

public import TwoTermWeylLawLean.FullGateCDE.FullSpecs
public import TwoTermWeylLawLean.FullGateCDE.WindowCounterexample

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace Topology ENNReal

namespace Weyl.IndependenceAudit

open SystemDerivations ShortTime Upgrade58

theorem coefficient_does_not_determine_channel {d : ℕ} (hd : 2 ≤ d) (α : ℝ) :
    ∃ correct wrong : Shift d,
      (bending d α true false).solves correct ∧ ¬ (bending d α true false).solves wrong ∧
      correct.integral 2 = -b d ∧ wrong.integral 2 = correct.integral 2 := by
  refine ⟨⟨fun _ => 0, 0⟩, ⟨fun _ => Real.pi, 1⟩, solve_value d α, ?_, value_integral hd, ?_⟩
  · intro solves
    have phase := solves.2.2.2 0 (mem_ball_self one_pos)
    simp only [bending, twoRows, Bool.false_eq_true, ite_false, one_mul, mem_Icc] at phase
    linarith [phase.1.2, Real.pi_pos]
  · simp only [Shift.integral, one_ne_zero, ite_false, Real.one_rpow, ite_true, setIntegral_const,
      smul_eq_mul, integral_zero]
    field_simp [Real.pi_ne_zero]
    ring

/-- On the unit 3-ball `Ball.U`, the outward unit normal at any boundary point `y ∈ frontier Ball.U`
equals `y` itself (`normal Ball.U y = y`). -/
lemma ball_normal_eq_self {y : V 3} (hy : y ∈ frontier Ball.U) : normal Ball.U y = y := by
  have hy_norm : ‖y‖ = 1 := by simpa [Ball.U, frontier_ball, mem_sphere] using hy
  have hy_ne : y ≠ 0 := by intro h; simp [h] at hy_norm
  have hopen : IsOpen ({0}ᶜ : Set (V 3)) := isClosed_singleton.isOpen_compl
  have heq : sd Ball.U =ᶠ[𝓝 y] fun x : V 3 => 1 - ‖x‖ :=
    Filter.eventually_of_mem (hopen.mem_nhds hy_ne) fun x hx => Ball.signed_distance hx
  have hgrad : gradient (sd Ball.U) y = -y := by
    have hsq := (hasFDerivAt_id (𝕜 := ℝ) y).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) y)
    have hsq_eq : (fun x : V 3 => Real.sqrt ⟪x, x⟫) = fun x : V 3 => ‖x‖ := by
      funext x; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg x)]
    have hrt := Real.hasDerivAt_sqrt (x := ⟪y, y⟫)
      (by rw [real_inner_self_eq_norm_sq, hy_norm]; norm_num)
    have hnorm_fd : HasFDerivAt (fun x : V 3 => ‖x‖) (innerSL ℝ y) y := by
      rw [← hsq_eq]
      have hc := HasDerivAt.comp_hasFDerivAt (f := fun t : V 3 => ⟪id t, id t⟫) y hrt hsq
      refine hc.congr_fderiv ?_
      ext v
      simp [hy_norm, fderivInnerCLM_apply, real_inner_comm]
      ring
    have hsub_fd : HasFDerivAt (fun x : V 3 => (1 : ℝ) - ‖x‖)
        ((InnerProductSpace.toDual ℝ (V 3)) (-y)) y := by
      have h1 := (hasFDerivAt_const (1 : ℝ) y).sub hnorm_fd
      convert h1 using 1
      ext v
      simp [InnerProductSpace.toDual_apply_apply]
    simpa using (hsub_fd.hasGradientAt.congr_of_eventuallyEq heq).gradient
  unfold normal
  rw [hgrad, neg_neg]

/-- Every regular billiard orbit starting at the center `0 ∈ Ball.U` hits the unit sphere
orthogonally at `t = 1`, reflects to `-v`, and returns to `0` at arclength `s = 2`! -/
lemma ball_center_regular_returns_at_two {v : Dir 3} {o : Orbit 3}
    (ho : Regular Ball.U (0, v) o) :
    o.t 1 = 1 ∧ o.t 2 = 3 ∧ o.atFlight 1 2 = 0 := by
  have hv1 : ‖v.val‖ = 1 := by simp
  have ht0_neg : o.t 0 < 0 := ho.2.1
  have ht1_pos : 0 < o.t 1 := ho.2.2.1
  have hf0 : o.atFlight 0 0 = 0 := ho.2.2.2.1
  have hu0 : o.u 0 = v.val := ho.2.2.2.2.1
  have hmono : StrictMono o.t := ho.2.2.2.2.2.1
  have hstep0 := ho.2.2.2.2.2.2.2.2 0
  have hstep1 := ho.2.2.2.2.2.2.2.2 1
  have hstep2 := ho.2.2.2.2.2.2.2.2 2
  have hy0_eq : o.y 0 = (o.t 0) • v.val := by
    unfold Orbit.atFlight at hf0
    rw [zero_sub, hu0, neg_smul] at hf0
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hf0)
  have hat0 : ∀ s : ℝ, o.atFlight 0 s = s • v.val := fun s => by
    unfold Orbit.atFlight
    rw [hy0_eq, hu0, ← add_smul, add_sub_cancel]
  have hy1_eq : o.y 1 = (o.t 1) • v.val := by
    have h1 := hstep0.2.2.2.2.1
    rw [show (0 : ℤ) + 1 = 1 by norm_num, hat0] at h1
    exact h1.symm
  have hy1_fr : o.y 1 ∈ frontier Ball.U := hstep1.1
  have ht1_eq : o.t 1 = 1 := by
    have hnorm : ‖o.y 1‖ = 1 := by simpa [Ball.U, frontier_ball, mem_sphere] using hy1_fr
    rw [hy1_eq, norm_smul, Real.norm_eq_abs, abs_of_pos ht1_pos, hv1, mul_one] at hnorm
    exact hnorm
  have hy1_v : o.y 1 = v.val := by rw [hy1_eq, ht1_eq, one_smul]
  have hu1 : o.u 1 = -v.val := by
    have href := hstep1.2.2.2.1
    rw [show (1 : ℤ) - 1 = 0 by norm_num, hu0, ball_normal_eq_self hy1_fr, hy1_v] at href
    unfold reflect at href
    rw [real_inner_self_eq_norm_sq, hv1, one_pow, mul_one] at href
    rw [href]; module
  have hat1 : ∀ s : ℝ, o.atFlight 1 s = (2 - s) • v.val := fun s => by
    unfold Orbit.atFlight
    rw [hy1_v, ht1_eq, hu1, smul_neg]
    module
  have hy2_eq : o.y 2 = (2 - o.t 2) • v.val := by
    have h2 := hstep1.2.2.2.2.1
    rw [show (1 : ℤ) + 1 = 2 by norm_num, hat1] at h2
    exact h2.symm
  have ht2_gt : 1 < o.t 2 := by
    rw [← ht1_eq]; exact hmono (by norm_num : (1 : ℤ) < 2)
  have ht2_eq : o.t 2 = 3 := by
    have hnorm : ‖o.y 2‖ = 1 := by simpa [Ball.U, frontier_ball, mem_sphere] using hstep2.1
    rw [hy2_eq, norm_smul, Real.norm_eq_abs, hv1, mul_one] at hnorm
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hnorm with h | h <;> linarith
  refine ⟨ht1_eq, ht2_eq, ?_⟩
  rw [hat1, sub_self, zero_smul]

theorem ball_center_nonLooping_empty {T : ℝ} (hT : 1 ≤ T) {B : Set (Dir 3)}
    (hB : NonLoopingAt Ball.U 0 B T) : B = ∅ := by
  ext v
  simp only [mem_empty_iff_false, iff_false]
  intro hv
  obtain ⟨o, ho, hno⟩ := (hB.2 v hv).1
  obtain ⟨ht1, ht2, hret⟩ := ball_center_regular_returns_at_two ho
  exact hno 1 2 (by norm_num) (by linarith) (by simp [ht1]) (by norm_num [ht2]) hret

open Window

theorem direction_mass : 0 < (directions 3).real univ := by
  unfold directions
  have : NeZero (volume : Measure (V 3)).toSphere := ⟨Measure.toSphere_ne_zero _⟩
  exact measureReal_univ_pos

theorem center_not_qualifying : ¬ QualifyingPoint Ball.U 0 := by
  intro qualifies
  obtain ⟨good, regular, small⟩ := exists_nonLooping_compact_of_qualifying
    (T := 1) Ball.unit_domain qualifies direction_mass
  rw [ball_center_nonLooping_empty le_rfl regular, compl_empty] at small
  exact lt_irrefl _ small

def FixedShort (spectrum : Spectrum 3) : Prop :=
  ∃ short bound : ℝ, 0 < short ∧ 0 < bound ∧ ∀ᶠ pair : ℝ × V 3 in atTop ×ˢ 𝓝 0,
    ∃ indices, Covers spectrum.μ pair.1 indices ∧
      |timePrimitive spectrum.μ pair.1 indices (weights 3 spectrum.μ pair.1 (point spectrum pair.2))
        short - a 3 * pair.1| ≤ bound / pair.1 ∧
      Density spectrum.μ pair.1 indices (weights 3 spectrum.μ pair.1 (point spectrum pair.2)) short bound

theorem density_mono {μ weight : ℕ → ℝ} {t short small big : ℝ} {indices : Finset ℕ}
    (data : Density μ t indices weight short small) (le : small ≤ big) :
    Density μ t indices weight short big :=
  ⟨data.positive, data.budget.trans le, data.nonneg,
    data.mass.trans (mul_le_mul_of_nonneg_right le (sq_nonneg _)), fun center inside =>
      (data.wave center inside).trans (mul_le_mul_of_nonneg_right le data.positive.le)⟩

theorem density_total {μ : ℕ → ℝ} {t short small big : ℝ} {indices : Finset ℕ}
    {left right : ℕ → ℂ} (ht : 0 < t)
    (minus : Density μ t indices (weights 3 μ t (left - right)) short small)
    (plus : Density μ t indices (weights 3 μ t (left + right)) short big) :
    Density μ t indices (weights 3 μ t left) short (small + big) := by
  have pos (index) : 0 ≤ taper 3 t (μ index) :=
    div_nonneg (Real.smoothTransition.nonneg _) (by positivity)
  have terms (index) : weights 3 μ t left index ≤ weights 3 μ t (left - right) index +
      weights 3 μ t (left + right) index := by
    simp only [weights, Pi.sub_apply, Pi.add_apply, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (pos index)
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im]
    nlinarith [sq_nonneg (left index).re, sq_nonneg (left index).im,
      sq_nonneg (right index).re, sq_nonneg (right index).im]
  refine ⟨plus.positive, add_nonneg minus.budget plus.budget,
    fun index _ => mul_nonneg (pos index) (sq_nonneg _), ?_, ?_⟩
  · refine (Finset.sum_le_sum fun index _ => terms index).trans ?_
    rw [Finset.sum_add_distrib, add_mul]
    exact add_le_add minus.mass plus.mass
  · intro center inside
    rw [timeDensity_eq plus.positive]
    refine (Finset.sum_le_sum fun index _ => mul_le_mul_of_nonneg_left (terms index)
      (Dyn.kT_nonneg plus.positive.le (center - t⁻¹ * μ index))).trans ?_
    simp only [mul_add, Finset.sum_add_distrib, add_mul]
    exact add_le_add (minus.density center inside) (plus.density center inside)

theorem center_iff_short (spectrum : Spectrum 3) : LocalWaveAt Ball.U spectrum 0 ↔ FixedShort spectrum := by
  constructor
  · rintro ⟨short, bound, hs, hb, windows⟩
    let tolerance := (directions 3).real (∅ : Set (Dir 3))ᶜ + 1
    have hp : 0 < tolerance := add_pos_of_nonneg_of_pos measureReal_nonneg one_pos
    obtain ⟨_, error, he, _, data⟩ := windows 1 le_rfl ∅
      ⟨isCompact_empty, fun _ hin => (notMem_empty _ hin).elim⟩ tolerance (lt_add_one _)
    refine ⟨short, error + (bound * tolerance + bound), hs, by positivity, ?_⟩
    filter_upwards [data, tendsto_fst.eventually (eventually_gt_atTop (0 : ℝ))] with pair raw ht
    obtain ⟨_, indices, cover, anchor, _, _, minus, plus⟩ := raw
    exact ⟨indices, cover, anchor.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right
      (by positivity)) ht.le), density_mono (density_total ht minus plus) (le_add_of_nonneg_left he.le)⟩
  rintro ⟨short, bound, hs, hb, data⟩
  let total := (directions 3).real univ
  have hp : 0 < total := direction_mass
  let cost := bound + bound / total
  have bigger : bound ≤ cost := le_add_of_nonneg_right (by positivity)
  have hc : 0 < cost := hb.trans_le bigger
  let aperture : Aperture 3 := ⟨0, contDiff_const, by simp, by simp, 1 / 2, by norm_num⟩
  have zero (pos : V 3) (t : ℝ) : aperture.source Ball.U spectrum pos t = 0 := by
    funext index
    simp [Aperture.source, aperture]
  refine ⟨short, cost, hs, hc, ?_⟩
  intro horizon hh good regular tolerance wide
  rw [ball_center_nonLooping_empty hh regular, compl_empty] at wide
  have ht : bound ≤ cost * tolerance := by
    have lower : bound / total ≤ cost := le_add_of_nonneg_left hb.le
    exact ((div_le_iff₀ hp).mp lower).trans (mul_le_mul_of_nonneg_left wide.le hc.le)
  refine ⟨aperture, bound, hb, by simp [ball_center_nonLooping_empty hh regular], ?_⟩
  filter_upwards [data, tendsto_snd.eventually (ball_mem_nhds (0 : V 3) (by norm_num : (0 : ℝ) < 1 / 2)),
    tendsto_fst.eventually (eventually_gt_atTop (0 : ℝ))] with pair raw near large
  obtain ⟨indices, cover, anchor, density⟩ := raw
  have horizonPos := zero_lt_one.trans_le hh
  dsimp only
  rw [zero, sub_zero, add_zero]
  refine ⟨?_, indices, cover, anchor, ?_, ?_, density_mono density ht, density_mono density bigger⟩
  · intro pos inside
    change dist pos pair.2 < 1 / 2 at inside
    change dist pair.2 0 < 1 / 2 at near
    change dist pos 0 < 1
    linarith [dist_triangle pos pair.2 0]
  · simp [timeChange_eq horizonPos hs, moment, weights, (div_pos hb large).le]
  · refine ⟨horizonPos, by positivity, by simp [weights], ?_, ?_⟩
    · simp only [weights, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, Finset.sum_const_zero]
      positivity
    · intro center inside
      rw [timeDensity_eq horizonPos]
      simp only [weights, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, Finset.sum_const_zero]
      positivity

theorem center_from_fixed_short (parametrix : ∀ spectrum, BasisFor Ball.U (frontier Ball.U) 0 spectrum →
    FixedShort spectrum) : ∃ spectrum, BasisFor Ball.U (frontier Ball.U) 0 spectrum ∧
    LocalWaveAt Ball.U spectrum 0 ∧ ∀ cut, ¬ LocalLaw spectrum cut 0 := by
  obtain ⟨spectrum, basis⟩ := Upgrade58.ball_center.1
  exact ⟨spectrum, basis, (center_iff_short spectrum).mpr (parametrix spectrum basis),
    fun cut => ((Upgrade58.ball_center.2 spectrum basis).1 cut).1⟩

theorem ball_same_basis (geometry : TheoremA) (waves : LocalWaveParametrix) :
    ∃ spectrum : Spectrum 3, BasisFor Ball.U (frontier Ball.U) 0 spectrum ∧
      (∀ location ∈ Ball.U, LocalWaveAt Ball.U spectrum location) ∧
      (∃ location, QualifyingPoint Ball.U location) ∧
      (∀ location, QualifyingPoint Ball.U location → ∀ cut,
        JointLocalLimit spectrum cut location ∧ LocalLaw spectrum cut location) ∧
      LocalWaveAt Ball.U spectrum 0 ∧ ¬ QualifyingPoint Ball.U 0 ∧
      (∀ cut, ¬ LocalLaw spectrum cut 0 ∧ maximal spectrum cut 0 = ⊤) := by
  obtain ⟨spectrum, basis⟩ := Upgrade58.ball_center.1
  have localData := waves 3 Ball.U Ball.unit_domain (frontier Ball.U)
    (pure_partition Ball.U .dirichlet) 0 contDiff_const spectrum basis
  have failure := (Upgrade58.ball_center.2 spectrum basis).1
  have joint (location) (hx : QualifyingPoint Ball.U location) (cut : Cut) :=
    (localData location hx.1).joint Ball.unit_domain cut hx
  refine ⟨spectrum, basis, localData, ?_, fun location hx cut =>
    ⟨joint location hx cut, localLaw_of_jointLocalLimit (joint location hx cut)⟩,
    localData 0 (mem_ball_self one_pos), center_not_qualifying, failure⟩
  have pos : dx Ball.U univ ≠ 0 := by
    rw [dx, Measure.restrict_apply_univ]
    exact (measure_ball_pos volume _ zero_lt_one).ne'
  have : NeZero (dx Ball.U) := ⟨fun eq => pos (by rw [eq]; rfl)⟩
  exact (ae_qualifyingPoint_of_A geometry Ball.unit_domain).exists

theorem ball_local_and_failure (inputs : LocalAndGeometricInterfaces) :
    LocalE Ball.U ∧ ∃ spectrum : Spectrum 3, BasisFor Ball.U (frontier Ball.U) 0 spectrum ∧
      (∀ location ∈ Ball.U, LocalWaveAt Ball.U spectrum location) ∧
      (∃ location, QualifyingPoint Ball.U location ∧ ∀ cut, LocalLaw spectrum cut location) ∧
      (∀ cut, ¬ LocalLaw spectrum cut 0) := by
  have geometry := theoremA_of_billiardObstruction inputs.billiardObstruction
  obtain ⟨spectrum, basis, data, ⟨location, hx⟩, joint, _, _, failure⟩ :=
    ball_same_basis geometry inputs.pointWindows
  exact ⟨localE_of_A_and_local_inputs geometry inputs.puncturedWaveDecay inputs.weightedPackets
      inputs.boundaryShortTimeDensity inputs.pointWindows Ball.unit_domain,
    spectrum, basis, data, ⟨location, hx, fun cut => (joint location hx cut).2⟩,
    fun cut => (failure cut).1⟩

theorem ball_center_maximal_infinite_separation :
    Spectral Ball.U (frontier Ball.U) 0 fun S => ∀ c, ¬ LocalLaw S c 0 ∧ maximal S c 0 = ⊤ :=
  ⟨Upgrade58.ball_center.1, fun S hS => (Upgrade58.ball_center.2 S hS).1⟩

theorem sharpIndex_strictly_improves_alternative {d : ℕ} (hd : 2 ≤ d) :
    Jet.sharpIndex d 2 = 1 ∧ Jet.index d 2 = 2 ∧ Jet.sharpIndex d 2 < Jet.index d 2 := by
  have h1 := Jet.sharpIndex_two hd
  have h2 := Jet.two_index hd
  exact ⟨h1, h2, by omega⟩

end Weyl.IndependenceAudit
