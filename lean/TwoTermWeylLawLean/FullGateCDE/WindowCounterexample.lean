module
public import TwoTermWeylLawLean.SystemDerivations.PointWindows
public import TwoTermWeylLawLean.R6Natural
public import TwoTermWeylLawLean.ShortTimeWiring.ComponentPackets
public import TwoTermWeylLawLean.ShortTimeWiring.RobinAndSystemsC

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Metric
open scoped Topology Classical

namespace Weyl.WindowExample
open SystemDerivations Window Dyn

def root (index : ℕ) : ℝ := ((index : ℝ) + 1) ^ (1 / 3 : ℝ)

theorem root_nonneg (index : ℕ) : 0 ≤ root index := by unfold root; positivity

theorem root_cube (index : ℕ) : root index ^ 3 = (index : ℝ) + 1 := by
  unfold root
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

def shifted (index : ℕ) := (index : ℝ) + 1 + root index

theorem above (index : ℕ) : (index : ℝ) + 1 ≤ shifted index := le_add_of_nonneg_right (root_nonneg _)

theorem discrete : Tendsto shifted atTop atTop :=
  tendsto_atTop_mono (fun index => (lt_add_one _).le.trans (above index)) tendsto_natCast_atTop_atTop

def model : Spectrum 2 where
  μ := shifted
  φ _ := ⟨fun _ => (Real.sqrt (a 2) : ℂ), 0, 0⟩

theorem modulus (index : ℕ) (location : V 2) : ‖(model.φ index).f location‖ ^ 2 = a 2 := by
  simp only [model, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (Packets.coefficient_pos 2).le]

theorem subset (cut : Cut) (t : ℝ) : below model cut t ⊆ ↑(Finset.range ⌊t ^ 2⌋₊) := by
  intro index hi
  have low : shifted index ≤ t ^ 2 := by
    change cut.test (shifted index) _ at hi
    cases cut <;> first | exact hi | exact le_of_lt hi
  exact Finset.mem_range.mpr (Nat.le_floor (by simpa using (above index).trans low :
    ((index + 1 : ℕ) : ℝ) ≤ _))

theorem finite (cut : Cut) (t : ℝ) : (below model cut t).Finite :=
  (Finset.range ⌊t ^ 2⌋₊).finite_toSet.subset (subset cut t)

theorem size_bound (cut : Cut) : ∀ᶠ t : ℝ in atTop,
    |((below model cut t).ncard : ℝ) - t ^ 2| / t ≤ 3 / Real.log t := by
  filter_upwards [eventually_ge_atTop (Real.exp 2),
    (isLittleO_log_rpow_rpow_atTop 3 (show (0 : ℝ) < 1 by norm_num)).bound one_pos] with t high limit
  have ht := (Real.exp_pos _).trans_le high
  have hl : 0 < Real.log t := Real.log_pos ((Real.one_lt_exp_iff.mpr (by norm_num)).trans_le high)
  have cubed : Real.log t ^ 3 ≤ t := by
    simpa [Real.rpow_ofNat, Real.norm_eq_abs, abs_of_pos ht, abs_of_pos hl] using limit
  have big : t ^ 2 ≤ (t / Real.log t) ^ 3 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left cubed (sq_nonneg t)).trans_eq (by ring)
  let selected := below model cut t
  have sub := subset cut t
  have upper : (selected.ncard : ℝ) ≤ t ^ 2 := by
    have card : selected.ncard ≤ ⌊t ^ 2⌋₊ := by simpa using Set.ncard_le_ncard sub (Finset.finite_toSet _)
    exact (Nat.cast_le.mpr card).trans (Nat.floor_le (sq_nonneg _))
  let start := t ^ 2 - t / Real.log t - 1
  have included : ↑(Finset.range ⌊start⌋₊) ⊆ selected := by
    intro index hi
    have le : (index : ℝ) + 1 ≤ start := by
      simpa using (Nat.le_floor_iff' (Nat.succ_ne_zero index)).mp (Finset.mem_range.mp hi)
    have hx : (index : ℝ) + 1 ≤ t ^ 2 := by unfold start at le; linarith [div_pos ht hl]
    have small := (pow_le_pow_iff_left₀ (root_nonneg index) (div_pos ht hl).le (by decide : 3 ≠ 0)).mp
      (by rw [root_cube]; exact hx.trans big)
    have low : shifted index < t ^ 2 := by unfold start at le; unfold shifted; linarith
    change cut.test (shifted index) _
    cases cut <;> first | exact low | exact low.le
  have lower : ⌊start⌋₊ ≤ selected.ncard := by simpa using Set.ncard_le_ncard included (finite cut t)
  have near := (Nat.lt_floor_add_one start).trans_le (add_le_add_left (Nat.cast_le.mpr lower) 1)
  have one : 1 ≤ t / Real.log t := (one_le_div hl).mpr (Real.log_le_self ht.le)
  change |(selected.ncard : ℝ) - t ^ 2| / t ≤ _
  rw [abs_of_nonpos (sub_nonpos.mpr upper), div_le_iff₀ ht, show 3 / Real.log t * t =
    3 * (t / Real.log t) by ring]
  unfold start at near
  linarith

theorem joint (cut : Cut) (location : V 2) : JointLocalLimit model cut location := by
  let top : Filter (ℝ × V 2) := atTop ×ˢ 𝓝 location
  have small : Tendsto (fun pair : ℝ × V 2 => a 2 * (3 / Real.log pair.1)) top (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := a 2)).mul
      ((tendsto_const_nhds (x := (3 : ℝ))).div_atTop (Real.tendsto_log_atTop.comp
        (show Tendsto Prod.fst top atTop from tendsto_fst)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x := (0 : ℝ))) small ?_ ?_
  · filter_upwards [tendsto_fst.eventually (eventually_gt_atTop (0 : ℝ))] with pair ht
    exact div_nonneg (abs_nonneg _) (pow_nonneg ht.le _)
  filter_upwards [tendsto_fst.eventually (size_bound cut)] with pair estimate
  have eq : diagonal model cut pair.1 pair.2 = a 2 * (below model cut pair.1).ncard := by
    rw [diagonal_finite _ _ _ (finite cut pair.1), Set.ncard_eq_toFinset_card _ (finite cut pair.1)]
    simp [modulus, mul_comm]
  simp only [eq, ← mul_sub, abs_mul, abs_of_pos (Packets.coefficient_pos 2), Nat.reduceSub, pow_one,
    mul_div_assoc]
  exact mul_le_mul_of_nonneg_left estimate (Packets.coefficient_pos 2).le

theorem sharp_bound (Ω : Set (V 2)) (β : ℝ) (cut : Cut) :
    InfimumBound 2 (fun t => traceAt shifted (fun _ => 1) cut t - 1 * t ^ 2 - 0 * t ^ (2 - 1 : ℕ))
      (dynamicCost Ω β) := by
  refine ⟨3, by norm_num, ?_⟩
  filter_upwards [size_bound cut, eventually_ge_atTop (Real.exp 2)] with t estimate high
  simp only [normalized, zero_mul, sub_zero, Nat.reduceSub, pow_one, one_mul, unit_trace, count, mul_one]
  refine estimate.trans ?_
  rw [← mul_one_div]
  exact mul_le_mul_of_nonneg_left (ShortTime.one_div_log_le_dynamicInf Ω β high) (by norm_num)

theorem reflected_sum {short left right : ℝ} (hs : 0 < short) (le : right ≤ -left) :
    FT short left + FT short right ≤ 1 := by
  have upper : FT short right ≤ FT short (-left) := setIntegral_mono_set
    (kT_integrable hs).integrableOn (Eventually.of_forall (kT_nonneg hs.le))
    (Eventually.of_forall fun _ hi => le_trans hi le)
  have eq := integral_comp_neg_Iic (-left) (kT short)
  simp only [kT_even, neg_neg] at eq
  refine (add_le_add_right upper _).trans_eq ?_
  rw [FT, FT, eq, ← compl_Iic, integral_add_compl measurableSet_Iic (kT_integrable hs), kT_integral hs]

theorem loss_small {t : ℝ} (ht : 1 ≤ t) : Budget.loss t ≤ 4 / Real.sqrt t := by
  have hp := zero_lt_one.trans_le ht
  have root := Real.sqrt_pos.mpr hp
  have log := Real.log_le_sub_one_of_pos root
  rw [Real.log_sqrt hp.le] at log
  have upper : 1 + Real.log t ≤ 3 * Real.sqrt t := by linarith
  rw [Budget.loss, Real.sqrt_inv, Real.log_inv, abs_neg, abs_of_nonneg (Real.log_nonneg ht),
    show 4 / Real.sqrt t = (Real.sqrt t)⁻¹ + 3 / Real.sqrt t by ring]
  apply add_le_add_right
  rw [inv_mul_eq_div, div_le_div_iff₀ hp root]
  nlinarith [mul_le_mul_of_nonneg_right upper root.le, Real.sq_sqrt hp.le]

theorem smooth_upper {t short bulk : ℝ} (ht : 0 < t) (hs : 0 < short) (hb : 0 < bulk)
    (indices : Finset ℕ) (number : ℕ)
    (high : ∀ index, number ≤ index → 2 * t ^ 2 ≤ shifted index)
    (pairs : ∀ index < number, 2 * t ^ 2 ≤ shifted index + shifted (number - 1 - index)) :
    2 * timePrimitive shifted t indices (damp 2 shifted (fun _ => bulk) t) short ≤
      number * (bulk / t) := by
  let term := fun index => FT short (t - t⁻¹ * shifted index) * (taper 2 t (shifted index) * bulk)
  have pos (index) : 0 ≤ term index := mul_nonneg (FT_nonneg hs.le _)
    (mul_nonneg (div_nonneg (Real.smoothTransition.nonneg _) (by positivity)) hb.le)
  have low (index) : term index ≤ FT short (t - t⁻¹ * shifted index) * (bulk / t) := by
    apply mul_le_mul_of_nonneg_left _ (FT_nonneg hs.le _)
    simp only [taper, Nat.reduceSub, pow_one, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left hb.le (Real.smoothTransition.le_one _)) ht.le
  have part : (∑ index ∈ indices, term index) ≤ ∑ index ∈ Finset.range number, term index := by
    have eq : ∑ index ∈ indices ∩ Finset.range number, term index = ∑ index ∈ indices, term index := by
      apply Finset.sum_subset Finset.inter_subset_left
      intro index hi outside
      have le : number ≤ index := le_of_not_gt fun lt => outside (Finset.mem_inter.mpr ⟨hi,
        Finset.mem_range.mpr lt⟩)
      have large := (le_div_iff₀ (sq_pos_of_pos ht)).mpr (high index le)
      simp [term, taper, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr large)]
    rw [← eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun index _ _ => pos index
  have fold (index : ℕ) (hi : index ∈ Finset.range number) :
      term index + term (number - 1 - index) ≤ bulk / t := by
    have le : t - t⁻¹ * shifted (number - 1 - index) ≤ -(t - t⁻¹ * shifted index) := by
      rw [inv_mul_eq_div, inv_mul_eq_div]
      field_simp
      linarith [pairs index (Finset.mem_range.mp hi)]
    refine (add_le_add (low index) (low _)).trans ?_
    rw [← add_mul]
    exact mul_le_of_le_one_left (by positivity) (reflected_sum hs le)
  have bound := Finset.sum_le_sum fold
  rw [Finset.sum_add_distrib, Finset.sum_range_reflect, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at bound
  rw [timePrimitive_eq hs, two_mul]
  exact (add_le_add part part).trans bound

theorem no_anchor {short bulk : ℝ} (hs : 0 < short) (hb : 0 < bulk) (bound : ℝ) :
    ¬ ∀ᶠ t : ℝ in atTop, ∃ indices,
      |timePrimitive shifted t indices (damp 2 shifted (fun _ => bulk) t) short - bulk * t| ≤
        bound / Real.sqrt t := by
  intro data
  obtain ⟨threshold, high⟩ := eventually_atTop.mp data
  obtain ⟨size, large⟩ := exists_nat_gt (max (max 1 threshold) (2 * bound / bulk))
  obtain ⟨⟨one, aboveThreshold⟩, big⟩ := (max_lt_iff.mp large).imp_left max_lt_iff.mp
  have pos : 0 < (size : ℝ) := by linarith
  let t := (size : ℝ) ^ 6
  let number := 2 * size ^ 12 - size ^ 4
  have largePow : size ^ 4 ≤ size ^ 12 := pow_le_pow_right₀ (by exact_mod_cast one.le) (by decide)
  have len : (number : ℝ) = 2 * (size : ℝ) ^ 12 - (size : ℝ) ^ 4 := by
    unfold number
    rw [Nat.cast_sub (by omega)]
    push_cast; rfl
  have tp : 0 < t := by unfold t; positivity
  obtain ⟨indices, anchor⟩ := high t (aboveThreshold.le.trans (le_self_pow₀ one.le (by decide)))
  have far (index : ℕ) (le : number ≤ index) : 2 * t ^ 2 ≤ shifted index := by
    have length : (size : ℝ) ^ 12 ≤ index := by exact_mod_cast (show size ^ 12 ≤ index by omega)
    have lower : (size : ℝ) ^ 4 ≤ root index := by
      apply (pow_le_pow_iff_left₀ (by positivity) (root_nonneg _) (by decide : 3 ≠ 0)).mp
      rw [root_cube, ← pow_mul]; norm_num; linarith
    unfold shifted t
    linarith [show (number : ℝ) ≤ index from Nat.cast_le.mpr le]
  have pairs (index : ℕ) (hi : index < number) :
      2 * t ^ 2 ≤ shifted index + shifted (number - 1 - index) := by
    let other := number - 1 - index
    have eq : (index : ℝ) + other + 1 = number := by exact_mod_cast (show index + other + 1 = number by omega)
    have length : (size : ℝ) ^ 12 ≤ number := by exact_mod_cast (show size ^ 12 ≤ number by omega)
    have lower : (size : ℝ) ^ 4 ≤ root index + root other := by
      have nn := root_nonneg index
      have nn' := root_nonneg other
      apply (pow_le_pow_iff_left₀ (by positivity) (add_nonneg nn nn') (by decide : 3 ≠ 0)).mp
      rw [← pow_mul]
      norm_num
      linarith [root_cube index, root_cube other, mul_nonneg (sq_nonneg (root index)) nn',
        mul_nonneg nn (sq_nonneg (root other))]
    change _ ≤ shifted index + shifted other
    unfold shifted t
    linarith
  have upper := smooth_upper tp hs hb indices number far pairs
  have lower := (abs_le.mp anchor).1
  have rootEq : Real.sqrt t = (size : ℝ) ^ 3 := by
    unfold t
    rw [show (size : ℝ) ^ 6 = ((size : ℝ) ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [rootEq] at lower
  have le : 2 * (bulk * t - bound / (size : ℝ) ^ 3) ≤ (number : ℝ) * (bulk / t) := by
    linarith only [lower, upper]
  rw [len] at le
  unfold t at le
  field_simp at le
  linarith [(div_lt_iff₀ hb).mp big]

theorem sharp_not_short :
    ∃ values : ℕ → ℝ, (∀ index, 0 < values index) ∧ Tendsto values atTop atTop ∧
      (∀ cut, Tendsto (fun freq => |count values cut 1 freq - freq ^ 2| / freq) atTop (𝓝 0)) ∧
      ∀ short : ℝ, 0 < short → ∀ bound : ℝ, ¬ ∀ᶠ freq in atTop, ∃ indices,
        ShortExpansion 2 values freq indices (damp 2 values (fun _ => 1) freq) short 1 0
          (bound / Real.sqrt freq) := by
  refine ⟨shifted, fun index => lt_of_lt_of_le (by positivity) (above index), discrete, ?_, ?_⟩
  · intro cut
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ)))
      ((tendsto_const_nhds (x := (3 : ℝ))).div_atTop Real.tendsto_log_atTop) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with freq positive
      exact div_nonneg (abs_nonneg _) positive.le
    simp only [count, pow_one, mul_one]
    exact size_bound cut
  intro short positive bound data
  apply no_anchor positive (by norm_num : (0 : ℝ) < 1) bound
  filter_upwards [data, eventually_gt_atTop (0 : ℝ)] with freq raw high
  obtain ⟨indices, expansion⟩ := raw
  exact ⟨indices, by simpa only [add_zero] using expansion.anchor high⟩

theorem no_local_window (Ω : Set (V 2)) (location : V 2) : ¬ LocalWaveAt Ω model location := by
  rintro ⟨short, bound, hs, _, windows⟩
  obtain ⟨_, error, he, _, data⟩ := windows 1 le_rfl ∅
    ⟨isCompact_empty, fun _ hin => (notMem_empty _ hin).elim⟩ _ (lt_add_one _)
  have single : Tendsto (fun t : ℝ => (t, location)) atTop (atTop ×ˢ 𝓝 location) :=
    tendsto_id.prodMk tendsto_const_nhds
  apply no_anchor hs (Packets.coefficient_pos 2) error
  filter_upwards [single.eventually data, eventually_ge_atTop (1 : ℝ)] with t raw ht
  obtain ⟨_, indices, _, anchor, _⟩ := raw
  have eq : weights 2 model.μ t (point model location) = damp 2 shifted (fun _ => a 2) t := by
    funext index
    simp only [weights, point, modulus, damp]; rfl
  rw [eq] at anchor
  exact ⟨indices, anchor.trans (div_le_div_of_nonneg_left he.le
    (Real.sqrt_pos.mpr (zero_lt_one.trans_le ht)) (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩))⟩

theorem not_reversible (Ω : Set (V 2)) :
    ∃ spectrum : Spectrum 2, (∀ index, 0 < spectrum.μ index) ∧ Tendsto spectrum.μ atTop atTop ∧
      (∀ cut location, JointLocalLimit spectrum cut location) ∧
      ∀ location, ¬ LocalWaveAt Ω spectrum location :=
  ⟨model, fun index => lt_of_lt_of_le (by positivity) (above index), discrete, joint, no_local_window Ω⟩

theorem component_not_reversible (Ω : Set (V 2)) :
    ∃ μ : ℕ → ℝ, (∀ index, 0 < μ index) ∧ Tendsto μ atTop atTop ∧
      (∀ β cut, InfimumBound 2 (fun t => traceAt μ (fun _ => 1) cut t - 1 * t ^ 2 - 0 * t ^ (2 - 1 : ℕ))
        (dynamicCost Ω β)) ∧ ∀ β packets, ¬ ComponentWaves Ω μ (fun _ => 1) packets 1 0 β := by
  refine ⟨shifted, fun index => lt_of_lt_of_le (by positivity) (above index), discrete, sharp_bound Ω, ?_⟩
  rintro β packets ⟨short, bound, scale, minimum, hs, hb, _, data⟩
  apply no_anchor hs (by norm_num : (0 : ℝ) < 1) (bound * 4)
  filter_upwards [data, eventually_ge_atTop (1 : ℝ)] with t raw ht
  obtain ⟨indices, _, expansion, _⟩ := raw
  have anchor := expansion.anchor (zero_lt_one.trans_le ht)
  rw [add_zero] at anchor
  refine ⟨indices, anchor.trans ?_⟩
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (loss_small ht) hb.le

end Weyl.WindowExample
