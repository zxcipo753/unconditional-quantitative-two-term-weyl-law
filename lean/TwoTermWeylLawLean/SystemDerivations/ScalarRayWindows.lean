module
public import TwoTermWeylLawLean.HigherLaws
public import TwoTermWeylLawLean.FlowVolume
public import TwoTermWeylLawLean.Reduction
public import TwoTermWeylLawLean.ShortTimeWiring.ComponentPackets

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped Classical ContDiff Topology ENNReal

namespace Weyl.SystemDerivations
open Window Dyn

variable {d order : ℕ} {Ω : Set (V d)} {trial : Func d → Prop} {bulk : Func d → ℝ}

structure PrincipalFrame (Ω : Set (V d)) (trial : Func d → Prop) (bulk : Func d → ℝ)
    (order : ℕ) where
  μ : ℕ → ℝ
  mode : ℕ → Func d
  nonneg : ∀ index, 0 ≤ μ index
  discrete : Tendsto μ atTop atTop
  regular : ∀ index, MemLp (mode index) 2 (dx Ω)
  orth : ∀ first second, pair Ω (mode first) (mode second) = if first = second then 1 else 0
  admissible : ∀ {size : ℕ} (labels : Fin size → ℕ) (coeff : Fin size → ℂ),
    trial (∑ slot, coeff slot • mode (labels slot))
  parseval : ∀ field, trial field → HasSum (fun index => ‖pair Ω field (mode index)‖ ^ 2) (mass Ω field)
  formParseval : ∀ field, trial field → HasSum
    (fun index => μ index ^ order * ‖pair Ω field (mode index)‖ ^ 2) (bulk field)

theorem PrincipalFrame.diagonal (frame : PrincipalFrame Ω trial bulk order) {size : ℕ}
    (labels : Fin size → ℕ) (distinct : Function.Injective labels)
    (coeff : Fin size → ℂ) (nonzero : coeff ≠ 0) :
    let field := ∑ slot, coeff slot • frame.mode (labels slot)
    trial field ∧ 0 < mass Ω field ∧ mass Ω field = ∑ slot, ‖coeff slot‖ ^ 2 ∧
      bulk field = ∑ slot, frame.μ (labels slot) ^ order * ‖coeff slot‖ ^ 2 := by
  intro field
  have valid : trial field := frame.admissible labels coeff
  have transform (index : ℕ) : pair Ω field (frame.mode index) =
      ∑ slot, coeff slot * (if labels slot = index then 1 else 0) := by
    unfold field
    rw [Clamped.pair_sum (frame.regular index) _ (fun slot => frame.regular (labels slot))]
    simp only [frame.orth]
  have entry (slot) : pair Ω field (frame.mode (labels slot)) = coeff slot := by
    rw [transform, Finset.sum_eq_single_of_mem slot (Finset.mem_univ _)]
    · simp
    intro other _ different
    rw [ite_eq_right (fun equality => different (distinct equality)), mul_zero]
  have outside (index) (miss : index ∉ Finset.univ.image labels) : pair Ω field (frame.mode index) = 0 := by
    rw [transform]
    exact Finset.sum_eq_zero fun slot member => by
      rw [ite_eq_right (fun equality => miss (Finset.mem_image.mpr ⟨slot, member, equality⟩)), mul_zero]
  have norm : mass Ω field = ∑ slot, ‖coeff slot‖ ^ 2 := by
    rw [← (frame.parseval field valid).tsum_eq,
      tsum_eq_sum (s := Finset.univ.image labels) (fun index miss => by simp [outside index miss]),
      Finset.sum_image distinct.injOn]
    simp only [entry]
  refine ⟨valid, ?_, norm, ?_⟩
  · obtain ⟨slot, active⟩ := Function.ne_iff.mp nonzero
    rw [norm]
    exact (sq_pos_of_pos (norm_pos_iff.mpr active)).trans_le
      (Finset.single_le_sum (f := fun index => ‖coeff index‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ slot))
  rw [← (frame.formParseval field valid).tsum_eq,
    tsum_eq_sum (s := Finset.univ.image labels) (fun index miss => by simp [outside index miss]),
    Finset.sum_image distinct.injOn]
  simp only [entry]

theorem PrincipalFrame.gap (frame : PrincipalFrame Ω trial bulk order) (higher : order ≠ 0)
    (threshold : ℝ) (nonneg : 0 ≤ threshold) (field : Func d) (valid : trial field)
    (positive : 0 < mass Ω field)
    (vanish : ∀ index, frame.μ index ≤ threshold → pair Ω field (frame.mode index) = 0) :
    threshold ^ order * mass Ω field < bulk field := by
  have norm := frame.parseval field valid
  have hit : ∃ index, pair Ω field (frame.mode index) ≠ 0 := by
    by_contra! zero
    apply positive.ne'
    rw [← norm.tsum_eq]
    simp [zero]
  obtain ⟨slot, active⟩ := hit
  have above := lt_of_not_ge fun below => active (vanish slot below)
  have compare (index) : threshold ^ order * ‖pair Ω field (frame.mode index)‖ ^ 2 ≤
      frame.μ index ^ order * ‖pair Ω field (frame.mode index)‖ ^ 2 := by
    rcases le_total (frame.μ index) threshold with low | high
    · simp [vanish index low]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ nonneg high _) (sq_nonneg _)
  exact hasSum_lt compare (i := slot) (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ above nonneg higher)
    (sq_pos_of_pos (norm_pos_iff.mpr active))) (norm.mul_left _) (frame.formParseval field valid)

theorem PrincipalFrame.maximal (frame : PrincipalFrame Ω trial bulk order)
    (higher : order ≠ 0) (smooth : ∀ field, trial field → MemLp field 2 (dx Ω)) (freq : ℝ) :
    IsGreatest (dimensions trial (mass Ω) bulk .closed (freq ^ (2 * order)))
      {index | frame.μ index ≤ freq ^ 2}.ncard := by
  let low := {index | frame.μ index ≤ freq ^ 2}
  have finite : low.Finite := by
    obtain ⟨limit, high⟩ := eventually_atTop.mp
      (frame.discrete.eventually (eventually_gt_atTop (freq ^ 2)))
    exact (Set.finite_lt_nat limit).subset fun index hi =>
      lt_of_not_ge fun large => (high index large).not_ge hi
  rw [pow_mul]
  constructor
  · rw [Set.ncard_eq_toFinset_card _ finite]
    let labels := fun slot => (finite.toFinset.equivFin.symm slot).val
    refine ⟨fun slot => frame.mode (labels slot), fun coeff nonzero => ?_⟩
    obtain ⟨admissible, positive, norm, energy⟩ := frame.diagonal labels
      (Subtype.val_injective.comp finite.toFinset.equivFin.symm.injective) coeff nonzero
    refine ⟨admissible, positive, ?_⟩
    rw [Cut.test, energy, norm, Finset.mul_sum]
    exact Finset.sum_le_sum fun slot _ => mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (frame.nonneg _) (finite.mem_toFinset.mp
        (finite.toFinset.equivFin.symm slot).property) _) (sq_nonneg _)
  rintro size ⟨fields, valid⟩
  have integrable (slot : Fin size) : MemLp (fields slot) 2 (dx Ω) := by
    have member := (valid (Pi.single slot 1) (by
      intro he; simpa using congrFun he slot)).1
    rw [Finset.sum_eq_single slot] at member
    · apply smooth; simpa using member
    · intro other _ different; simp [Pi.single_eq_of_ne different]
    · simp
  let projected := fun slot (index : low) => pair Ω (fields slot) (frame.mode index)
  have independent : LinearIndependent ℂ projected := by
    apply Fintype.linearIndependent_iff.mpr
    intro coeff zero slot
    by_contra nonzero
    obtain ⟨member, positive, estimate⟩ := valid coeff (fun he => nonzero (congrFun he slot))
    apply (frame.gap higher _ (sq_nonneg freq) _ member positive ?_).not_ge estimate
    intro index hi
    rw [Clamped.pair_sum (frame.regular index) fields integrable]
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, projected]
      using congrFun zero (⟨index, hi⟩ : low)
  let := finite.fintype
  simpa only [Module.finrank_pi, Set.fintypeCard_eq_ncard, Fintype.card_fin]
    using independent.fintype_card_le_finrank

def Escaping (Ω : Set (V d)) (kept : Set (State d)) : Prop :=
  IsCompact kept ∧ ∀ state ∈ kept, (∃ orbit, Regular Ω state orbit) ∧ ¬ RegularReturn Ω state

theorem escaping_compact (domain : Domain Ω) (sing : liouville Ω (singular Ω) = 0)
    (returns : liouville Ω {state | RegularReturn Ω state} = 0) {η : ℝ} (pos : 0 < η) :
    ∃ kept, Escaping Ω kept ∧ (liouville Ω).real keptᶜ < η := by
  have : IsFiniteMeasure (liouville Ω) := finite_liouville domain.2.2.2.1
  let bad := {state : State d | state.1 ∉ Ω} ∪ singular Ω ∪ {state | RegularReturn Ω state}
  have outside : liouville Ω {state | state.1 ∉ Ω} = 0 := ae_iff.mp (Impact.interior_ae domain)
  let hull := toMeasurable (liouville Ω) bad
  have null : liouville Ω hull = 0 := by
    rw [measure_toMeasurable]; exact measure_union_null (measure_union_null outside sing) returns
  have measurable : MeasurableSet hull := measurableSet_toMeasurable _ _
  obtain ⟨kept, sub, compact, small⟩ := measurable.compl.exists_isCompact_sdiff_lt
    (measure_ne_top (liouville Ω) _) (ENNReal.ofReal_pos.mpr pos).ne'
  refine ⟨kept, ⟨compact, ?_⟩, ?_⟩
  · intro state member
    have safe : state ∉ bad := fun hit => sub member (subset_toMeasurable _ _ hit)
    have inside : state.1 ∈ Ω := by by_contra miss; exact safe (.inl (.inl miss))
    exact ⟨by by_contra blocked; exact safe (.inl (.inr ⟨inside, blocked⟩)),
      fun hit => safe (.inr hit)⟩
  have cover : keptᶜ ⊆ (hullᶜ \ kept) ∪ hull := fun state miss =>
    or_iff_not_imp_right.mpr fun outside => ⟨outside, miss⟩
  have bound := (measure_mono (μ := liouville Ω) cover).trans (measure_union_le _ _)
  rw [null, add_zero] at bound
  exact ((ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr
    (bound.trans_lt small)).trans_eq (ENNReal.toReal_ofReal pos.le)

structure RayCutoff (Ω : Set (V d)) (states : Set (State d)) where
  symbol : V d × V d → ℝ
  smooth : ContDiff ℝ ∞ symbol
  compact : HasCompactSupport symbol
  interior : ∀ point ∈ tsupport symbol, point.1 ∈ Ω
  bounded : ∀ point, symbol point ∈ Icc 0 1
  agrees : ∀ state ∈ states, symbol (state.1, state.2.val) = 1

def PrincipalFrame.kept (frame : PrincipalFrame Ω trial bulk order) {states : Set (State d)}
    (cutoff : RayCutoff Ω states)
    (freq : ℝ) (index : ℕ) :=
  taper d freq (frame.μ index) *
    ∫ state, cutoff.symbol (state.1, state.2.val) *
      componentPacket Ω freq (frame.mode index) state ∂liouville Ω

def ScalarRayWindows (frame : PrincipalFrame Ω trial bulk order) (face : ℝ) : Prop :=
  ∃ short bound : ℝ, 0 < short ∧ 0 < bound ∧
    ∀ horizon : ℝ, 1 ≤ horizon → ∀ states, Escaping Ω states →
      ∃ cutoff : RayCutoff Ω states, ∀ η : ℝ, (liouville Ω).real statesᶜ < η →
      ∃ error : ℝ, 0 < error ∧
      ∀ᶠ freq in atTop, ∃ indices, Covers frame.μ freq indices ∧
        let total := damp d frame.μ (fun _ => 1) freq
        let main := frame.kept cutoff freq
        ShortExpansion d frame.μ freq indices total short (a d * vol Ω) (face * surf Ω)
          (bound / Real.sqrt freq) ∧
        ResolventBand frame.μ freq indices (total - main) short (bound * η) ∧
        ResolventBand frame.μ freq indices main horizon (bound / horizon) ∧
        TimeCancellation frame.μ freq indices main horizon short (error / Real.sqrt freq)

theorem scalar_window_transfer {μ : ℕ → ℝ} {freq short horizon bound η error constant : ℝ}
    {indices : Finset ℕ} {total main : ℕ → ℝ} {model : ℝ}
    (transfer : Transfer constant) (positive : 0 < freq)
    (anchor : |timePrimitive μ freq indices total short - model| ≤ bound / Real.sqrt freq)
    (bad : Density μ freq indices (total - main) short (bound * η))
    (good : Density μ freq indices main horizon (bound / horizon))
    (change : |timeChange μ freq indices main horizon short| ≤ error / Real.sqrt freq)
    (cut : Cut) :
    |moment μ freq indices total (stepFn cut) - model| ≤
      constant * (bound * η) + constant * (bound / horizon) + (bound + error) / Real.sqrt freq := by
  rw [timePrimitive_eq bad.positive] at anchor
  rw [timeChange_eq good.positive bad.positive] at change
  have missing := transfer.single positive bad cut
  have kept := transfer.single positive good cut
  have split (test : ℝ → ℝ) : moment μ freq indices (total - main) test =
      moment μ freq indices total test - moment μ freq indices main test := by
    simp only [moment, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [split, split] at missing
  rw [add_div]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp missing).1, (abs_le.mp kept).1,
    (abs_le.mp change).1, (abs_le.mp anchor).1], by linarith [(abs_le.mp missing).2,
    (abs_le.mp kept).2, (abs_le.mp change).2, (abs_le.mp anchor).2]⟩

theorem ScalarRayWindows.law {frame : PrincipalFrame Ω trial bulk order} {face : ℝ}
    (waves : ScalarRayWindows frame face) (domain : Domain Ω)
    (sing : liouville Ω (singular Ω) = 0) (returns : liouville Ω {z | RegularReturn Ω z} = 0)
    (cut : Cut) : Law Ω (count frame.μ cut 1) (a d) face := by
  obtain ⟨constant, hc, transfer⟩ := transfer_exists
  obtain ⟨short, bound, _, hb, windows⟩ := waves
  apply isLittleO_iff.mpr
  intro ε hε
  let η := ε / (4 * constant * bound)
  have hp : 0 < η := by unfold η; positivity
  let horizon := max 1 η⁻¹
  have high : 1 ≤ horizon := le_max_left _ _
  have pos := zero_lt_one.trans_le high
  obtain ⟨states, safe, small⟩ := escaping_compact domain sing returns hp
  obtain ⟨cutoff, localized⟩ := windows horizon high states safe
  obtain ⟨error, _, data⟩ := localized η small
  have fixed : constant * (bound * η) = ε / 4 := by unfold η; field_simp
  have long : constant * (bound / horizon) ≤ ε / 4 := by
    rw [← fixed, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((inv_le_comm₀ pos hp).mpr (le_max_right _ _)) hb.le) hc.le
  have decay : Tendsto (fun freq => (bound + error) / Real.sqrt freq) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  filter_upwards [data, decay.eventually_lt_const (half_pos hε), eventually_gt_atTop (0 : ℝ)]
    with freq localData tail positive
  obtain ⟨indices, cover, anchor, bad, good, change⟩ := localData
  have estimate := scalar_window_transfer transfer positive (anchor.anchor positive)
    bad.density good.density change.change cut
  have power := pow_pos positive (d - 1)
  have leading : a d * vol Ω * freq ^ d / freq ^ (d - 1) = a d * vol Ω * freq := by
    conv_lhs => lhs; rhs; rw [show d = d - 1 + 1 by have := domain.1; omega, pow_succ]
    field_simp
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos power, ← div_le_iff₀ power,
    ← abs_of_pos power, ← abs_div, remainder, sub_div, sub_div, leading,
    mul_div_cancel_right₀ _ power.ne', ← unit_trace, traceAt_eq positive cover, sub_sub]
  exact estimate.trans (by linarith only [fixed, long, tail])

end Weyl.SystemDerivations
