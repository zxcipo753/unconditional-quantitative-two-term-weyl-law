module
public import TwoTermWeylLawLean.SystemDerivations.VectorRealization

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Classical ContDiff Topology

namespace Weyl.VectorWall
open Window SystemDerivations ShortTime Upgrade58.NonlocalRobinTraceNorm

variable {d rank : ℕ} {Ω : Set (V d)} {base changed : Frame Ω rank}
  {projection : FullSpec.MatrixProjection Ω rank} {radius t β : ℝ}

def packets (frame : Frame Ω rank) (weight : V d → ℝ) (t : ℝ) (state : State d) :=
  damp d frame.μ (fun index => ∑ slot, componentPacket Ω t
    (fun pos => (Real.sqrt (weight pos) : ℂ) * (frame.field index slot).f pos) state) t

def unitBulk (Ω : Set (V d)) (rank : ℕ) : ℝ := rank * a d * vol Ω

def NaturalData (projection : FullSpec.MatrixProjection Ω rank) (frame : Frame Ω rank) : Prop :=
  ∃ mean : ℝ, mean * surf Ω = (face projection (fun _ => 1)).re ∧
  ∀ β : ℝ, 0 < β → β < 1 / 2 →
    ComponentWaves Ω frame.μ (fun _ => 1) (packets frame (fun _ => 1))
      (unitBulk Ω rank) (mean * surf Ω) β ∧
    ∀ ψ : Func d, ContDiff ℝ ∞ ψ → ∀ part ∈ ({Complex.re, Complex.im} : Set (ℂ → ℝ)),
    ∃ shift : ℝ, (∀ pos ∈ Ω, 0 < part (ψ pos) + shift) ∧
      ComponentWaves Ω frame.μ (fun index => part (observation Ω ψ (frame.field index)) + shift)
        (packets frame (fun pos => part (ψ pos) + shift))
        (part (interior Ω rank ψ) + shift * unitBulk Ω rank)
        (part (face projection ψ) + shift * (mean * surf Ω)) β

def MatrixInputs : Prop :=
  ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω → ∀ rank : ℕ, 0 < rank →
  ∀ (projection : FullSpec.MatrixProjection Ω rank) (radius : ℝ), 0 ≤ radius →
    (∀ operator : Term Ω rank, operator.IsSymmetric → ‖operator‖ ≤ radius →
      EllipticResolvent projection operator) ∧ BoundaryHeat projection radius ∧
    ∀ base, ∀ natural : Realizes projection 0 base,
      NaturalData projection base ∧ Nonempty (CommonForm radius natural)

theorem log_window : ∀ᶠ t : ℝ in atTop,
    Real.exp 2 ≤ t ∧ 0 < 1 / Real.log t ∧ 1 / Real.log t ≤ 1 ∧ 1 ≤ t ∧ (Real.log t) ^ 2 ≤ t := by
  filter_upwards [eventually_ge_atTop (Real.exp 2),
    (isLittleO_log_rpow_rpow_atTop 2 (show (0 : ℝ) < 1 by norm_num)).bound one_pos] with t high little
  have logHigh : 2 ≤ Real.log t := by simpa using Real.log_le_log (Real.exp_pos 2) high
  have pos : 0 < Real.log t := by linarith
  have ht : 1 ≤ t := (Real.one_le_exp (by norm_num)).trans high
  refine ⟨high, by positivity, (div_le_one pos).mpr (by linarith), ht, ?_⟩
  simpa [Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans ht)] using little

theorem NaturalData.band (domain : Domain Ω) (data : NaturalData projection base)
    (hβ : 0 < β) (hβ' : β < 1 / 2) :
    ∃ bound : ℝ, 0 < bound ∧ ∀ᶠ t in atTop,
      count base.μ .closed 1 (t + 1 / Real.log t) - count base.μ .closed 1 (t - 1 / Real.log t) ≤
        bound * t ^ (d - 1) * dynamicInf Ω β t := by
  obtain ⟨mean, _, waves⟩ := data
  have counts : ∀ exponent : ℝ, 0 < exponent → exponent < 1 / 2 →
      InfimumBound d (remainder Ω (count base.μ .closed 1) (rank * a d) mean)
        (dynamicCost Ω exponent) := by
    intro exponent lower upper
    apply infimumBound_of_eventually_eq ((waves exponent lower upper).1.dynamic domain .closed)
    exact Eventually.of_forall fun t => by dsimp only; rw [unit_trace]; rfl
  have shifted (freq : ℝ → ℝ) (inside : ∀ᶠ t in atTop,
      (t - 1 / Real.log t) ^ 2 ≤ (freq t) ^ 2 ∧ (freq t) ^ 2 ≤ (t + 1 / Real.log t) ^ 2) :
      InfimumBound d (remainder Ω (fun t => count base.μ .closed 1 (freq t)) (rank * a d) mean)
        (dynamicCost Ω β) := by
    refine infimumBound_of_log_bracket domain (B := 0) le_rfl ?_ counts hβ hβ'
    filter_upwards [log_window, inside] with t ht ht'
    have mono {first last : ℝ} (hs : first ^ 2 ≤ last ^ 2) :
        count base.μ .closed 1 first ≤ count base.μ .closed 1 last := by
      rw [← low_count base, ← low_count base]
      exact Nat.cast_le.mpr (Finset.card_le_card (sub_low base .closed hs))
    have pos := mul_nonneg (zero_le_one.trans ht.2.2.2.1) ht.2.1.le
    dsimp only
    rw [zero_mul]
    exact ⟨mul_nonpos_of_nonneg_of_nonpos pos (sub_nonpos.mpr (mono ht'.2)),
      mul_nonpos_of_nonneg_of_nonpos pos (sub_nonpos.mpr (mono ht'.1))⟩
  have order : ∀ᶠ t : ℝ in atTop, (t - 1 / Real.log t) ^ 2 ≤ (t + 1 / Real.log t) ^ 2 := by
    filter_upwards [log_window] with t ht
    nlinarith [ht.2.1, ht.2.2.2.1]
  obtain ⟨bound, pos, limits⟩ := infimumBound_sub
    (shifted (fun t => t + 1 / Real.log t) (order.mono fun _ hs => ⟨hs, le_rfl⟩))
    (shifted (fun t => t - 1 / Real.log t) (order.mono fun _ hs => ⟨le_rfl, hs⟩))
  refine ⟨bound, pos, ?_⟩
  filter_upwards [log_window, limits] with t ht limit
  have tp : 0 < t := zero_lt_one.trans_le ht.2.2.2.1
  simp only [normalized, remainder, sub_sub_sub_cancel_right] at limit
  refine (le_abs_self _).trans (((div_le_iff₀ (pow_pos tp _)).mp limit).trans_eq ?_)
  unfold dynamicInf
  ring

theorem sharp_as_trace (frame : Frame Ω rank) (cut : Cut) (t : ℝ) (weight : ℕ → ℝ) :
    traceAt frame.μ weight cut t = ∑ index ∈ frame.low cut t, weight index := by
  unfold traceAt
  rw [finsum_eq_sum_of_support_subset _ (s := frame.low cut t)]
  · exact Finset.sum_congr rfl fun index hi => ite_eq_left ((mem_low _ _ _ _).mp hi)
  rw [Function.support_subset_iff']
  intro index outside
  exact ite_eq_right (mt (mem_low _ _ _ _).mpr outside)

theorem NaturalData.complex (domain : Domain Ω) (data : NaturalData projection base)
    (hβ : 0 < β) (hβ' : β < 1 / 2) (ψ : Func d) (smooth : ContDiff ℝ ∞ ψ) (cut : Cut) :
    InfimumBound d (fun t => ‖weighted projection base cut ψ t‖) (dynamicCost Ω β) := by
  obtain ⟨mean, _, waves⟩ := data
  obtain ⟨unit, components⟩ := waves β hβ hβ'
  have partBound (part : ℂ → ℝ) (choice : part ∈ ({Complex.re, Complex.im} : Set (ℂ → ℝ))) :
      InfimumBound d (fun t => part (weighted projection base cut ψ t)) (dynamicCost Ω β) := by
    obtain ⟨shift, _, data⟩ := components ψ smooth part choice
    refine infimumBound_of_eventually_eq (infimumBound_sub (data.dynamic domain cut)
      (infimumBound_const_mul shift (unit.dynamic domain cut))) (Eventually.of_forall ?_)
    intro t
    dsimp only
    rw [sharp_as_trace base, sharp_as_trace base, Finset.sum_add_distrib]
    rcases choice with rfl | choice
    · simp [weighted, Complex.re_sum, ← Complex.ofReal_pow]; ring
    · obtain rfl := Set.mem_singleton_iff.mp choice
      simp [weighted, Complex.im_sum, ← Complex.ofReal_pow]; ring
  obtain ⟨first, hf, real⟩ := partBound _ (Set.mem_insert _ _)
  obtain ⟨second, hs, imag⟩ := partBound _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  refine ⟨first + second, by positivity, ?_⟩
  filter_upwards [real, imag, eventually_gt_atTop (0 : ℝ)] with t re im ht
  unfold normalized at *
  rw [abs_of_nonneg (norm_nonneg _), add_mul]
  exact (div_le_div_of_nonneg_right (Complex.norm_le_abs_re_add_abs_im _) (pow_nonneg ht.le _)).trans
    (by rw [add_div]; exact add_le_add re im)

theorem rank_control {freq width constant cost band above below value reference : ℝ}
    (high : 1 ≤ freq) (nonneg : 0 ≤ constant) (pos : 0 < width) (small : 1 ≤ freq * width * width)
    (floor : width ≤ cost) (inside : below ≤ reference ∧ reference ≤ above)
    (gap : above - below ≤ band * freq ^ (d - 1) * cost)
    (bracket : freq * width * (value - above) ≤ constant * freq ^ (d - 1) ∧
      freq * width * (below - value) ≤ constant * freq ^ (d - 1)) :
    |value - reference| ≤ (constant + band) * freq ^ (d - 1) * cost := by
  have positive := zero_lt_one.trans_le high
  have bound {delta : ℝ} (estimate : freq * width * delta ≤ constant * freq ^ (d - 1)) :
      delta ≤ constant * freq ^ (d - 1) * cost := by
    apply (mul_le_mul_iff_right₀ (mul_pos positive pos)).mp
    refine estimate.trans ?_
    have one := small.trans (mul_le_mul_of_nonneg_left floor (mul_pos positive pos).le)
    calc
      _ ≤ constant * freq ^ (d - 1) * (freq * width * cost) := le_mul_of_one_le_right (by positivity) one
      _ = _ := by ring
  rw [add_mul, add_mul]
  exact abs_le.mpr ⟨by linarith only [inside.2, gap, bound bracket.2],
    by linarith only [inside.1, gap, bound bracket.1]⟩

set_option maxHeartbeats 800000 in
theorem uniform_of_windows (inputs : MatrixInputs) : UniformC := by
  intro d Ω domain rank positive projection radius nonneg
  obtain ⟨resolvent, heat, data⟩ := inputs d Ω domain rank positive projection radius nonneg
  refine ⟨fun operator symmetric size => (resolvent operator symmetric size).realization domain positive, ?_⟩
  intro base realizes β lower upper
  obtain ⟨natural, ⟨model⟩⟩ := data base realizes
  obtain ⟨band, hb, bandEstimate⟩ := natural.band domain lower upper
  obtain ⟨constant, hc, bracket⟩ := model.bracket nonneg
  obtain ⟨unit, hu, unitBound⟩ := model.mass
  obtain ⟨rough, hr, heatBound⟩ := heat.rough
  let gain := (constant + band) + 2 * band + 224 * (radius * Real.sqrt unit * Real.sqrt rough / 2) +
    4 * (radius * Real.sqrt (4 * model.constant) * Real.sqrt rough * Real.sqrt rough)
  have hg : 0 < gain := by unfold gain; positivity
  have projectors : ∀ᶠ t in atTop, ∀ operator : Term Ω rank,
      operator.IsSymmetric → ‖operator‖ ≤ radius → ∀ changed, Realizes projection operator changed →
      ∀ cut, projectorDistance base changed cut t ≤ gain * t ^ (d - 1) * dynamicInf Ω β t := by
    filter_upwards [log_window, bracket, bandEstimate, heatBound] with t ht compare gap roughBound
      operator symm normBound changed realized cut
    obtain ⟨high, pos, small, large, square⟩ := ht
    have window : 1 ≤ t * (1 / Real.log t) * (1 / Real.log t) := by
      have logPos : 0 < Real.log t := one_div_pos.mp pos
      rw [mul_assoc, div_mul_div_comm, one_mul, ← sq, ← mul_div_assoc, mul_one,
        one_le_div (by positivity)]
      exact square
    have floor := one_div_log_le_dynamicInf Ω β high
    have inside := count_inside base cut pos (small.trans large)
    have ranks := rank_control large hc pos window floor inside gap
      (compare operator symm normBound changed realized _ pos small cut)
    obtain ⟨card, mass⟩ := roughBound operator symm normBound changed realized cut
    exact projector_of_bands domain model nonneg normBound realized cut
      ((Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 2)).trans high) floor hu hr.le ranks
      ((sub_le_sub_left inside.1 _).trans gap) (unitBound t large) card mass
  refine ⟨⟨gain, hg, projectors⟩, ?_⟩
  intro ψ smooth
  obtain ⟨maximum, hmax⟩ := domain.2.2.2.1.isCompact_closure.exists_bound_of_continuousOn
    smooth.continuous.continuousOn
  let size := max maximum 1
  have sizePos : 0 < size := zero_lt_one.trans_le (le_max_right _ _)
  have test : ∀ pos ∈ Ω, ‖ψ pos‖ ≤ size := fun pos inside =>
    (hmax pos (subset_closure inside)).trans (le_max_left _ _)
  obtain ⟨closed, hc', closedBound⟩ := natural.complex domain lower upper ψ smooth .closed
  obtain ⟨strict, hs, strictBound⟩ := natural.complex domain lower upper ψ smooth .strict
  refine ⟨size * gain + (closed + strict), by positivity, ?_⟩
  filter_upwards [projectors, closedBound, strictBound, eventually_gt_atTop (0 : ℝ)]
    with t controls closedLimit strictLimit ht operator symm normBound changed hchanged cut
  have limit : normalized d (fun freq => ‖weighted projection base cut ψ freq‖) t ≤
      (closed + strict) * dynamicInf Ω β t := by
    have nn := dynamicInf_nonneg Ω β t
    cases cut
    · exact closedLimit.trans (mul_le_mul_of_nonneg_right (by linarith) nn)
    · exact strictLimit.trans (mul_le_mul_of_nonneg_right (by linarith) nn)
  simp only [normalized, abs_of_nonneg (norm_nonneg _)] at limit
  have upperBase := (div_le_iff₀ (pow_pos ht _)).mp limit
  have error := (weighted_gap domain smooth.continuous sizePos.le test projection base changed cut t).trans
    (mul_le_mul_of_nonneg_left (controls operator symm normBound changed hchanged cut) sizePos.le)
  have combined := norm_add_le_of_le error upperBase
  rw [sub_add_cancel] at combined
  exact combined.trans_eq (by change _ = _ * dynamicInf Ω β t; ring)

end Weyl.VectorWall
