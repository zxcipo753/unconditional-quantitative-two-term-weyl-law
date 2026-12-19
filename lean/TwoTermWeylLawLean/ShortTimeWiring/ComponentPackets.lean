module
public import TwoTermWeylLawLean.ShortTimeWiring.LocalKernels
public import TwoTermWeylLawLean.R10DynGaussian
public import TwoTermWeylLawLean.BorelWeight
public import TwoTermWeylLawLean.PacketReduction

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Classical ENNReal Topology

namespace Weyl.Window
open Dyn Budget

variable {d : ℕ} {Ω : Set (V d)} {μ weight : ℕ → ℝ} {indices : Finset ℕ}
  {t β short bound : ℝ}

def traceAt (μ weight : ℕ → ℝ) (cut : Cut) (t : ℝ) :=
  ∑ᶠ index, if cut.test (μ index) (t ^ 2) then weight index else 0

def damp (d : ℕ) (μ weight : ℕ → ℝ) (t : ℝ) (index : ℕ) :=
  taper d t (μ index) * weight index

theorem traceAt_eq (ht : 0 < t) (cover : Covers μ t indices) (cut : Cut) (d : ℕ) :
    traceAt μ weight cut t / t ^ (d - 1) = moment μ t indices (damp d μ weight t) (stepFn cut) := by
  unfold traceAt
  rw [finsum_eq_sum_of_support_subset _ (s := indices), Finset.sum_div]
  · apply Finset.sum_congr rfl
    intro index _
    rw [damp, ← mul_assoc, taper_step ht]
    split <;> ring
  · rw [Function.support_subset_iff']
    intro index hi
    have hlt : t ^ 2 < μ index := by linarith [cover index hi, sq_nonneg t]
    cases cut <;> simp [Cut.test, not_le.mpr hlt, not_lt.mpr hlt.le]

theorem unit_trace (μ : ℕ → ℝ) (cut : Cut) (t : ℝ) :
    traceAt μ (fun _ => 1) cut t = count μ cut 1 t := by
  simp only [traceAt, count, pow_one, mul_one]
  let selected := {index | cut.test (μ index) (t ^ 2)}
  have support : Function.support (fun index => if cut.test (μ index) (t ^ 2) then (1 : ℝ) else 0) =
      selected := by ext; simp [selected]
  by_cases finite : selected.Finite
  · rw [finsum_eq_sum_of_support_subset _ (s := finite.toFinset)
      (by rw [support, Set.Finite.coe_toFinset])]
    rw [Set.ncard_eq_toFinset_card _ finite]
    convert_to _ = ∑ _index ∈ finite.toFinset, (1 : ℝ)
    · simp
    apply Finset.sum_congr rfl
    intro index hi
    exact ite_eq_left (finite.mem_toFinset.mp hi : cut.test (μ index) (t ^ 2))
  · rw [finsum_of_infinite_support (by rw [support]; exact finite), Set.Infinite.ncard finite,
      Nat.cast_zero]

def radial : ContDiffBump (1 : ℝ) := ⟨3 / 7, 1 / 2, by norm_num, by norm_num⟩

def componentPacket (Ω : Set (V d)) (t : ℝ) (field : Func d) (state : State d) :=
  (t / (2 * Real.pi)) ^ d * ∫ radius in Ioi (0 : ℝ), radial radius * radius ^ (d - 1) *
    ‖pair Ω field (packet t⁻¹ state.1 (radius • state.2.val))‖ ^ 2

def rest (mass : ℕ → ℝ) (packets : State d → ℕ → ℝ) (goodSet : Set (State d))
    (Ω : Set (V d)) (index : ℕ) :=
  mass index - ∫ state in goodSet, packets state index ∂liouville Ω

structure PacketData (Ω : Set (V d)) (μ : ℕ → ℝ) (t : ℝ) (indices : Finset ℕ)
    (mass : ℕ → ℝ) (packets : State d → ℕ → ℝ) (short bound β : ℝ) (length : ℕ) : Prop where
  measurable : MeasurableSet (good Ω (2 + diam Ω) short length (t ^ (-β)))
  integrable : ∀ index ∈ indices, Integrable (fun state => packets state index) (liouville Ω)
  missing : let kept := good Ω (2 + diam Ω) short length (t ^ (-β))
    ResolventBand μ t indices (rest mass packets kept Ω) short
      (bound * ((liouville Ω).real keptᶜ + loss t))
  retained : ∀ state ∈ good Ω (2 + diam Ω) short length (t ^ (-β)),
    let time := duration Ω length (t ^ (-β)) state
    ResolventBand μ t indices (packets state) time (bound / time) ∧
      TimeCancellation μ t indices (packets state) time short (bound / time)

def ComponentWaves (Ω : Set (V d)) (μ weight : ℕ → ℝ) (packets : ℝ → State d → ℕ → ℝ)
    (bulk face β : ℝ) : Prop :=
  ∃ (short bound scale : ℝ) (minimum : ℕ), 0 < short ∧ 0 < bound ∧ 0 < scale ∧
    ∀ᶠ t in atTop, ∃ indices, Covers μ t indices ∧
    ShortExpansion d μ t indices (damp d μ weight t) short bulk face (bound * loss t) ∧
    ∀ length : ℕ, minimum ≤ length → (length : ℝ) ≤ scale * Real.log t →
      PacketData Ω μ t indices (damp d μ weight t) (packets t) short bound β length

theorem PacketData.compare (domain : Domain Ω) {mass : ℕ → ℝ}
    {packets : State d → ℕ → ℝ} {length : ℕ} (ht : 0 < t) (hs : 0 < short) (hb : 0 < bound)
    (data : PacketData Ω μ t indices mass packets short bound β length)
    {constant : ℝ} (hc : 0 < constant) (transfer : Transfer constant) (cut : Cut) :
    |moment μ t indices mass (stepFn cut) - moment μ t indices mass (FT short)| + bound * loss t ≤
      (constant + 1) * bound * packetCost Ω (2 + diam Ω) short β t length := by
  let kept := good Ω (2 + diam Ω) short length (t ^ (-β))
  let time := duration Ω length (t ^ (-β))
  let diff := fun arg => stepFn cut arg - FT short arg
  let gap := fun state => moment μ t indices (packets state) diff
  have sum_gap (mass : ℕ → ℝ) : moment μ t indices mass (stepFn cut) -
      moment μ t indices mass (FT short) = moment μ t indices mass diff := by
    simp only [moment, diff, sub_mul, Finset.sum_sub_distrib]
  have hint (index) (hi : index ∈ indices) := (data.integrable index hi).integrableOn
    (s := kept) |>.const_mul (diff (t - t⁻¹ * μ index))
  have split : moment μ t indices mass diff = moment μ t indices (rest mass packets kept Ω) diff +
      ∫ state in kept, gap state ∂liouville Ω := by
    unfold gap moment
    rw [integral_finsetSum _ hint, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro index _
    rw [integral_const_mul, rest]
    ring
  have : IsFiniteMeasure (liouville Ω) := finite_liouville domain.2.2.2.1
  have time_int : IntegrableOn (fun state => 1 / time state) kept (liouville Ω) := by
    refine (integrable_const (1 / short)).mono'
      (measurable_const.div (duration_measurable domain length (t ^ (-β)))).aestronglyMeasurable
      ((ae_restrict_mem data.measurable).mono fun state goodState => ?_)
    obtain ⟨_, _, lower, _⟩ := safe domain hs goodState
    rw [Real.norm_of_nonneg (one_div_nonneg.mpr (hs.le.trans lower))]
    exact one_div_le_one_div_of_le hs lower
  have saved : |∫ state in kept, gap state ∂liouville Ω| ≤
      (constant + 1) * bound * ∫ state in kept, 1 / time state ∂liouville Ω := by
    rw [← integral_const_mul]
    apply abs_integral_le_integral_abs.trans
    refine setIntegral_mono_on (integrable_finsetSum _ hint).abs (time_int.const_mul _)
      data.measurable ?_
    intro state goodState
    obtain ⟨band, cancellation⟩ := data.retained state goodState
    have density := band.density
    have smooth := cancellation.change
    rw [timeChange_eq density.positive hs] at smooth
    unfold gap
    rw [← sum_gap]
    apply (abs_sub_le _ _ _).trans
    exact (add_le_add (transfer.single ht density cut) smooth).trans_eq (by unfold time; ring)
  have missed := transfer.single ht data.missing.density cut
  rw [sum_gap] at missed
  rw [sum_gap, split]
  refine (add_le_add_left ((abs_add_le _ _).trans (add_le_add missed saved)) _).trans ?_
  have missing_nonneg : 0 ≤ bound * (liouville Ω).real keptᶜ := mul_nonneg hb.le measureReal_nonneg
  have loss_nonneg : 0 ≤ constant * bound * loss t := by unfold loss; positivity
  change constant * (bound * ((liouville Ω).real keptᶜ + loss t)) + _ + _ ≤
    (constant + 1) * bound * ((liouville Ω).real keptᶜ +
      (∫ state in kept, 1 / time state ∂liouville Ω) + loss t)
  linarith only [missing_nonneg, loss_nonneg]

theorem ComponentWaves.dynamic (domain : Domain Ω) {bulk face : ℝ}
    {packets : ℝ → State d → ℕ → ℝ}
    (data : ComponentWaves Ω μ weight packets bulk face β) (cut : Cut) :
    InfimumBound d (fun t => traceAt μ weight cut t - bulk * t ^ d - face * t ^ (d - 1))
      (dynamicCost Ω β) := by
  obtain ⟨short, bound, scale, minimum, hs, hb, ha, waves⟩ := data
  obtain ⟨constant, hc, transfer⟩ := transfer_exists
  apply extend_observation domain (fun length ε _ => measurable_W domain.2.2.1 length ε)
  apply restricted_of_packets domain
  refine ⟨short, (constant + 1) * bound, scale, minimum, hs, by positivity, ha, ?_⟩
  filter_upwards [waves, eventually_gt_atTop (0 : ℝ)] with t data ht
  obtain ⟨indices, cover, expansion, cases⟩ := data
  have anchor := expansion.anchor ht
  rw [timePrimitive_eq hs] at anchor
  intro length lower upper
  have compare := (cases length lower upper).compare domain ht hs hb hc transfer cut
  have pos := pow_pos ht (d - 1)
  have he : bulk * t ^ d / t ^ (d - 1) = bulk * t := by
    conv_lhs => lhs; rhs; rw [show d = d - 1 + 1 by have := domain.1; omega, pow_succ]
    field_simp
  unfold normalized
  rw [← abs_of_pos pos, ← abs_div, sub_div, sub_div, mul_div_cancel_right₀ _ pos.ne', he,
    traceAt_eq ht cover, sub_sub]
  exact (abs_sub_le _ _ _).trans ((add_le_add_right anchor _).trans compare)

end Weyl.Window
