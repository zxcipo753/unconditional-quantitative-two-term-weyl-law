module
public import TwoTermWeylLawLean.MatrixGate
public import TwoTermWeylLawLean.SystemDerivations.CollarFrames
public import TwoTermWeylLawLean.Upgrade58.ScalarTransfer

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology Classical ComplexInnerProductSpace ComplexConjugate

namespace Weyl.VectorWall
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d rank : ℕ} {Ω : Set (V d)} {base changed : Frame Ω rank}
  {projection : FullSpec.MatrixProjection Ω rank} {operator : Term Ω rank}

theorem mem_low (frame : Frame Ω rank) (cut : Cut) (freq : ℝ) (index : ℕ) :
    index ∈ frame.low cut freq ↔ cut.test (frame.μ index) (freq ^ 2) := by
  simp [Frame.low]

theorem low_count (frame : Frame Ω rank) (cut : Cut) (freq : ℝ) :
    ((frame.low cut freq).card : ℝ) = count frame.μ cut 1 freq := by
  simp only [Frame.low, count, pow_one, mul_one, Nat.cast_inj]
  exact (Set.ncard_eq_toFinset_card _ _).symm

theorem sub_low (frame : Frame Ω rank) (cut : Cut) {first last : ℝ} (hs : first ^ 2 ≤ last ^ 2) :
    frame.low cut first ⊆ frame.low .closed last := by
  intro index hi
  rw [mem_low] at hi ⊢
  cases cut
  · exact le_trans hi hs
  · exact le_trans (le_of_lt hi) hs

def Frame.band (frame : Frame Ω rank) (indices : Finset ℕ) (slot : Fin indices.card) :=
  frame.vector (bandIndex indices slot)

theorem Frame.band_orth (frame : Frame Ω rank) (indices : Finset ℕ) :
    Orthonormal ℂ (frame.band indices) :=
  frame.orth.comp (bandIndex indices) (Subtype.val_injective.comp indices.equivFin.symm.injective)

def traceMode (realized : Realizes projection operator changed) (index : ℕ) : Surface Ω rank :=
  boundary (realized index).choose

def traceMass (realized : Realizes projection operator changed) (indices : Finset ℕ) :=
  ∑ index ∈ indices, ‖traceMode realized index‖ ^ 2

theorem trace_enum (realized : Realizes projection operator changed) (indices : Finset ℕ) :
    (∑ slot, ‖traceMode realized (bandIndex indices slot)‖ ^ 2) = traceMass realized indices := by
  conv_rhs => rw [traceMass, ← Finset.sum_coe_sort]
  exact indices.equivFin.symm.sum_comp (fun index : ↥indices => ‖traceMode realized index.val‖ ^ 2)

theorem green (natural : Realizes projection 0 base) (realized : Realizes projection operator changed)
    (left right : ℕ) :
    ((base.μ left - changed.μ right : ℝ) : ℂ) * ⟪base.vector left, changed.vector right⟫ =
      -⟪traceMode natural left, operator (traceMode realized right)⟫ := by
  have first := congrArg (fun value : ℂ => conj value)
    ((natural left).choose_spec.2 (changed.field right) (realized right).choose)
  simp only [zero_apply, inner_zero_right, add_zero, map_sum, pair_swap,
    map_mul, Complex.conj_ofReal] at first
  have second := (realized right).choose_spec.2 (base.field left) (natural left).choose
  rw [first] at second
  have overlap : ⟪base.vector left, changed.vector right⟫ =
      ∑ slot, pair Ω (changed.field right slot).f (base.field left slot).f := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun slot _ => ?_
    rw [inner_pair]
    exact pair_congr (changed.represents right slot) (base.represents left slot)
  rw [overlap, Complex.ofReal_sub, sub_mul, ← second]
  unfold traceMode
  ring

def liftSlots {source target : Type} [NormedAddCommGroup source] [NormedSpace ℂ source]
    [NormedAddCommGroup target] [NormedSpace ℂ target] (rank : ℕ) (action : source →ₗ[ℂ] target) :
    PiLp 2 (fun _ : Fin rank => source) →ₗ[ℂ] PiLp 2 (fun _ : Fin rank => target) where
  toFun vector := WithLp.toLp 2 (fun slot => action (vector slot))
  map_add' first second := by ext slot; exact action.map_add (first slot) (second slot)
  map_smul' scalar vector := by ext slot; exact action.map_smul scalar (vector slot)

theorem trace_extension (domain : Domain Ω) (rank : ℕ) :
    ∃ trace : Bulk Ω rank →ₗ[ℂ] Surface Ω rank,
      ∀ {projection : FullSpec.MatrixProjection Ω rank} {operator : Term Ω rank}
        {frame : Frame Ω rank} (realized : Realizes projection operator frame) (index : ℕ),
        trace (frame.vector index) = traceMode realized index := by
  obtain ⟨scalar, agreement⟩ := trace_linear domain
  refine ⟨liftSlots rank scalar, ?_⟩
  intro projection operator frame realized index
  apply PiLp.ext
  intro slot
  have valid := (realized index).choose.1 slot
  have rep : frame.vector index slot = valid.1.toLp (frame.field index slot).f :=
    Lp.ext ((frame.represents index slot).trans valid.1.coeFn_toLp.symm)
  change scalar (frame.vector index slot) = _
  rw [rep]
  exact agreement _ valid

def BandTrace (natural : Realizes projection 0 base) (indices : Finset ℕ) (width bound : ℝ) :=
  ∀ coeff : Fin indices.card → ℂ,
    ‖∑ slot, coeff slot • traceMode natural (bandIndex indices slot)‖ ≤
      bound * Real.sqrt width * Real.sqrt (∑ slot, ‖coeff slot‖ ^ 2)

def Variation (projection : FullSpec.MatrixProjection Ω rank) (radius : ℝ)
    (base : Frame Ω rank) (natural : Realizes projection 0 base) : Prop :=
  ∀ operator : Term Ω rank, ‖operator‖ ≤ radius → ∀ changed,
    ∀ realized : Realizes projection operator changed, ∀ cut freq width, 0 < freq → 0 < width →
    ∀ indices : Finset ℕ, (∀ index ∈ indices, freq + width ≤ Real.sqrt (base.μ index)) →
      let low := changed.low cut freq
      let cross := traceNorm (Compression.block (base.band indices) (changed.band low))
      cross ≤ radius * (Real.sqrt (traceMass natural indices) * Real.sqrt (traceMass realized low)) /
        (2 * freq * width) ∧
      ∀ bound, 0 ≤ bound → BandTrace natural indices width bound →
        cross ≤ radius * bound * Real.sqrt (low.card : ℝ) * Real.sqrt (traceMass realized low) *
          width ^ (-(3 : ℝ) / 2)

theorem variation_of_realization (domain : Domain Ω) (radius : ℝ)
    (natural : Realizes projection 0 base) : Variation projection radius base natural := by
  obtain ⟨trace, agreement⟩ := trace_extension domain rank
  intro operator size changed realized cut freq width positive gap indices separated
  let low := changed.low cut freq
  let high := fun slot => Real.sqrt (base.μ (bandIndex indices slot))
  let energy := fun slot => changed.μ (bandIndex low slot)
  have large : ∀ slot, freq + width ≤ high slot := fun slot => separated _ (band_mem indices slot)
  have small : ∀ slot, energy slot ≤ freq ^ 2 := by
    intro slot
    have member := (mem_low changed cut freq _).mp (band_mem low slot)
    cases cut
    · exact member
    · exact le_of_lt member
  have identity : ∀ first second, ((high first ^ 2 - energy second : ℝ) : ℂ) *
      ⟪base.band indices first, changed.band low second⟫ =
      -⟪trace (base.band indices first), operator (trace (changed.band low second))⟫ := by
    intro first second
    have nonneg : 0 ≤ base.μ (bandIndex indices first) :=
      (Real.sqrt_pos.mp ((add_pos positive gap).trans_le (large first))).le
    unfold high energy Frame.band
    rw [Real.sq_sqrt nonneg, agreement natural, agreement realized]
    exact green natural realized _ _
  have left (slot) : trace (base.band indices slot) = traceMode natural (bandIndex indices slot) :=
    agreement natural _
  have right (slot) : trace (changed.band low slot) = traceMode realized (bandIndex low slot) :=
    agreement realized _
  constructor
  · have estimate := Compression.near trace operator (base.band_orth indices) (changed.band_orth low)
      positive gap large small identity
    simp_rw [left, right, trace_enum] at estimate
    exact estimate.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right size (by positivity)) (by positivity))
  intro bound nonneg control
  have estimate := Compression.far trace operator (base.band_orth indices) (changed.band_orth low)
    positive gap nonneg large small identity
  simp_rw [left, right, trace_enum] at estimate
  refine (estimate control).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right size nonneg) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
      (Real.rpow_nonneg gap.le _)

end Weyl.VectorWall
