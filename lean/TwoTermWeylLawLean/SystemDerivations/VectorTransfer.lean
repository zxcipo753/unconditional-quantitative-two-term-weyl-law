module
public import TwoTermWeylLawLean.SystemDerivations.VectorForms

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Classical ContDiff Topology ComplexInnerProductSpace ComplexConjugate

namespace Weyl.VectorWall
open Dyn Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d rank : ℕ} {Ω : Set (V d)} {base changed : Frame Ω rank}
  {projection : FullSpec.MatrixProjection Ω rank} {operator : Term Ω rank}
  {radius freq width : ℝ} {natural : Realizes projection 0 base}

theorem middle_count (frame : Frame Ω rank) (cut : Cut) (positive : 0 < freq)
    (gap : 0 < width) (indices : Finset ℕ)
    (outside : ∀ index ∈ indices, index ∉ frame.low cut freq)
    (upper : ∀ index ∈ indices, Real.sqrt (frame.μ index) - freq ≤ width) :
    (indices.card : ℝ) ≤ count frame.μ .closed 1 (freq + width) - count frame.μ cut 1 freq := by
  have disjoint : Disjoint indices (frame.low cut freq) := Finset.disjoint_left.mpr outside
  have sub : indices ∪ frame.low cut freq ⊆ frame.low .closed (freq + width) := by
    intro index member
    rcases Finset.mem_union.mp member with hit | hit
    · exact (mem_low _ _ _ _).mpr (Real.sqrt_le_iff.mp (show Real.sqrt (frame.μ index) ≤
        freq + width by linarith [upper index hit])).2
    exact sub_low frame cut (pow_le_pow_left₀ positive.le (by linarith) 2) hit
  have estimate := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint disjoint] at estimate
  rw [← low_count frame, ← low_count frame, le_sub_iff_add_le]
  exact_mod_cast estimate

theorem count_inside (frame : Frame Ω rank) (cut : Cut) (gap : 0 < width) (small : width ≤ freq) :
    count frame.μ .closed 1 (freq - width) ≤ count frame.μ cut 1 freq ∧
    count frame.μ cut 1 freq ≤ count frame.μ .closed 1 (freq + width) := by
  rw [← low_count frame, ← low_count frame, ← low_count frame]
  constructor
  · apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro index member
    have low : frame.μ index ≤ (freq - width) ^ 2 := (mem_low _ _ _ _).mp member
    exact (mem_low _ _ _ _).mpr (cut_weaken (c := .closed) low (.inl (by nlinarith)))
  exact Nat.cast_le.mpr (Finset.card_le_card (sub_low frame cut (by nlinarith)))

set_option maxHeartbeats 800000 in
theorem projector_of_bands (domain : Domain Ω) (model : CommonForm radius natural)
    (nonneg : 0 ≤ radius) (size : ‖operator‖ ≤ radius) (realized : Realizes projection operator changed)
    (cut : Cut) {cost ranks middle band rough : ℝ} (high : Real.exp 1 ≤ freq)
    (floor : 1 / Real.log freq ≤ cost) (hb : 0 ≤ band) (hr : 0 ≤ rough)
    (rankGap : |count changed.μ cut 1 freq - count base.μ cut 1 freq| ≤ ranks * freq ^ (d - 1) * cost)
    (middleGap : count base.μ .closed 1 (freq + 1 / Real.log freq) - count base.μ cut 1 freq ≤
      middle * freq ^ (d - 1) * cost)
    (unit : ∀ width : ℝ, 0 < width → width ≤ freq → ∀ indices : Finset ℕ,
      (∀ index ∈ indices, freq + width ≤ Real.sqrt (base.μ index) ∧
        Real.sqrt (base.μ index) ≤ freq + 2 * width) →
      traceMass natural indices ≤ band * (1 + width) * freq ^ (d - 1))
    (card : ((changed.low cut freq).card : ℝ) ≤ rough * freq ^ d)
    (mass : traceMass realized (changed.low cut freq) ≤ rough * freq ^ d) :
    projectorDistance base changed cut freq ≤
      (ranks + 2 * middle + 224 * (radius * Real.sqrt band * Real.sqrt rough / 2) +
        4 * (radius * Real.sqrt (4 * model.constant) * Real.sqrt rough * Real.sqrt rough)) *
          freq ^ (d - 1) * cost := by
  have large := (Real.one_le_exp zero_le_one).trans high
  have positive := zero_lt_one.trans_le large
  have gap : 0 < 1 / Real.log freq := one_div_pos.mpr
    (Real.log_pos ((Real.one_lt_exp_iff.mpr one_pos).trans_le high))
  obtain ⟨split, group, finite, first, near, rule⟩ := base.partition cut positive gap
  let indices := fun label => (finite label).toFinset
  have locate {index label : ℕ} (member : index ∈ indices label) : group index = label :=
    (finite label).mem_toFinset.mp member
  let space := spanPair base changed cut freq
  let left : range (base.lowVectors cut freq) ⊆ space := fun _ hi => Submodule.subset_span (.inl hi)
  let right : range (changed.lowVectors cut freq) ⊆ space := fun _ hi => Submodule.subset_span (.inr hi)
  let block := fun label => compressBand space base (indices label)
  have orth := projector_orth (included_orth right)
  have cross := variation_of_realization domain radius natural operator size changed realized cut freq
  refine countable_projector_bound domain.1 high floor (M := block 1)
    (projector_orth (included_orth left)) orth (fun level : Fin split => block (level.val + 2))
    (fun level => block (level + split + 2)) (fun _ => compress_tail left group finite first split _)
    (C₀ := ranks) (C₁ := middle) (C₂ := radius * Real.sqrt band * Real.sqrt rough / 2)
    (C₃ := radius * Real.sqrt (4 * model.constant) * Real.sqrt rough * Real.sqrt rough)
    (by positivity) (by positivity) ?_ ?_ ?_ ?_
  · rwa [included_rank, included_rank]
  · refine (compress_rank base (indices 1) orth).trans ((middle_count base cut positive gap _ ?_
      (fun index hi => (rule index).1 (locate hi))).trans middleGap)
    intro index member low
    have zero : group index = 0 := show index ∈ group ⁻¹' {0} by rw [first]; exact low
    exact (by decide : (1 : ℕ) ≠ 0) ((locate member).symm.trans zero)
  · intro level
    let width := spanWidth (1 / Real.log freq) level.val
    have pos : 0 < width := mul_pos (by positivity) gap
    have bounds (index) (member : index ∈ indices (level.val + 2)) :
        freq + width ≤ Real.sqrt (base.μ index) ∧ Real.sqrt (base.μ index) ≤ freq + 2 * width := by
      obtain ⟨lower, upper⟩ := (rule index).2.1 level.val level.isLt (locate member)
      unfold width; constructor <;> linarith
    exact (compress_cross base _ right).trans ((cross width positive pos _
      (fun index hi => (bounds index hi).1)).1.trans (near_scale domain.1 positive pos nonneg hb hr
        (unit width pos (near _ level.isLt) _ bounds) mass))
  intro level
  let width := spanWidth freq level
  have wide : freq ≤ width := le_mul_of_one_le_left positive.le (one_le_pow₀ (by norm_num))
  have pos := positive.trans_le wide
  have bounds (index) (member : index ∈ indices (level + split + 2)) :
      freq + width ≤ Real.sqrt (base.μ index) ∧ Real.sqrt (base.μ index) ≤ freq + 2 * width := by
    obtain ⟨lower, upper⟩ := (rule index).2.2 level (locate member)
    unfold width; constructor <;> linarith
  exact (compress_cross base _ right).trans (((cross width positive pos _
    (fun index hi => (bounds index hi).1)).2 _ (Real.sqrt_nonneg _)
      (model.far large wide _ (fun index hi => (bounds index hi).2))).trans
        (far_scale positive pos (by positivity) hr hr card mass))

def multiplication (rank : ℕ) (domain : Domain Ω) (ψ : Func d) (continuous : Continuous ψ) :=
  liftSlots rank (mulOp domain ψ continuous).toLinearMap

theorem multiplication_bound (domain : Domain Ω) {ψ : Func d} (continuous : Continuous ψ)
    {size : ℝ} (positive : 0 ≤ size) (bound : ∀ pos ∈ Ω, ‖ψ pos‖ ≤ size) (vector : Bulk Ω rank) :
    ‖multiplication rank domain ψ continuous vector‖ ≤ size * ‖vector‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro slot _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (((mulOp domain ψ continuous).le_opNorm (vector slot)).trans
    (mul_le_mul_of_nonneg_right (opNorm_mulOp_le domain continuous positive bound) (norm_nonneg _))) _

theorem observation_eq (domain : Domain Ω) {ψ : Func d} (continuous : Continuous ψ)
    {field : Section d rank} {vector : Bulk Ω rank}
    (represents : ∀ slot, ⇑(vector slot) =ᵐ[dx Ω] (field slot).f) :
    ⟪vector, multiplication rank domain ψ continuous vector⟫ = observation Ω ψ field := by
  let term := fun slot pos => ψ pos * ((‖(field slot).f pos‖ ^ 2 : ℝ) : ℂ)
  have agree (slot) : (fun pos => mulOp domain ψ continuous (vector slot) pos * conj (vector slot pos))
      =ᵐ[dx Ω] term slot := by
    filter_upwards [mulOp_ae domain ψ continuous (vector slot), represents slot] with pos value rep
    rw [value, rep, mul_assoc, Complex.mul_conj, ← Complex.sq_norm]
  have integrable (slot) : Integrable (term slot) (dx Ω) :=
    ((Lp.memLp (mulOp domain ψ continuous (vector slot))).integrable_mul
      (Lp.memLp (vector slot)).star).congr (agree slot)
  rw [PiLp.inner_apply, observation]
  simp only [Complex.ofReal_sum, Finset.mul_sum]
  change _ = ∫ pos, ∑ slot, term slot pos ∂dx Ω
  rw [integral_finsetSum _ (fun slot _ => integrable slot)]
  refine Finset.sum_congr rfl fun slot _ => ?_
  rw [inner_pair]
  exact integral_congr_ae (agree slot)

theorem weighted_gap (domain : Domain Ω) {ψ : Func d} (continuous : Continuous ψ)
    {size : ℝ} (positive : 0 ≤ size) (bound : ∀ pos ∈ Ω, ‖ψ pos‖ ≤ size)
    (projection : FullSpec.MatrixProjection Ω rank) (base changed : Frame Ω rank) (cut : Cut) (freq : ℝ) :
    ‖weighted projection changed cut ψ freq - weighted projection base cut ψ freq‖ ≤
      size * projectorDistance base changed cut freq := by
  let space := spanPair base changed cut freq
  let left : range (base.lowVectors cut freq) ⊆ space := fun _ hi => Submodule.subset_span (.inl hi)
  let right : range (changed.lowVectors cut freq) ⊆ space := fun _ hi => Submodule.subset_span (.inr hi)
  let weight := space.orthogonalProjectionOnto.toLinearMap.comp
    ((multiplication rank domain ψ continuous).comp space.subtype)
  have trace (frame : Frame Ω rank) (inside : range (frame.lowVectors cut freq) ⊆ space) :
      LinearMap.trace ℂ space (weight ∘ₗ projector (includeModes inside)) =
        ∑ index ∈ frame.low cut freq, observation Ω ψ (frame.field index) := by
    rw [weighted_projection]
    conv_rhs => rw [← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun index _ => ?_
    change ⟪includeModes inside index, space.orthogonalProjectionOnto
      (multiplication rank domain ψ continuous (frame.vector index.val))⟫ = _
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    exact observation_eq domain continuous (frame.represents index.val)
  simp only [weighted, sub_sub_sub_cancel_right]
  rw [← trace changed right, ← trace base left, ← map_sub, ← LinearMap.comp_sub]
  refine norm_trace_comp_le_op_mul_traceNorm _ _ positive ?_
  exact fun vector => (space.norm_orthogonalProjectionOnto_apply_le _).trans
    (multiplication_bound domain continuous positive bound vector.val)

end Weyl.VectorWall
