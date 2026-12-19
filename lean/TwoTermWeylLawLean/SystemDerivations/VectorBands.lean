module
public import TwoTermWeylLawLean.SystemDerivations.MatrixWindows

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Classical Topology ComplexInnerProductSpace

namespace Weyl.VectorWall
open Upgrade58.NonlocalRobinTraceNorm

variable {d rank : ℕ} {Ω : Set (V d)} {base changed : Frame Ω rank}
  {space : Submodule ℂ (Bulk Ω rank)} [FiniteDimensional ℂ space] {cut : Cut} {freq : ℝ}

theorem Frame.expand (frame : Frame Ω rank) (vector : Bulk Ω rank) :
    HasSum (fun index => ⟪frame.vector index, vector⟫ • frame.vector index) vector := by
  have total : (Submodule.span ℂ (range frame.vector))ᗮ = ⊥ := by
    refine bot_unique fun other orth => (Submodule.mem_bot _).mpr ?_
    have closed : IsClosed {item : Bulk Ω rank | ⟪item, other⟫ = 0} :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    have subset : (Submodule.span ℂ (range frame.vector) : Set (Bulk Ω rank)) ⊆
        {item | ⟪item, other⟫ = 0} := fun item member =>
      (Submodule.mem_orthogonal _ _).mp orth item member
    exact inner_self_eq_zero.mp (closure_minimal subset closed (frame.complete other))
  simpa only [HilbertBasis.repr_apply_apply, HilbertBasis.coe_mkOfOrthogonalEqBot] using
    (HilbertBasis.mkOfOrthogonalEqBot frame.orth total).hasSum_repr vector

theorem Frame.partition (frame : Frame Ω rank) (cut : Cut) {width : ℝ}
    (positive : 0 < freq) (gap : 0 < width) :
    ∃ (split : ℕ) (group : ℕ → ℕ), (∀ label, (group ⁻¹' {label}).Finite) ∧
      group ⁻¹' {0} = ↑(frame.low cut freq) ∧
      (∀ level < split, spanWidth width level ≤ freq) ∧
      ∀ index, spanRule split freq width (Real.sqrt (frame.μ index) - freq) (group index) := by
  let split := Nat.find (span_large gap freq)
  have limit : freq < spanWidth width split := Nat.find_spec (span_large gap freq)
  choose assign rule using span_index positive gap limit
  let group := fun index => if index ∈ frame.low cut freq then 0 else
    assign (Real.sqrt (frame.μ index) - freq)
  have first : group ⁻¹' {0} = ↑(frame.low cut freq) := by
    ext index
    by_cases member : index ∈ frame.low cut freq <;> simp [group, member, (rule _).1]
  have cases' (index) : spanRule split freq width (Real.sqrt (frame.μ index) - freq) (group index) := by
    dsimp only [group]
    split
    · exact ⟨by omega, fun _ _ eq => by omega, fun _ eq => by omega⟩
    · exact (rule _).2
  refine ⟨split, group, ?_, first, fun level lower =>
    le_of_not_gt (Nat.find_min (span_large gap freq) lower), cases'⟩
  have bounded (label : ℕ) (upper : ℝ)
      (bound : ∀ index, group index = label → Real.sqrt (frame.μ index) - freq ≤ upper) :
      (group ⁻¹' {label}).Finite := by
    refine (frame.low .closed (freq + upper)).finite_toSet.subset ?_
    intro index hi
    apply (mem_low _ _ _ _).mpr
    change frame.μ index ≤ _
    by_cases pos : 0 ≤ frame.μ index
    · exact (Real.sq_sqrt pos).ge.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _)
        (by linarith [bound index hi]) 2)
    exact (le_of_not_ge pos).trans (sq_nonneg _)
  rintro (_|_|level)
  · rw [first]; exact Finset.finite_toSet _
  · exact bounded 1 width fun index member => (cases' index).1 member
  by_cases near : level < split
  · exact bounded _ (2 * spanWidth width level) fun index member =>
      ((cases' index).2.1 level near member).2
  exact bounded _ (2 * spanWidth freq (level - split)) fun index member =>
    ((cases' index).2.2 (level - split) (by omega)).2

def compressBand (space : Submodule ℂ (Bulk Ω rank)) [FiniteDimensional ℂ space]
    (frame : Frame Ω rank) (indices : Finset ℕ) : space →ₗ[ℂ] space :=
  ∑ index ∈ indices, ((innerSL ℂ (frame.vector index)).toLinearMap.comp space.subtype).smulRight
    (space.orthogonalProjectionOnto (frame.vector index))

theorem compress_apply (frame : Frame Ω rank) (indices : Finset ℕ) (vector : space) :
    compressBand space frame indices vector = space.orthogonalProjectionOnto
      (∑ index ∈ indices, ⟪frame.vector index, vector.val⟫ • frame.vector index) := by
  rw [compressBand, LinearMap.sum_apply, map_sum]
  simp only [map_smul]
  rfl

theorem compress_enum (frame : Frame Ω rank) (indices : Finset ℕ) (vector : space) :
    compressBand space frame indices vector = ∑ slot, ⟪frame.band indices slot, vector.val⟫ •
      space.orthogonalProjectionOnto (frame.band indices slot) := by
  rw [compress_apply, map_sum, ← Finset.sum_coe_sort]
  simp only [map_smul]
  exact (indices.equivFin.symm.sum_comp (fun index : ↥indices => ⟪frame.vector index, vector.val⟫ •
    space.orthogonalProjectionOnto (frame.vector index))).symm

omit [FiniteDimensional ℂ space] in
theorem included_orth (inside : range (base.lowVectors cut freq) ⊆ space) :
    Orthonormal ℂ (includeModes inside) := by
  have orth : Orthonormal ℂ (base.lowVectors cut freq) :=
    base.orth.comp Subtype.val Subtype.val_injective
  exact ⟨orth.1, fun _ _ different => orth.2 different⟩

omit [FiniteDimensional ℂ space] in
theorem included_rank (inside : range (base.lowVectors cut freq) ⊆ space) :
    (Module.finrank ℂ (LinearMap.range (projector (includeModes inside))) : ℝ) =
      count base.μ cut 1 freq := by
  rw [projector_rank (included_orth inside), Fintype.card_coe, low_count]

theorem compress_low (inside : range (base.lowVectors cut freq) ⊆ space) :
    compressBand space base (base.low cut freq) = projector (includeModes inside) := by
  apply LinearMap.ext
  intro vector
  rw [compress_apply, projector_apply, map_sum, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun index _ => ?_
  rw [map_smul]
  have projected : space.orthogonalProjectionOnto (base.vector index.val) = includeModes inside index :=
    space.orthogonalProjectionOnto_mem_subspace_eq_self (includeModes inside index)
  rw [projected]
  rfl

theorem compress_tail (inside : range (base.lowVectors cut freq) ⊆ space) (group : ℕ → ℕ)
    (finite : ∀ label, (group ⁻¹' {label}).Finite) (first : group ⁻¹' {0} = ↑(base.low cut freq))
    (split : ℕ) (vector : space) :
    let block := fun label => compressBand space base (finite label).toFinset
    HasSum (fun level : ℕ => block (level + split + 2) vector)
      (((LinearMap.id : space →ₗ[ℂ] space) - projector (includeModes inside) - block 1 -
        ∑ level : Fin split, block (level.val + 2)) vector) := by
  let block := fun label => compressBand space base (finite label).toFinset
  have zero : block 0 = projector (includeModes inside) := by
    have equal : (finite 0).toFinset = base.low cut freq := by
      ext index; rw [Set.Finite.mem_toFinset, first, Finset.mem_coe]
    unfold block; rw [equal, compress_low inside]
  have total : HasSum (fun label => block label vector) vector := by
    have grouped := ((base.expand vector.val).tsum_fiberwise group).mapL space.orthogonalProjectionOnto
    rw [space.orthogonalProjectionOnto_mem_subspace_eq_self vector] at grouped
    refine grouped.congr_fun fun label => ?_
    unfold block
    rw [compress_apply]
    congr 1
    let := (finite label).fintype
    rw [tsum_fintype]
    symm
    exact Finset.sum_bij (fun index _ => index.val) (fun index _ =>
      (finite label).mem_toFinset.mpr index.property) (fun _ _ _ _ eq => Subtype.ext eq)
      (fun index hi => ⟨⟨index, (finite label).mem_toFinset.mp hi⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  have tail := (hasSum_nat_add_iff' split).mpr ((hasSum_nat_add_iff' 2).mpr total)
  change HasSum (fun level : ℕ => block (level + split + 2) vector)
    (((LinearMap.id : space →ₗ[ℂ] space) - projector (includeModes inside) - block 1 -
      ∑ level : Fin split, block (level.val + 2)) vector)
  rw [LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.sum_apply, ← zero]
  rw [Finset.sum_range_succ, Finset.sum_range_one, ← Fin.sum_univ_eq_sum_range
    (fun level => block (level + 2) vector), ← sub_sub] at tail
  exact tail

theorem compress_rank (frame : Frame Ω rank) (indices : Finset ℕ)
    {proj : space →ₗ[ℂ] space} (orth : IsOrthProj (H := ↥space) proj) :
    traceNorm (compressBand space frame indices ∘ₗ proj) ≤ indices.card := by
  let modes := frame.band indices
  let active := Submodule.span ℂ (range modes)
  have : FiniteDimensional ℂ active := FiniteDimensional.span_of_finite _ (finite_range modes)
  let vectors := fun slot => (⟨modes slot, Submodule.subset_span (mem_range_self slot)⟩ : active)
  have basis : Orthonormal ℂ vectors :=
    ⟨(frame.band_orth indices).1, fun _ _ different => (frame.band_orth indices).2 different⟩
  have equal : compressBand space frame indices = across active space ∘ₗ projector vectors ∘ₗ
      across space active := by
    apply LinearMap.ext
    intro vector
    rw [compress_enum, LinearMap.comp_apply, LinearMap.comp_apply, projector_apply, map_sum]
    refine Finset.sum_congr rfl fun slot _ => ?_
    rw [map_smul]
    change _ = ⟪vectors slot, active.orthogonalProjectionOnto vector.val⟫ • _
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    rfl
  refine (traceNorm_comp_le_mul_op _ _ zero_le_one (proj_contract orth)).trans ?_
  rw [mul_one, equal]
  refine (compress_le (projector vectors)).trans ?_
  rw [traceNorm_orthProj_eq_rank (projector_orth basis), projector_rank basis, Fintype.card_fin]

theorem compress_cross (frame : Frame Ω rank) (indices : Finset ℕ)
    (inside : range (changed.lowVectors cut freq) ⊆ space) :
    traceNorm (compressBand space frame indices ∘ₗ projector (includeModes inside)) ≤
      traceNorm (Compression.block (frame.band indices) (changed.band (changed.low cut freq))) := by
  let left := frame.band indices
  let right := changed.band (changed.low cut freq)
  let active := Compression.active left right
  have member (slot) : right slot ∈ space := inside
    (mem_range_self ((changed.low cut freq).equivFin.symm slot))
  have expand (vector : space) : (projector (includeModes inside) vector).val =
      ∑ slot, ⟪right slot, vector.val⟫ • right slot := by
    rw [← compress_low inside, compress_enum]
    change space.subtype (∑ slot, ⟪right slot, vector.val⟫ • space.orthogonalProjectionOnto (right slot)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun slot _ => ?_
    rw [map_smul]
    exact congrArg (fun item : space => ⟪right slot, vector.val⟫ • item.val)
      (space.orthogonalProjectionOnto_mem_subspace_eq_self (⟨right slot, member slot⟩ : space))
  have equal : compressBand space frame indices ∘ₗ projector (includeModes inside) =
      across active space ∘ₗ Compression.block left right ∘ₗ across space active := by
    apply LinearMap.ext
    intro vector
    rw [LinearMap.comp_apply, compress_enum, expand]
    simp only [Compression.block, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe, innerSL_apply_apply, LinearMap.toSpanSingleton_apply,
      map_sum, map_smul, inner_sum, inner_smul_right, Finset.sum_smul]
    refine Finset.sum_congr rfl fun first _ => Finset.sum_congr rfl fun second _ => ?_
    have project : ⟪Compression.right left right second, across space active vector⟫ =
        ⟪right second, vector.val⟫ := Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left
          (Compression.right left right second) vector.val
    rw [project, smul_smul, mul_comm]
    rfl
  rw [equal]
  exact compress_le _

end Weyl.VectorWall
