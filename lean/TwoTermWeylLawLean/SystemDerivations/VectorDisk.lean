module
public import TwoTermWeylLawLean.SystemDerivations.VectorRealization
public import TwoTermWeylLawLean.BallDomain

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Classical Topology ContDiff ComplexInnerProductSpace

namespace Weyl.VectorWall
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω : Set (V d)}

def freeProjection (Ω : Set (V d)) : FullSpec.MatrixProjection Ω 1 where
  P _ := 0
  smooth _ _ := contDiff_const
  hermitian _ _ := by simp [Matrix.IsHermitian]
  idem _ _ := by simp

def oneSlot (Ω : Set (V d)) : SpaceY Ω →L[ℂ] Surface Ω 1 :=
  let embed : SpaceY Ω →ₗ[ℂ] Surface Ω 1 :=
    { toFun := fun scalar => WithLp.toLp 2 fun _ => scalar
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  embed.mkContinuous 1 fun scalar => by
    apply le_of_sq_le_sq _ (by positivity)
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, one_mul]
    exact le_rfl

theorem rank_one_realization (domain : Domain Ω) (operator : Term Ω 1)
    (symmetric : operator.IsSymmetric) : ∃ frame, Realizes (freeProjection Ω) operator frame := by
  let scalar : Operator Ω := (PiLp.proj 2 _ 0).comp (operator.comp (oneSlot Ω))
  have symm : scalar.IsSymmetric := by
    intro left right
    have equality := symmetric (oneSlot Ω left) (oneSlot Ω right)
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_one, Fin.sum_univ_one] at equality
    exact equality
  obtain ⟨spectrum, realized⟩ := realization domain ∅ symm
  let modes : ℕ → Bulk Ω 1 := fun index => WithLp.toLp 2 fun _ => modeVector realized index
  have orth : Orthonormal ℂ modes := by
    apply orthonormal_iff_ite.mpr
    intro first second
    rw [PiLp.inner_apply, Fin.sum_univ_one]
    exact orthonormal_iff_ite.mp (mode_orth realized) first second
  have total : ∀ other, (∀ index, ⟪modes index, other⟫ = 0) → other = 0 := by
    intro other zero
    apply PiLp.ext
    intro slot
    obtain rfl : slot = 0 := Subsingleton.elim _ _
    apply Lp.ext
    refine EventuallyEq.trans (realized.2.2.1 (other 0) (Lp.memLp _) ?_) (Lp.coeFn_zero _ _ _).symm
    intro index
    have overlap := zero index
    rw [PiLp.inner_apply, Fin.sum_univ_one] at overlap
    change ⟪modeVector realized index, other 0⟫ = 0 at overlap
    rw [inner_pair] at overlap
    exact (pair_congr EventuallyEq.rfl (realized.1 index).1.choose.1.1.coeFn_toLp.symm).trans overlap
  refine realization_of_modes domain orth total realized.2.2.2 ?_
  intro index
  have mode := (realized.1 index).1
  let field : Section d 1 := fun _ => spectrum.φ index
  have valid : Allowed (freeProjection Ω) field :=
    ⟨fun _ => mode.choose.1, Eventually.of_forall fun _ => by simp [freeProjection]⟩
  refine ⟨field, fun _ => mode.choose.1.1.coeFn_toLp, valid, fun _ => (realized.1 index).2, ?_⟩
  intro test admissible
  have essential : Essential Ω ∅ (test 0) := ⟨admissible.1 0, by simp⟩
  have wall : boundary valid = oneSlot Ω (traceY mode.choose.1) := by
    apply PiLp.ext
    intro slot
    rfl
  rw [wall, PiLp.inner_apply, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
  exact mode.choose_spec (test 0) essential

abbrev disk := ball (0 : V 2) 1

theorem disk_pair : ∃ base changed : Frame disk 1, ∃ natural : Realizes (freeProjection disk) 0 base,
    Realizes (freeProjection disk) (ContinuousLinearMap.id ℂ _) changed ∧
    Variation (freeProjection disk) 1 base natural := by
  have domain : Domain disk := Ball.unit_ball_domain (dim := 2) le_rfl
  obtain ⟨base, natural⟩ := rank_one_realization domain 0 (by intro left right; simp)
  obtain ⟨changed, realized⟩ := rank_one_realization domain (ContinuousLinearMap.id ℂ _)
    (fun _ _ => rfl)
  exact ⟨base, changed, natural, realized, variation_of_realization domain 1 natural⟩

theorem populated_bands (base changed : Frame Ω 1) :
    ∀ᶠ freq : ℝ in atTop, ∀ cut, (changed.low cut freq).Nonempty ∧
      ∃ indices : Finset ℕ, indices.Nonempty ∧
        ∀ index ∈ indices, freq + 1 ≤ Real.sqrt (base.μ index) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_gt_atTop (changed.μ 0)]
    with freq large above cut
  have low : changed.μ 0 < freq ^ 2 := above.trans_le (by nlinarith)
  obtain ⟨index, high⟩ := (base.discrete.eventually (eventually_ge_atTop ((freq + 1) ^ 2))).exists
  refine ⟨⟨0, (mem_low _ _ _ _).mpr ?_⟩, {index}, Finset.singleton_nonempty _, ?_⟩
  · cases cut
    · exact low.le
    · exact low
  intro other member
  rw [Finset.mem_singleton.mp member]
  exact Real.le_sqrt_of_sq_le high

example : ∃ base changed : Frame (ball (0 : V 2) 1) 1,
    ∃ natural : Realizes (freeProjection disk) 0 base,
    ∃ realized : Realizes (freeProjection disk) (ContinuousLinearMap.id ℂ _) changed,
      Variation (freeProjection disk) 1 base natural ∧
      (∀ᶠ freq : ℝ in atTop, ∀ cut, (changed.low cut freq).Nonempty ∧
        ∃ indices : Finset ℕ, indices.Nonempty ∧
          ∀ index ∈ indices, freq + 1 ≤ Real.sqrt (base.μ index)) ∧
      ∀ cut freq, 0 < freq → ∀ indices : Finset ℕ,
        (∀ index ∈ indices, freq + 1 ≤ Real.sqrt (base.μ index)) →
        traceNorm (Compression.block (base.band indices) (changed.band (changed.low cut freq))) ≤
          Real.sqrt (traceMass natural indices) * Real.sqrt (traceMass realized (changed.low cut freq)) /
            (2 * freq) := by
  obtain ⟨base, changed, natural, realized, variation⟩ := disk_pair
  refine ⟨base, changed, natural, realized, variation, populated_bands base changed, ?_⟩
  intro cut freq positive indices separated
  simpa only [one_mul, mul_one] using (variation _ ContinuousLinearMap.norm_id_le changed realized
    cut freq 1 positive one_pos indices separated).1

end Weyl.VectorWall
