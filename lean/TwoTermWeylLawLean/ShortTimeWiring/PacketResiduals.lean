module
public import TwoTermWeylLawLean.ShortTimeWiring.WeightedTauber

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ComplexInnerProductSpace ComplexConjugate

namespace Weyl.ShortTime
open Dyn Dirichlet Boundary

variable {d : ℕ} {Ω D : Set (V d)} {spectrum : Spectrum d}

def freeFlight (domain : Domain Ω) (weight : Func d) (h : ℝ) (center momentum : V d)
    (time : ℝ) : Space Ω :=
  (bounded_memLp domain.2.2.1 domain.2.2.2.1
    (freeWave_contDiff_space h center momentum 0 (weightedProfile domain weight h center) time).continuous).toLp _

def launchPair (domain : Domain Ω) (h width : ℝ) (center momentum : V d)
    (left right : Space Ω) : ℂ :=
  ((2 * Real.pi * h) ^ d : ℝ)⁻¹ • ∫ point in ball (center, momentum) width,
    ⟪left, packetLp domain h point.1 point.2⟫ * ⟪packetLp domain h point.1 point.2, right⟫

def LaunchBounds (domain : Domain Ω) (h width : ℝ) (center momentum : V d)
    (packet difference : Space Ω) (bound : ℝ) : Prop :=
  ‖difference‖ ≤ bound ∧
  (∀ test, ‖⟪packet, test⟫ - launchPair domain h width center momentum packet test‖ ≤
    bound * h ^ 4 * ‖test‖) ∧
  ∀ test, ‖launchPair domain h width center momentum test difference‖ ≤ bound * h ^ 4 * ‖test‖

theorem LaunchBounds.overlap {domain : Domain Ω} {h width bound : ℝ} {center momentum : V d}
    {packet difference : Space Ω} (bounds : LaunchBounds domain h width center momentum packet difference bound)
    (size : ‖packet‖ ≤ bound) : ‖⟪packet, difference⟫‖ ≤ 2 * bound ^ 2 * h ^ 4 := by
  obtain ⟨bounded, outside, inside⟩ := bounds
  have pos := (norm_nonneg packet).trans size
  have estimate := (norm_sub_le_norm_sub_add_norm_sub ⟪packet, difference⟫
    (launchPair domain h width center momentum packet difference) 0)
  rw [sub_zero, sub_zero] at estimate
  exact (estimate.trans (add_le_add
    ((outside difference).trans (mul_le_mul_of_nonneg_left bounded (by positivity)))
    ((inside packet).trans (mul_le_mul_of_nonneg_left size (by positivity))))).trans_eq (by ring)

def PacketResidual (domain : Domain Ω) (_basis : BasisFor Ω D 0 spectrum)
    (center momentum : V d) (width : ℝ) (packet free : Space Ω)
    (model : ℂ) (h time bound : ℝ) (positive : 0 ≤ time) : Prop :=
  ∃ (beam velocity : ℝ → Func d) (error : ℝ)
    (field : ∀ step ∈ Icc 0 time, MemLp (beam step) 2 (dx Ω))
    (speed : ∀ step ∈ Icc 0 time, MemLp (velocity step) 2 (dx Ω))
    (second : ∀ step ∈ Icc 0 time, MemLp (lap (beam step)) 2 (dx Ω)),
  0 ≤ error ∧ ‖packet‖ ≤ bound ∧ time / h * error ≤ bound * h ^ 4 ∧
  ‖packet - (field 0 ⟨le_rfl, positive⟩).toLp _‖ ≤ bound * h ^ 4 ∧
  LaunchBounds domain h width center momentum packet ((field time ⟨positive, le_rfl⟩).toLp _ - free) bound ∧
  ‖⟪packet, free⟫ - model‖ ≤ bound * h ^ 4 ∧
  (∀ index, ∀ step ∈ Icc 0 time,
    HasDerivAt (fun arg => pair Ω (beam arg) (spectrum.φ index).f)
      (pair Ω (velocity step) (spectrum.φ index).f) step) ∧
  (∀ index, ∀ step ∈ Icc 0 time,
    pair Ω (fun pos => -lap (beam step) pos) (spectrum.φ index).f =
      (spectrum.μ index : ℂ) * pair Ω (beam step) (spectrum.φ index).f) ∧
  (∀ index, ContinuousOn (fun step => pair Ω (fun pos => Complex.I * (h : ℂ) * velocity step pos +
    (h : ℂ) ^ 2 * lap (beam step) pos) (spectrum.φ index).f) (Icc 0 time)) ∧
  ∀ step, ∀ valid : step ∈ Icc 0 time,
    ‖((speed step valid).const_mul (Complex.I * (h : ℂ))).add
      ((second step valid).const_mul ((h : ℂ) ^ 2)) |>.toLp _‖ ≤ error

theorem PacketResidual.comparison {domain : Domain Ω} {basis : BasisFor Ω D 0 spectrum}
    {center momentum : V d} {width : ℝ} {packet free : Space Ω}
    {model : ℂ} {h time bound : ℝ} {positive : 0 ≤ time} (small : 0 < h)
    (data : PacketResidual domain basis center momentum width packet free model h time bound positive) :
    ‖corr h basis packet time - model‖ ≤ (4 * bound ^ 2 + bound) * h ^ 4 := by
  obtain ⟨beam, velocity, error, field, speed, second, nonneg, size, budget, initial, launch, euclidean,
    derivative, green, continuous, residual⟩ := data
  let start := (field 0 ⟨le_rfl, positive⟩).toLp (beam 0)
  let finish := (field time ⟨positive, le_rfl⟩).toLp (beam time)
  have distance : ‖unitary h basis time packet - unitary h basis time start‖ ≤ bound * h ^ 4 := by
    have linear : unitary h basis time (packet - start) =
        unitary h basis time packet - unitary h basis time start := by
      apply (hilbertBasis basis).repr.injective
      ext index
      change Dyn.coeff basis (unitary h basis time (packet - start)) index =
        ((hilbertBasis basis).repr (unitary h basis time packet - unitary h basis time start)) index
      rw [map_sub, FunLike.coe_sub, Pi.sub_apply]
      change Dyn.coeff basis (unitary h basis time (packet - start)) index =
        Dyn.coeff basis (unitary h basis time packet) index - Dyn.coeff basis (unitary h basis time start) index
      rw [coeff_unitary, coeff_unitary, coeff_unitary]
      change phaseMul h spectrum time index * ((hilbertBasis basis).repr (packet - start) index) = _
      rw [map_sub, FunLike.coe_sub, Pi.sub_apply, mul_sub]; rfl
    rw [← linear, norm_unitary]
    exact initial
  have propagation : ‖unitary h basis time start - finish‖ ≤ bound * h ^ 4 := by
    rw [norm_sub_rev]
    exact (duhamel_L2 basis small positive nonneg beam velocity field speed second
      derivative green continuous residual).trans budget
  have terminal : ‖⟪packet, finish⟫ - model‖ ≤ 2 * bound ^ 2 * h ^ 4 + bound * h ^ 4 := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ ⟪packet, free⟫ _).trans (add_le_add ?_ euclidean)
    rw [← inner_sub_right]
    exact launch.overlap size
  refine (norm_sub_le_norm_sub_add_norm_sub _ ⟪packet, finish⟫ _).trans ?_
  unfold corr
  rw [← inner_sub_right]
  have estimate := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add distance propagation)
  exact (add_le_add ((norm_inner_le_norm _ _).trans
    (mul_le_mul size estimate (norm_nonneg _) ((norm_nonneg _).trans size))) terminal).trans_eq (by ring)

def AllPacketResiduals : Prop :=
  ∀ (d : ℕ) (Ω : Set (V d)) (domain : Domain Ω) (D : Set (V d)), Partition Ω D →
  ∀ (spectrum : Spectrum d) (basis : BasisFor Ω D 0 spectrum) (weight : Func d)
    (smooth : ContDiff ℝ ∞ weight) (β : ℝ), 0 < β → β < 1 / 2 → ∀ short : ℝ, 0 < short →
    ∃ (scale bound limit : ℝ) (minimum : ℕ), 0 < scale ∧ 0 ≤ bound ∧ 0 < limit ∧
      ∀ h : ℝ, 0 < h → h ≤ limit → ∀ length : ℕ, minimum ≤ length →
        (length : ℝ) ≤ scale * Real.log h⁻¹ →
        ∀ state ∈ Budget.good Ω (2 + diam Ω) short length (h ^ β),
        ∀ radius ∈ Icc (1 / 2 : ℝ) (3 / 2), ∀ time : ℝ, ∀ positive : 0 ≤ time,
        time ≤ Budget.duration Ω length (h ^ β) state →
          PacketResidual domain basis state.1 (radius • state.2.val) (h ^ β / 32)
            (weightedPacketLp domain h smooth state.1 (radius • state.2.val))
            (freeFlight domain weight h state.1 (radius • state.2.val) time)
            (freeDensityCorr (profileDens domain weight h state.1) h (radius • state.2.val) time)
            h time bound positive

theorem freeDensityCorr_neg (weight : V d → ℝ) (h : ℝ) (momentum : V d) (time : ℝ) :
    freeDensityCorr weight h momentum (-time) = conj (freeDensityCorr weight h momentum time) := by
  unfold freeDensityCorr
  rw [← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun point => ?_)
  dsimp only
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  rw [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  push_cast; ring

theorem weighted_of_residuals (inputs : AllPacketResiduals) : AllWeightedPacketComparison := by
  intro d Ω domain D partition spectrum basis weight smooth β lower upper short pos
  obtain ⟨scale, bound, limit, minimum, hs, hb, hl, beams⟩ :=
    inputs d Ω domain D partition spectrum basis weight smooth β lower upper short pos
  refine ⟨scale, 4 * bound ^ 2 + bound, limit, minimum, hs, by positivity, hl, ?_⟩
  intro h small high length large inside state safe radius band time admissible
  have estimate := (beams h small high length large inside state safe radius band |time|
    (abs_nonneg _) admissible).comparison small
  rcases le_total 0 time with positive | negative
  · rwa [abs_of_nonneg positive] at estimate
  rwa [abs_of_nonpos negative, corr_neg, freeDensityCorr_neg, ← map_sub, Complex.norm_conj] at estimate

end Weyl.ShortTime
