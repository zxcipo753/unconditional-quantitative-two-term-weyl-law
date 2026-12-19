import TwoTermWeylLawLean

open Lean Set Filter MeasureTheory Asymptotics Metric BigOperators
open scoped RealInnerProductSpace ContDiff Topology ENNReal ComplexConjugate
open Weyl

-- 1. Independent transcription of Theorem A (`main.tex:180–205`)
example : TheoremA =
    (∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
      (∃ E : Set (State d), E ⊆ Ω ×ˢ univ ∧ liouville Ω E = 0 ∧
        ∀ z : State d, z.1 ∈ Ω → z ∉ E → ∃ o, Regular Ω z o ∧
          ∀ I γ, Generalized Ω z I γ → ∀ s ∈ I, ∀ i : ℤ, o.t i ≤ s → s < o.t (i + 1) →
            γ s = compress Ω (o.atFlight i s) (o.u i)) ∧
      liouville Ω {z | Returns Ω z true} = 0) := rfl

-- 2. Independent transcription of Theorem B (`main.tex:210–242`)
example : TheoremB =
    ((∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
      ScalarB Ω ∧ HigherB Ω ∧ FormsB Ω ∧ ElasticB Ω ∧ StokesB Ω) ∧
      ∀ Ω : Set (V 3), Domain Ω → ∀ c : ℝ, 0 < c →
        PositiveLaw Ω (electricMode Ω) (fun u v => ∑ i, pair Ω (u i) (v i)) c
          (1 / (3 * Real.pi ^ 2 * c ^ 3)) 0) := rfl

-- 3. Quantifier check of Theorem C (`P1-1`, `main.tex:243–308`)
example : FullTheoremC =
    ((∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
        (∀ L : ℕ, ∀ ε : ℝ, 0 < ε → Measurable (W Ω L ε)) ∧
        ∀ (w : Wall) (β : ℝ), 0 < β → β < 1 / 2 → Spectral Ω (w.D Ω) 0 fun S =>
          ∀ c, InfimumBound d (err Ω w S c) (dynamicCost Ω β)) ∧
      (∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
        ∀ D, Partition Ω D → ∀ σ : V d → ℝ, MemLp σ ⊤ (area Ω) →
          ∀ β : ℝ, 0 < β → β < 1 / 2 →
            Spectral Ω D σ fun S => ∀ (c : Cut) (ψ : Func d), ContDiff ℝ ∞ ψ →
              InfimumBound d (fun t => ‖FullSpec.weightedRemainder Ω D S c ψ t‖) (dynamicCost Ω β)) ∧
      (∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
        ∀ D, Partition Ω D → ∀ σ : V d → ℝ, MemLp σ ⊤ (area Ω) →
          ∀ β : ℝ, 0 < β → β < 1 / 2 →
            ∀ {S₀ S₁ : Spectrum d} (hS₀ : BasisFor Ω D 0 S₀) (hS₁ : BasisFor Ω D σ S₁),
              ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop, ∀ c : Cut,
                FullSpec.specTraceNormDiff hS₀ hS₁ c r ≤ C * r ^ (d - 1) * FullSpec.dynamicInf Ω β r) ∧
      FullSpec.MatrixPerturbC ∧
      ((∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
        FullSpec.FormsC Ω ∧ FullSpec.ElasticC Ω ∧ FullSpec.StokesC Ω) ∧ FullSpec.MaxwellC)) := rfl

-- 4. Quantifier check of Theorem D (`P1-2`, `main.tex:329–395`)
example : FullTheoremD =
    ((∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
      (FullSpec.sharpIndex d 2 = 1 ∧
        ∀ M, Majorants Ω M → ∀ β : ℝ, 0 < β → β < 1 / 2 →
          Tendsto (FullSpec.sharpPsi d M β) atTop atTop ∧
          FullSpec.ForAllCRemainders Ω (FullSpec.SmoothSharpRate Ω M β)) ∧
      (∀ M, Majorants Ω M → ∀ β : ℝ, 0 < β → β < 1 / 2 →
          Tendsto (saving (complexity d M) β) atTop atTop ∧
          FullSpec.ForAllCRemainders Ω (FullSpec.SmoothAltRate Ω M β)) ∧
      (Convex ℝ Ω → (∀ y ∈ frontier Ω, AnalyticAt ℝ (sd Ω) y) →
        FullSpec.ForAllCRemainders Ω (FullSpec.SharpAnalyticRate Ω)) ∧
      (Convex ℝ Ω → (∀ y ∈ frontier Ω, AnalyticAt ℝ (sd Ω) y) → FullSpec.AlgebraicWall Ω →
        FullSpec.ForAllCRemainders Ω (FullSpec.DoubleLogRate Ω)) ∧
      (FullSpec.AlgebraicWall Ω →
        FullSpec.ForAllCRemainders Ω (FullSpec.DoubleLogRate Ω))) ∧
      FullSpec.MaxwellD) := rfl

-- 5. Quantifier check of Theorem E (`P1-3`, `main.tex:431–470`)
example : FullTheoremE =
    ((∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
      (liouville Ω {z | Returns Ω z false} = 0 ∧
        ∀ᵐ x ∂dx Ω, directions d {v | Returns Ω (x, v) false} = 0) ∧
      (∀ D, Partition Ω D → ∀ σ : V d → ℝ, ContDiff ℝ ∞ σ →
        Spectral Ω D σ fun S => ∀ c,
          (∀ᵐ x ∂dx Ω, LocalLaw S c x) ∧
          (∀ ψ, ContDiff ℝ ∞ ψ → WeightedLaw Ω D S c ψ)) ∧
      (∀ D, Partition Ω D → ∀ σ : V d → ℝ, ContDiff ℝ ∞ σ →
        Spectral Ω D σ fun S => ∀ (c : Cut) (x : V d),
          FullSpec.QualifyingPoint Ω x → FullSpec.JointLocalLimit S c x) ∧
      FullSpec.WeightedRatesE Ω ∧
      (FullSpec.AlgebraicWall Ω → ∀ D, Partition Ω D → ∀ σ : V d → ℝ, ContDiff ℝ ∞ σ →
        Spectral Ω D σ fun S => ∀ c : Cut,
          (∀ K : Set (V d), IsCompact K → K ⊆ Ω → FullSpec.MaximalL2 S c K) ∧
          (∀ᵐ x ∂dx Ω, FullSpec.maximal S c x ≠ ⊤ ∧ LocalLaw S c x) ∧
          (∀ᵐ x ∂dx Ω, ∃ C : ℝ, 0 < C ∧ ∀ t ≥ Real.exp (Real.exp 1),
            |diagonal S c t x - a d * t ^ d| ≤ C * t ^ (d - 1) / FullSpec.doubleLog t))) ∧
      Spectral (ball (0 : V 3) 1) (frontier (ball (0 : V 3) 1)) 0
        fun S => ∀ c, ¬ LocalLaw S c 0) := rfl

open FullSpec in
example {d : ℕ} (Ω : Set (V d)) (rate : (ℝ → ℝ) → Prop) : ForAllCRemainders Ω rate =
    ((∀ wall : Wall, Spectral Ω (wall.D Ω) 0 fun spec => ∀ cut, rate (err Ω wall spec cut)) ∧
    (∀ partition, Partition Ω partition → ∀ coeff : V d → ℝ, MemLp coeff ⊤ (area Ω) →
      Spectral Ω partition coeff fun spec => ∀ cut weight, ContDiff ℝ ∞ weight →
        rate (fun t => ‖weightedRemainder Ω partition spec cut weight t‖)) ∧
    (∀ degree ≤ d, ∀ (wall : Wall) cut,
      rate (remainder Ω (positiveCount (hodgeMode (p := degree) Ω wall false) (formPair Ω) cut 1)
        (Nat.choose d degree * a d) (wall.sign * diffChoose (d - 1) degree * b d)) ∧
      rate (remainder Ω (positiveCount (hodgeMode (p := degree) Ω wall true) (formPair Ω) cut 1)
        (Nat.choose (d - 1) degree * a d) (wall.sign * diffChoose (d - 2) degree * b d))) ∧
    (∀ wall (lame shear : ℝ), 0 < shear → 0 < d * lame + 2 * shear → ∀ cut,
      let transverse := Real.sqrt shear
      let longitudinal := Real.sqrt (lame + 2 * shear)
      rate (remainder Ω (variationalCount (mixed Ω wall) (velocityMass Ω)
        (fun field => 2 * shear * strain Ω field + lame * mass Ω (div field)) cut 1)
        (a d * ((d - 1 : ℝ) * speedFactor d transverse + speedFactor d longitudinal))
        (wall.sign * b d * ((d - 3 : ℝ) * speedFactor (d - 1) transverse + speedFactor (d - 1) longitudinal)))) ∧
    (∀ visc : ℝ, 0 < visc → ∀ friction, HermitianTangential Ω friction → ∀ cut,
      rate (remainder Ω (variationalCount (fun field => mixed Ω .neumann field ∧
        ∀ᵐ pos ∂dx Ω, div field pos = 0) (velocityMass Ω) (slipEnergy Ω visc friction) cut 1)
        ((d - 1 : ℝ) * a d * speedFactor d (Real.sqrt visc))
        ((d - 3 : ℝ) * b d * speedFactor (d - 1) (Real.sqrt visc)))) ∧
    (∀ partition, Partition Ω partition → ∀ sigma : V d → ℝ, MemLp sigma ⊤ (area Ω) →
      ∀ {base changed : Spectrum d} (natural : BasisFor Ω partition 0 base)
        (perturbed : BasisFor Ω partition sigma changed) cut,
      rate (specTraceNormDiff natural perturbed cut)) ∧
    (∀ rank (projection : MatrixProjection Ω rank) (base changed : MatrixSpec Ω rank),
      MatrixFormPerturb Ω projection base changed → ∀ bulk face : ℝ,
      (∀ β : ℝ, 0 < β → β < 1 / 2 → InfimumBound d
        (remainder Ω (count base.μ .closed 1) bulk face) (dynamicCost Ω β)) →
      ∀ cut, rate (remainder Ω (count changed.μ cut 1) bulk face)) ∧
    (∀ error, (∀ β : ℝ, 0 < β → β < 1 / 2 → InfimumBound d error (dynamicCost Ω β)) →
      rate error)) := rfl

open VectorWall FullSpec in
example {d rank : ℕ} {Ω : Set (V d)} (projection : MatrixProjection Ω rank)
    (operator : Term Ω rank) (frame : Frame Ω rank) : Realizes projection operator frame =
    (∀ index, ∃ valid : Allowed projection (frame.field index),
      (∀ slot, ContDiffOn ℝ ∞ (frame.field index slot).f Ω) ∧
      ∀ test, ∀ adm : Allowed projection test,
        (∑ slot, ∑ coord, pair Ω ((frame.field index slot).g coord) ((test slot).g coord)) +
          inner ℂ (boundary adm) (operator (boundary valid)) =
        (frame.μ index : ℂ) * ∑ slot, pair Ω (frame.field index slot).f (test slot).f) := rfl

open VectorWall FullSpec in
example {d rank : ℕ} {Ω : Set (V d)} (projection : MatrixProjection Ω rank)
    (field : Section d rank) : Allowed projection field =
    ((∀ slot, H1 Ω (field slot)) ∧ ∀ᵐ pos ∂area Ω,
      (projection.P pos).mulVec (fun slot => (field slot).tr pos) = 0) := rfl

open VectorWall FullSpec in
example {d rank : ℕ} {Ω : Set (V d)} (projection : MatrixProjection Ω rank)
    (frame : Frame Ω rank) (cut : Cut) (ψ : Func d) (t : ℝ) : weighted projection frame cut ψ t =
    ((∑ index ∈ frame.low cut t, ∫ pos, ψ pos * ((∑ slot,
      ‖(frame.field index slot).f pos‖ ^ 2 : ℝ) : ℂ) ∂dx Ω) -
      (rank * (a d : ℂ) * ∫ pos, ψ pos ∂dx Ω) * (t : ℂ) ^ d -
      ((b d : ℂ) * ∫ pos, ψ pos * Matrix.trace (1 - projection.P pos - projection.P pos) ∂area Ω) *
        (t : ℂ) ^ (d - 1)) := rfl

open VectorWall FullSpec in
example : MatrixInputs =
    (∀ (dim : ℕ) (domain : Set (V dim)), Domain domain → ∀ rank : ℕ, 0 < rank →
      ∀ (projection : MatrixProjection domain rank) (radius : ℝ), 0 ≤ radius →
      (∀ operator : Term domain rank, operator.IsSymmetric → ‖operator‖ ≤ radius →
        EllipticResolvent projection operator) ∧ BoundaryHeat projection radius ∧
      ∀ base, ∀ natural : Realizes projection 0 base,
        NaturalData projection base ∧ Nonempty (CommonForm radius natural)) := rfl

open ShortTime SystemDerivations in
example : LocalAndGeometricInterfaces ↔
    LocalizedShellSymbols ∧ AllPacketResiduals ∧ AllBoundaryShortTimeDensityBound ∧
    (∀ (dim : ℕ) (domain : Set (V dim)), Domain domain → ScalarCollarWaves domain) ∧
    (∀ (dim : ℕ) (domain : Set (V dim)), Domain domain → SystemFormPerturbations domain) ∧
    FrozenScalarWaves ∧ InteriorKernels ∧ ConvexAlgebraicValencyInterface ∧
    BasuWongkewPathVolume ∧ SingularWallCover ∧ DyadicWaveParametrix ∧ BilliardObstructionInterface := by
  constructor
  · intro inputs
    exact ⟨inputs.localizedShells, inputs.packetResiduals, inputs.boundaryShortTimeDensity,
      inputs.collarWaves, inputs.systemFormPerturbations, inputs.frozenWaves, inputs.interiorKernels,
      inputs.convexAlgebraicValency, inputs.basuWongkew, inputs.singularWallCover, inputs.dyadicWindows,
      inputs.billiardObstruction⟩
  · rintro ⟨symbols, beams, density, collar, systems, scalar, interior, valency, paths, cover, rows, jets⟩
    exact ⟨symbols, beams, density, collar, systems, scalar, interior, valency, paths, cover, rows, jets⟩

-- P2-1 expanded ScalarOperatorD & Family gates
open FullSpec Upgrade58.NonlocalRobinTraceNorm in
example {d : ℕ} {Ω : Set (V d)} {rate : (ℝ → ℝ) → Prop} :
    ScalarOperatorFamily Ω rate =
    (∀ D, Partition Ω D → ∀ operator : Operator Ω, operator.IsSymmetric →
      ∀ {base changed : Spectrum d} (natural : Realization Ω D (constantOp Ω 0) base)
        (perturbed : Realization Ω D operator changed) (cut : Cut),
        rate (nonlocalDistance natural perturbed cut) ∧
        ∀ ψ, ContDiff ℝ ∞ ψ → rate (fun t => ‖weightedRemainder Ω D changed cut ψ t‖)) := rfl

open FullSpec Upgrade58.NonlocalRobinTraceNorm in
example {d : ℕ} {Ω : Set (V d)} {rate : (ℝ → ℝ) → Prop} :
    OperatorFamily Ω rate =
    ((∀ D, Partition Ω D → ∀ operator : Operator Ω, operator.IsSymmetric →
        ∀ {base changed : Spectrum d} (natural : Realization Ω D (constantOp Ω 0) base)
          (perturbed : Realization Ω D operator changed) (cut : Cut),
          rate (nonlocalDistance natural perturbed cut) ∧
          ∀ ψ, ContDiff ℝ ∞ ψ → rate (fun t => ‖weightedRemainder Ω D changed cut ψ t‖)) ∧
     (∀ rank : ℕ, 0 < rank → ∀ (projection : MatrixProjection Ω rank) (operator : VectorWall.Term Ω rank),
        operator.IsSymmetric → ∀ base, VectorWall.Realizes projection 0 base →
        ∀ changed, VectorWall.Realizes projection operator changed → ∀ cut,
          rate (VectorWall.projectorDistance base changed cut) ∧
          ∀ ψ, ContDiff ℝ ∞ ψ → rate (fun t => ‖VectorWall.weighted projection changed cut ψ t‖))) := rfl

open FullSpec in
example : ScalarOperatorD =
    (∀ (dim : ℕ) (domain : Set (V dim)), Domain domain →
      (∀ majorant, Majorants domain majorant → ∀ β : ℝ, 0 < β → β < 1 / 2 →
        ScalarOperatorFamily domain (SmoothSharpRate domain majorant β) ∧
        ScalarOperatorFamily domain (SmoothAltRate domain majorant β)) ∧
      (Convex ℝ domain → (∀ point ∈ frontier domain, AnalyticAt ℝ (sd domain) point) →
        ScalarOperatorFamily domain (SharpAnalyticRate domain)) ∧
      (Convex ℝ domain → (∀ point ∈ frontier domain, AnalyticAt ℝ (sd domain) point) →
        AlgebraicWall domain → ScalarOperatorFamily domain (DoubleLogRate domain)) ∧
      (AlgebraicWall domain → ScalarOperatorFamily domain (DoubleLogRate domain))) := rfl

open FullSpec in
example : OperatorD =
    (∀ (dim : ℕ) (domain : Set (V dim)), Domain domain →
      (∀ majorant, Majorants domain majorant → ∀ β : ℝ, 0 < β → β < 1 / 2 →
        OperatorFamily domain (SmoothSharpRate domain majorant β) ∧
        OperatorFamily domain (SmoothAltRate domain majorant β)) ∧
      (Convex ℝ domain → (∀ point ∈ frontier domain, AnalyticAt ℝ (sd domain) point) →
        OperatorFamily domain (SharpAnalyticRate domain)) ∧
      (Convex ℝ domain → (∀ point ∈ frontier domain, AnalyticAt ℝ (sd domain) point) →
        AlgebraicWall domain → OperatorFamily domain (DoubleLogRate domain)) ∧
      (AlgebraicWall domain → OperatorFamily domain (DoubleLogRate domain))) := rfl

open VectorWall FullSpec in
example : UniformC =
    (∀ (d : ℕ) (Ω : Set (V d)), Domain Ω → ∀ rank : ℕ, 0 < rank →
      ∀ (projection : MatrixProjection Ω rank) (radius : ℝ), 0 ≤ radius →
      (∀ operator : Term Ω rank, operator.IsSymmetric → ‖operator‖ ≤ radius →
        ∃ frame, Realizes projection operator frame) ∧
      ∀ base, Realizes projection 0 base → ∀ β : ℝ, 0 < β → β < 1 / 2 →
        (∃ bound : ℝ, 0 < bound ∧ ∀ᶠ t in atTop, ∀ operator : Term Ω rank,
          operator.IsSymmetric → ‖operator‖ ≤ radius → ∀ changed, Realizes projection operator changed →
          ∀ cut, projectorDistance base changed cut t ≤ bound * t ^ (d - 1) * dynamicInf Ω β t) ∧
        (∀ ψ, ContDiff ℝ ∞ ψ → ∃ bound : ℝ, 0 < bound ∧ ∀ᶠ t in atTop, ∀ operator : Term Ω rank,
          operator.IsSymmetric → ‖operator‖ ≤ radius → ∀ changed, Realizes projection operator changed →
          ∀ cut, ‖weighted projection changed cut ψ t‖ ≤ bound * t ^ (d - 1) * dynamicInf Ω β t)) := rfl

open Upgrade58.NonlocalRobinTraceNorm FullSpec in
example : NonlocalRobinOperatorC =
    (∀ (d : ℕ) (Ω : Set (V d)), Domain Ω → ∀ D, Partition Ω D →
      ∀ operator : Operator Ω, operator.IsSymmetric → ∀ β : ℝ, 0 < β → β < 1 / 2 →
      ∀ {base changed : Spectrum d} (natural : Realization Ω D (constantOp Ω 0) base)
        (perturbed : Realization Ω D operator changed),
        (∃ bound : ℝ, 0 < bound ∧ ∀ᶠ t in atTop, ∀ cut,
          nonlocalDistance natural perturbed cut t ≤ bound * t ^ (d - 1) * dynamicInf Ω β t) ∧
        (∀ cut ψ, ContDiff ℝ ∞ ψ → InfimumBound d (fun t => ‖weightedRemainder Ω D changed cut ψ t‖)
          (dynamicCost Ω β))) := rfl

-- Verify axioms of all core internal, conditional, and non-equivalence audit theorems
#print axioms Weyl.complete_agreement
#print axioms Weyl.Jet.Bridge.through_eight
#print axioms Weyl.centerE
#print axioms Weyl.Upgrade58.ball_center
#print axioms Weyl.Dyn.packetComparison_all
#print axioms Weyl.Dyn.exists_complex_heat_trace_expansion
#print axioms Weyl.Dyn.waveOp_finite_speed
#print axioms Weyl.ShortTime.shortTimeExpansion_of_punctured_wave_decay
#print axioms Weyl.ShortTime.weighted_theoremC_all
#print axioms Weyl.ShortTime.nonlocalRobin_traceNorm_and_weightedC
#print axioms Weyl.Analytic.analytic_tubes_sharp
#print axioms Weyl.Analytic.analyticRate_sharp_of_infimumBound
#print axioms Weyl.convexAlgebraicRate_of_infimumBound
#print axioms Weyl.generalAlgebraicRate_of_infimumBound
#print axioms Weyl.maximalL2_of_algebraicWall
#print axioms Weyl.theoremA_of_billiardObstruction
#print axioms Weyl.scalarTheoremC_of_puncturedWave
#print axioms Weyl.fullTheoremC_of_local_inputs
#print axioms Weyl.convexAnalytic_and_convexAlgebraicD_of_fullC
#print axioms Weyl.fullTheoremD_of_interfaces
#print axioms Weyl.theoremB_of_local_interfaces
#print axioms Weyl.fullTheoremE_of_interfaces
#print axioms Weyl.v5_full_five_targets
#print axioms Weyl.v5_full_five_targets_with_nonlocal_robin
#print axioms Weyl.IndependenceAudit.ball_center_nonLooping_empty
#print axioms Weyl.v5_full_five_targets_with_operators
#print axioms Weyl.v51_full_five_targets
#print axioms Weyl.v51_full_five_targets_with_nonlocal_robin
#print axioms Weyl.v51_full_five_targets_with_operators
#print axioms Weyl.scalarOperatorD_of_fullD
#print axioms Weyl.SystemDerivations.PrincipalFrame.diagonal
#print axioms Weyl.SystemDerivations.PrincipalFrame.gap
#print axioms Weyl.SystemDerivations.PrincipalFrame.maximal
#print axioms Weyl.SystemDerivations.ScalarRayWindows.law
#print axioms Weyl.SystemDerivations.constant_symbol
#print axioms Weyl.SystemDerivations.FormCoordinates.count_eq
#print axioms Weyl.SystemDerivations.SmoothedBoundaryTrace.unit
#print axioms Weyl.SystemDerivations.windows_of_interior
#print axioms Weyl.ShortTime.LaunchBounds.overlap
#print axioms Weyl.ShortTime.PacketResidual.comparison
#print axioms Weyl.ShortTime.weighted_of_residuals
#print axioms Weyl.ShortTime.LocalSources.response_sum
#print axioms Weyl.ShortTime.shell_levels
#print axioms Weyl.ShortTime.shell_cover
#print axioms Weyl.ShortTime.shell_integrable
#print axioms Weyl.ShortTime.shell_gain
#print axioms Weyl.ShortTime.LocalSources.decay
#print axioms Weyl.AngularSmoothing.layer_mass
#print axioms Weyl.angularMass_le
#print axioms Weyl.SingularWallCover.weakLoss
#print axioms Weyl.Window.ShortExpansion.anchor
#print axioms Weyl.Window.ResolventBand.density
#print axioms Weyl.Window.TimeCancellation.change
#print axioms Weyl.Window.pairing_eq
#print axioms Weyl.Window.timeDensity_eq
#print axioms Weyl.Window.timePrimitive_eq
#print axioms Weyl.Window.timeChange_eq
#print axioms Weyl.Window.transfer_exists
#print axioms Weyl.Window.Transfer.mixed
#print axioms Weyl.SystemDerivations.LocalWaveAt.joint
#print axioms Weyl.SystemDerivations.localE_of_A_and_local_inputs
#print axioms Weyl.ShortTime.LocalSources.wave_eq
#print axioms Weyl.ShortTime.LocalSources.response_eq
#print axioms Weyl.ShortTime.rapid_of_localized
#print axioms Weyl.ShortTime.punctured_of_localized
#print axioms Weyl.Dyn.schrod_shell_wave_transform
#print axioms Weyl.rationalRows_of_windows
#print axioms Weyl.maximal_eq_rational
#print axioms Weyl.WindowExample.no_anchor
#print axioms Weyl.WindowExample.sharp_not_short
#print axioms Weyl.companion_iff_obstruction
#print axioms Weyl.theoremD_of_companion
#print axioms Weyl.WindowExample.not_reversible
#print axioms Weyl.WindowExample.component_not_reversible
#print axioms Weyl.IndependenceAudit.coefficient_does_not_determine_channel
#print axioms Weyl.IndependenceAudit.center_not_qualifying
#print axioms Weyl.IndependenceAudit.center_iff_short
#print axioms Weyl.IndependenceAudit.center_from_fixed_short
#print axioms Weyl.IndependenceAudit.ball_same_basis
#print axioms Weyl.IndependenceAudit.ball_local_and_failure
#print axioms Weyl.SystemDerivations.confluent_det
#print axioms Weyl.SystemDerivations.confluent_free
#print axioms Weyl.SystemDerivations.solve_jet
#print axioms Weyl.SystemDerivations.jet_integral
#print axioms Weyl.SystemDerivations.solve_value
#print axioms Weyl.SystemDerivations.solve_normal
#print axioms Weyl.SystemDerivations.solve_free
#print axioms Weyl.SystemDerivations.value_integral
#print axioms Weyl.SystemDerivations.normal_integral
#print axioms Weyl.SystemDerivations.free_integral
#print axioms Weyl.SystemDerivations.higherB_of_A_and_classical
#print axioms Weyl.Window.PacketData.compare
#print axioms Weyl.Window.ComponentWaves.dynamic
#print axioms Weyl.SystemDerivations.PositiveFrame.dimensions
#print axioms Weyl.SystemDerivations.HodgePairs.dimensions
#print axioms Weyl.SystemDerivations.HodgePairs.splitting
#print axioms Weyl.SystemDerivations.ReferenceExpansion.count_eq
#print axioms Weyl.SystemDerivations.ElasticReference.count_eq
#print axioms Weyl.SystemDerivations.SlipReference.count_eq
#print axioms Weyl.SystemDerivations.hodgeCount_of_collar
#print axioms Weyl.SystemDerivations.fullHodge_of_scalar_windows
#print axioms Weyl.SystemDerivations.formsC_of_full_and_splitting
#print axioms Weyl.SystemDerivations.elasticC_of_formsC_and_perturb
#print axioms Weyl.SystemDerivations.stokesC_of_formsC_and_perturb
#print axioms Weyl.SystemDerivations.maxwellC_of_formsC
#print axioms Weyl.VectorWall.uniform_of_windows
#print axioms Weyl.VectorWall.EllipticResolvent.realization
#print axioms Weyl.VectorWall.variation_of_realization
#print axioms Weyl.VectorWall.projector_of_bands
#print axioms Weyl.VectorWall.weighted_gap
#print axioms Weyl.VectorWall.rank_one_realization
#print axioms Weyl.VectorWall.disk_pair
#print axioms Weyl.VectorWall.populated_bands
#print axioms Weyl.operatorD_of_fullD
#print axioms Weyl.IndependenceAudit.ball_center_maximal_infinite_separation
#print axioms Weyl.IndependenceAudit.sharpIndex_strictly_improves_alternative

-- Exhaustive module-wide postulate sweep across ALL TwoTermWeylLawLean modules
run_cmd do
  let env ← getEnv
  let mut modCount : Nat := 0
  let mut entryCount : Nat := 0
  let mut distinctNames : NameSet := {}
  let mut axSeen : NameSet := {}
  for m in env.header.moduleNames, mod in env.header.moduleData do
    if (`TwoTermWeylLawLean).isPrefixOf m then
      modCount := modCount + 1
      for ci in mod.constants do
        unless ci.isUnsafe do
          entryCount := entryCount + 1
          distinctNames := distinctNames.insert ci.name
          for ax in ← Lean.collectAxioms ci.name do
            axSeen := axSeen.insert ax
            unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
              throwError "UNEXPECTED AXIOM {ax} in {ci.name} (module {m})"
  IO.println s!"AXIOM_AUDIT_PASS: {modCount} TwoTermWeylLawLean modules, {entryCount} safe constant entries ({distinctNames.size} distinct names) verified."
  IO.println s!"AXIOMS_USED: {axSeen.toArray.qsort Name.lt}"
