module

public import TwoTermWeylLawLean.R9Gate
public import TwoTermWeylLawLean.ShortTimeWiring.LocalizedShells
public import TwoTermWeylLawLean.ShortTimeWiring.PacketResiduals
public import TwoTermWeylLawLean.ShortTimeWiring.RobinAndSystemsC
public import TwoTermWeylLawLean.SystemDerivations.HigherOrderPlates
public import TwoTermWeylLawLean.SystemDerivations.HodgeElasticSlip
public import TwoTermWeylLawLean.SystemDerivations.LocalLoopPropagation
public import TwoTermWeylLawLean.FullGateCDE.SharpJetClosing
public import TwoTermWeylLawLean.FullGateCDE.FlatAnalyticRate
public import TwoTermWeylLawLean.FullGateCDE.AlgebraicWallsAndMaximal
public import TwoTermWeylLawLean.Upgrade58.BallCenter

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics Metric BigOperators
open scoped RealInnerProductSpace ContDiff Topology ENNReal ComplexConjugate

namespace Weyl

open ShortTime SystemDerivations Upgrade58 Upgrade58.NonlocalRobinTraceNorm Jet.Bridge

/-! ## 1. Operator-Level Nonlocal Robin Statement & Interfaces -/

/-- General nonlocal bounded symmetric Robin operator trace-norm & weighted `Theorem C`
(`main.tex §13.4`, `eq:nuclear`). -/
def NonlocalRobinOperatorC : Prop :=
  ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
    ∀ D, Partition Ω D → ∀ (U : Operator Ω), U.IsSymmetric →
      ∀ β : ℝ, 0 < β → β < 1 / 2 →
        ∀ {S R : Spectrum d} (hS : Realization Ω D (constantOp Ω 0) S)
          (hR : Realization Ω D U R),
          (∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop, ∀ c : Cut,
            let K := joint hS hR c r
            let h₀ : range (lowVectors hS c r) ⊆ K := fun _ h => Submodule.subset_span (Or.inl h)
            let h₁ : range (lowVectors hR c r) ⊆ K := fun _ h => Submodule.subset_span (Or.inr h)
            traceNorm (projector (inside h₁) - projector (inside h₀)) ≤
              C * r ^ (d - 1) * dynamicInf Ω β r) ∧
          (∀ (c : Cut) (ψ : Func d), ContDiff ℝ ∞ ψ →
            InfimumBound d (fun t => ‖weightedRemainder Ω D R c ψ t‖) (dynamicCost Ω β))

/-- Companion billiard-period obstruction for periods `q ≥ 9` (`¬ Challenge n q` for
`n ≥ 1, q ≥ 7`). Periods `q ≤ 8` are proved internally by `Weyl.Jet.Bridge.through_eight`. -/
structure BilliardObstructionInterface : Prop where
  noChallenge : ∀ n q : ℕ, 1 ≤ n → 7 ≤ q → ¬ Challenge n q

structure LocalAndGeometricInterfaces : Prop where
  localizedShells : LocalizedShellSymbols
  packetResiduals : AllPacketResiduals
  boundaryShortTimeDensity : AllBoundaryShortTimeDensityBound
  collarWaves : ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω → ScalarCollarWaves Ω
  systemFormPerturbations : ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω → SystemFormPerturbations Ω
  frozenWaves : FrozenScalarWaves
  interiorKernels : InteriorKernels
  convexAlgebraicValency : ConvexAlgebraicValencyInterface
  basuWongkew : BasuWongkewPathVolume
  singularWallCover : SingularWallCover
  dyadicWindows : DyadicWaveParametrix
  billiardObstruction : BilliardObstructionInterface

theorem LocalAndGeometricInterfaces.puncturedWaveDecay (inputs : LocalAndGeometricInterfaces) :
    ShortTimePuncturedWaveDecay := punctured_of_localized inputs.localizedShells

theorem LocalAndGeometricInterfaces.weightedPackets (inputs : LocalAndGeometricInterfaces) :
    AllWeightedPacketComparison := weighted_of_residuals inputs.packetResiduals

theorem LocalAndGeometricInterfaces.pointWindows (inputs : LocalAndGeometricInterfaces) :
    LocalWaveParametrix := windows_of_interior inputs.interiorKernels

/-! ## 2. Bridge Lemmas & Five-Theorem Derivations -/

/-- Exact equality between `SpecGate`'s pure-`Mathlib` projector trace-norm difference
`FullSpec.specTraceNormDiff` and `Upgrade58.NonlocalRobinTraceNorm.traceNorm`. -/
private theorem specTraceNormDiff_eq_realization {d : ℕ} {Ω D : Set (V d)} {σ₀ σ₁ : V d → ℝ}
    {S₀ S₁ : Spectrum d} {T₀ T₁ : Operator Ω}
    (hS₀ : BasisFor Ω D σ₀ S₀) (hS₁ : BasisFor Ω D σ₁ S₁)
    (hR₀ : Realization Ω D T₀ S₀) (hR₁ : Realization Ω D T₁ S₁)
    (c : Cut) (r : ℝ) :
    FullSpec.specTraceNormDiff hS₀ hS₁ c r =
      let K := joint hR₀ hR₁ c r
      let h₀ : range (lowVectors hR₀ c r) ⊆ K := fun _ h => Submodule.subset_span (Or.inl h)
      let h₁ : range (lowVectors hR₁ c r) ⊆ K := fun _ h => Submodule.subset_span (Or.inr h)
      traceNorm (projector (inside h₁) - projector (inside h₀)) := by
  have hvec : ∀ {σ : V d → ℝ} {T : Operator Ω} {S : Spectrum d}
      (hS : BasisFor Ω D σ S) (hR : Realization Ω D T S) (j : ℕ),
      FullSpec.specVec hS j = modeVector hR j := fun _ _ _ => rfl
  have hset : ∀ {σ : V d → ℝ} {T : Operator Ω} {S : Spectrum d}
      (hS : BasisFor Ω D σ S) (hR : Realization Ω D T S),
      FullSpec.specLowFinset hS c r = lowSet hR c r := fun hS hR => by
    ext j; cases c <;> simp [FullSpec.specLowFinset, lowSet, below, Cut.test]
  have hrange : ∀ {σ : V d → ℝ} {T : Operator Ω} {S : Spectrum d}
      (hS : BasisFor Ω D σ S) (hR : Realization Ω D T S),
      range (FullSpec.specLowVecs hS c r) = range (lowVectors hR c r) := fun hS hR => by
    ext v; constructor
    · rintro ⟨⟨j, hj⟩, rfl⟩
      exact ⟨⟨j, (hset hS hR) ▸ hj⟩, (hvec hS hR j).symm⟩
    · rintro ⟨⟨j, hj⟩, rfl⟩
      exact ⟨⟨j, (hset hS hR).symm ▸ hj⟩, hvec hS hR j⟩
  have hK : FullSpec.specJoint hS₀ hS₁ c r = joint hR₀ hR₁ c r := by
    unfold FullSpec.specJoint joint
    rw [hrange hS₀ hR₀, hrange hS₁ hR₁]
  unfold FullSpec.specTraceNormDiff
  dsimp only
  set K₁ := FullSpec.specJoint hS₀ hS₁ c r
  set K₂ := joint hR₀ hR₁ c r
  have hproj_eq : ∀ (x : K₁),
      let h₀ : range (FullSpec.specLowVecs hS₀ c r) ⊆ K₁ := fun _ h => Submodule.subset_span (Or.inl h)
      let h₁ : range (FullSpec.specLowVecs hS₁ c r) ⊆ K₁ := fun _ h => Submodule.subset_span (Or.inr h)
      let h₀' : range (lowVectors hR₀ c r) ⊆ K₂ := fun _ h => Submodule.subset_span (Or.inl h)
      let h₁' : range (lowVectors hR₁ c r) ⊆ K₂ := fun _ h => Submodule.subset_span (Or.inr h)
      ((FullSpec.specProjector (FullSpec.specInside h₁) -
          FullSpec.specProjector (FullSpec.specInside h₀)) x : Lp ℂ 2 (dx Ω)) =
      ((projector (inside h₁') - projector (inside h₀')) ⟨x.1, hK ▸ x.2⟩ : Lp ℂ 2 (dx Ω)) := by
    intro x
    have hsingle : ∀ {σ : V d → ℝ} {T : Operator Ω} {S : Spectrum d}
        (hS : BasisFor Ω D σ S) (hR : Realization Ω D T S)
        (ha : range (FullSpec.specLowVecs hS c r) ⊆ K₁)
        (hb : range (lowVectors hR c r) ⊆ K₂),
        ((FullSpec.specProjector (FullSpec.specInside ha) x : K₁) : Lp ℂ 2 (dx Ω)) =
        ((projector (inside hb) ⟨x.1, hK ▸ x.2⟩ : K₂) : Lp ℂ 2 (dx Ω)) := by
      intro σ T S hS hR ha hb
      change ((projector (FullSpec.specInside ha) x : K₁) : Lp ℂ 2 (dx Ω)) = _
      rw [projector_apply, projector_apply, Submodule.coe_sum, Submodule.coe_sum]
      simp only [SetLike.val_smul, FullSpec.specInside, inside, FullSpec.specLowVecs, lowVectors,
        Submodule.coe_inner]
      rw [Finset.sum_coe_sort (FullSpec.specLowFinset hS c r)
          (fun j => inner ℂ (FullSpec.specVec hS j) (x : Lp ℂ 2 (dx Ω)) • FullSpec.specVec hS j),
        Finset.sum_coe_sort (lowSet hR c r)
          (fun j => inner ℂ (modeVector hR j) (x : Lp ℂ 2 (dx Ω)) • modeVector hR j),
        hset hS hR]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hvec hS hR j]
    simp only [LinearMap.sub_apply, Submodule.coe_sub]
    exact congrArg₂ (· - ·) (hsingle hS₁ hR₁ _ _) (hsingle hS₀ hR₀ _ _)
  let e : K₁ ≃ₗᵢ[ℂ] K₂ := LinearIsometryEquiv.ofEq K₁ K₂ hK
  set A₁ : K₁ →ₗ[ℂ] K₁ :=
    FullSpec.specProjector (FullSpec.specInside (fun _ h => Submodule.subset_span (Or.inr h) :
      range (FullSpec.specLowVecs hS₁ c r) ⊆ K₁)) -
    FullSpec.specProjector (FullSpec.specInside (fun _ h => Submodule.subset_span (Or.inl h) :
      range (FullSpec.specLowVecs hS₀ c r) ⊆ K₁))
  set A₂ : K₂ →ₗ[ℂ] K₂ :=
    projector (inside (fun _ h => Submodule.subset_span (Or.inr h) :
      range (lowVectors hR₁ c r) ⊆ K₂)) -
    projector (inside (fun _ h => Submodule.subset_span (Or.inl h) :
      range (lowVectors hR₀ c r) ⊆ K₂))
  change FullSpec.specTraceNorm A₁ = traceNorm A₂
  have htr_eq : FullSpec.specTraceNorm A₁ = traceNorm A₁ := rfl
  rw [htr_eq]
  have hconj : A₁ = e.symm.toLinearEquiv.toLinearMap ∘ₗ A₂ ∘ₗ e.toLinearEquiv.toLinearMap := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    exact hproj_eq x
  have hle1 : traceNorm A₁ ≤ traceNorm A₂ := by
    rw [hconj]
    have h1 := traceNorm_comp_le_op_mul (e.symm.toLinearEquiv.toLinearMap)
      (A₂ ∘ₗ e.toLinearEquiv.toLinearMap) (M := 1) zero_le_one
      (fun y => by simp [one_mul])
    have h2 := traceNorm_comp_le_mul_op A₂ e.toLinearEquiv.toLinearMap (M := 1) zero_le_one
      (fun y => by simp [one_mul])
    linarith [h1, h2]
  have hle2 : traceNorm A₂ ≤ traceNorm A₁ := by
    have hconj2 : A₂ = e.toLinearEquiv.toLinearMap ∘ₗ A₁ ∘ₗ e.symm.toLinearEquiv.toLinearMap := by
      rw [hconj]
      refine LinearMap.ext fun y => ?_
      change A₂ y = e (e.symm (A₂ (e (e.symm y))))
      rw [e.apply_symm_apply, e.apply_symm_apply]
    rw [hconj2]
    have h1 := traceNorm_comp_le_op_mul (e.toLinearEquiv.toLinearMap)
      (A₁ ∘ₗ e.symm.toLinearEquiv.toLinearMap) (M := 1) zero_le_one
      (fun y => by simp [one_mul])
    have h2 := traceNorm_comp_le_mul_op A₁ e.symm.toLinearEquiv.toLinearMap (M := 1) zero_le_one
      (fun y => by simp [one_mul])
    linarith [h1, h2]
  exact le_antisymm hle1 hle2

/-- Conditional derivation of `TheoremA` from the residual period `q ≥ 9` billiard obstruction
alone (periods `q ≤ 8` are proved internally by `Weyl.Jet.Bridge.through_eight`). -/
theorem theoremA_of_billiardObstruction (hB : BilliardObstructionInterface) : TheoremA :=
  theoremA_of_challenges hB.noChallenge

/-- Conditional derivation of `Jet.Terminates d` from `BilliardObstructionInterface` (`d ≥ 2`). -/
theorem jet_terminates_of_billiard {d : ℕ} (hd : 2 ≤ d) (hB : BilliardObstructionInterface) :
    Jet.Terminates d :=
  (Jet.terminates_iff_four_up hd).mpr
    ((jet_tail hd).mpr
      (jet_tail_of_challenges hd fun k hk => hB.noChallenge (d - 1) k (by omega) hk))

/-- Conditional derivation of pure scalar `TheoremC` and `ReflectedGrid` from
`ShortTimePuncturedWaveDecay` alone (wiring internally proved `R10DynHeatMain`,
`ShortTimeWiring/`, and `Dyn.packetComparison_all` — ZERO `BilliardObstructionInterface`). -/
theorem scalarTheoremC_of_puncturedWave (hpunc : ShortTimePuncturedWaveDecay) :
    TheoremC ∧ Packets.ReflectedGrid := by
  have hst : ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
      ∀ (w : Wall) (S : Spectrum d), BasisFor Ω (w.D Ω) 0 S → Dyn.ShortTimeExpansion Ω w S := by
    intro d Ω hΩ w S hS
    rcases Nat.exists_eq_succ_of_ne_zero (by have := hΩ.1; omega : d ≠ 0) with ⟨n, rfl⟩
    exact shortTimeExpansion_of_punctured_wave_decay hpunc hΩ hS
  exact Dyn.theoremC_and_reflectedGrid_of_short_and_packets hst
    (fun _ _ hΩ _ _ hS _ hβ hβ' => Dyn.packetComparison_all hΩ hS hβ hβ')

/-- Conditional derivation of `NonlocalRobinOperatorC` (general nonlocal bounded symmetric Robin
operator projector trace-norm `eq:nuclear` + smooth weighted `Theorem C`) WITHOUT `[PW]`. -/
theorem nonlocalRobinOperatorC_of_local_inputs
    (hpunc : ShortTimePuncturedWaveDecay)
    (hpack : AllWeightedPacketComparison)
    (hbnd : AllBoundaryShortTimeDensityBound) :
    NonlocalRobinOperatorC := by
  intro d Ω hΩ D hD U htU β hβ hβ' S R hS hR
  have h := nonlocalRobin_traceNorm_and_weightedC hΩ hD hS (hbnd d Ω hΩ D hD S hS)
    hpunc hpack htU hR hβ hβ'
  exact ⟨h.1, h.2.1⟩

theorem fullTheoremC_of_local_inputs
    (hpunc : ShortTimePuncturedWaveDecay)
    (hpack : AllWeightedPacketComparison)
    (hbnd : AllBoundaryShortTimeDensityBound)
    (hcollar : ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω → ScalarCollarWaves Ω)
    (hpert : ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω → SystemFormPerturbations Ω) :
    FullTheoremC := by
  refine ⟨(scalarTheoremC_of_puncturedWave hpunc).1, ?_, ?_, ?_, ?_⟩
  · -- 1. `FullSpec.WeightedRobinC`
    intro d Ω hΩ D hD σ hσ β hβ hβ'
    have hD_meas : MeasurableSet D := hD.2.1.measurableSet
    obtain ⟨U, htU, _, hmU⟩ := multiplier hσ
    obtain ⟨S₀, hS₀⟩ := realization hΩ D (constantOp_symm Ω 0)
    refine ⟨Boundary.robin_basis hΩ hD_meas hσ, fun S hS c ψ hψ => ?_⟩
    have hR : Realization Ω D U S := (multiplier_iff hD_meas hmU).mpr hS
    exact (nonlocalRobin_traceNorm_and_weightedC hΩ hD hS₀ (hbnd d Ω hΩ D hD S₀ hS₀)
      hpunc hpack htU hR hβ hβ').2.1 c ψ hψ
  · -- 2. `FullSpec.ProjectorTraceNormC` (`eq:nuclear`)
    intro d Ω hΩ D hD σ hσ β hβ hβ' S₀ S₁ hS₀ hS₁
    have hD_meas : MeasurableSet D := hD.2.1.measurableSet
    obtain ⟨U, htU, _, hmU⟩ := multiplier hσ
    have hR₀ : Realization Ω D (constantOp Ω 0) S₀ :=
      (constantOp_iff hD_meas 0).mpr hS₀
    have hR₁ : Realization Ω D U S₁ := (multiplier_iff hD_meas hmU).mpr hS₁
    obtain ⟨C, hC, hev⟩ := (nonlocalRobin_traceNorm_and_weightedC hΩ hD hR₀
      (hbnd d Ω hΩ D hD S₀ hR₀) hpunc hpack htU hR₁ hβ hβ').1
    refine ⟨C, hC, ?_⟩
    filter_upwards [hev] with r hr c
    rw [specTraceNormDiff_eq_realization hS₀ hS₁ hR₀ hR₁ c r]
    exact hr c
  · -- 3. `FullSpec.MatrixPerturbC` (100% internal via `abstract_boundary_bracket` + `infimumBound_of_bracket`)
    intro d Ω hΩ r₀ M S₀ S₁ hP A₀ A₁ hC₀ β hβ hβ' c
    let _ := hP.instH1
    let _ := hP.instH2
    let _ := hP.instX1
    let _ := hP.instX2
    let _ := hP.instX3
    let _ := hP.instY1
    let _ := hP.instY2
    let _ := hP.instY3
    let M' : MatrixProjectionData Ω r₀ := ⟨M.P, M.smooth, M.hermitian, M.idem⟩
    let S₀' : MatrixSpectrum Ω r₀ := ⟨S₀.μ, S₀.φ, S₀.smooth, S₀.orthonormal, S₀.tendsto_top⟩
    let S₁' : MatrixSpectrum Ω r₀ := ⟨S₁.μ, S₁.φ, S₁.smooth, S₁.orthonormal, S₁.tendsto_top⟩
    let hP' : MatrixBoundaryPerturbationData Ω M' S₀' S₁' :=
      { H := hP.H, X := hP.X, Y := hP.Y,
        J := hP.J, Q := hP.Q, A := hP.A, u₀ := hP.u₀, u₁ := hP.u₁,
        C_tr := hP.C_tr, N_op := hP.N_op, a_sh := hP.a_sh,
        hCtr := hP.hCtr, hNop := hP.hNop,
        hDecomp0 := ⟨hP.hDecomp0.orth, hP.hDecomp0.total, hP.hDecomp0.eigen⟩,
        hDecomp1 := ⟨hP.hDecomp1.orth, hP.hDecomp1.total, hP.hDecomp1.eigen⟩,
        hA_pos := hP.hA_pos, hA_symm := hP.hA_symm,
        htr := hP.htr, hen := hP.hen, hUnit := hP.hUnit }
    exact matrixSystem_perturbed_countingC hΩ hP' hC₀ hβ hβ' c
  · -- 4. `FullSpec.SystemsC` (Hodge, Elasticity, Stokes, Maxwell)
    have hF : ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω → FormsC Ω := fun d Ω hΩ =>
      formsC_of_full_and_splitting hΩ (fullHodge_of_scalar_windows hΩ (hcollar d Ω hΩ))
        (hpert d Ω hΩ).1.splitting
    refine ⟨fun d Ω hΩ => ⟨hF d Ω hΩ, ?_, ?_⟩, maxwellC_of_formsC (fun Ω hΩ => hF 3 Ω hΩ)⟩
    · exact elasticC_of_formsC_and_perturb hΩ (hF d Ω hΩ) (hpert d Ω hΩ).2.1
    · exact stokesC_of_formsC_and_perturb hΩ (hF d Ω hΩ) (hpert d Ω hΩ).2.2

/-- Transfer any polymorphic rate `InfimumBound d R (dynamicCost Ω β) → P R` across the ENTIRE
`FullSpec.ForAllCRemainders Ω P` family given `FullTheoremC`. -/
theorem forAllCRemainders_of_fullC {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    (hC : FullTheoremC) {β : ℝ} (hβ : 0 < β) (hβ' : β < 1 / 2)
    {P : (ℝ → ℝ) → Prop}
    (hstep : ∀ R : ℝ → ℝ, InfimumBound d R (dynamicCost Ω β) → P R) :
    FullSpec.ForAllCRemainders Ω P := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w
    have hsw := (hC.1 d Ω hΩ).2 w β hβ hβ'
    exact ⟨hsw.1, fun S hS c => hstep _ (hsw.2 S hS c)⟩
  · intro D hD σ hσ
    have hwr := hC.2.1 d Ω hΩ D hD σ hσ β hβ hβ'
    exact ⟨hwr.1, fun S hS c ψ hψ => hstep _ (hwr.2 S hS c ψ hψ)⟩
  · intro p hp w c
    have hf := (hC.2.2.2.2.1 d Ω hΩ).1 β hβ hβ' p hp w c
    exact ⟨hstep _ hf.1.2, hstep _ hf.2.2⟩
  · intro w l μ hμ hl c
    exact hstep _ ((hC.2.2.2.2.1 d Ω hΩ).2.1 β hβ hβ' w l μ hμ hl c).2
  · intro μ hμ K hK c
    exact hstep _ ((hC.2.2.2.2.1 d Ω hΩ).2.2 β hβ hβ' μ hμ K hK c).2

  · intro partition hp σ hs base changed hb hc cut
    apply hstep
    obtain ⟨constant, pos, estimate⟩ := hC.2.2.1 d Ω hΩ partition hp σ hs β hβ hβ' hb hc
    refine ⟨constant, pos, ?_⟩
    filter_upwards [estimate, eventually_gt_atTop (0 : ℝ)] with t bound ht
    have hn : 0 ≤ FullSpec.specTraceNormDiff hb hc cut t := by
      unfold FullSpec.specTraceNormDiff FullSpec.specTraceNorm
      apply Finset.sum_nonneg
      exact fun _ _ => Real.sqrt_nonneg _
    unfold normalized
    rw [abs_of_nonneg hn, div_le_iff₀ (by positivity : 0 < t ^ (d - 1))]
    exact (bound cut).trans_eq (by change constant * _ * FullSpec.dynamicInf Ω β t =
      constant * FullSpec.dynamicInf Ω β t * _; ring)
  · intro rank projection base changed perturb bulk face natural cut
    exact hstep _ (hC.2.2.2.1 d Ω hΩ rank projection base changed perturb bulk face natural β hβ hβ' cut)
  · exact fun error dynamic => hstep error (dynamic β hβ hβ')

theorem convexAnalytic_and_convexAlgebraicD_of_fullC (hC : FullTheoremC)
    (hVal : ConvexAlgebraicValencyInterface) {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω) :
    FullSpec.SharpAnalyticD Ω ∧ FullSpec.ConvexAlgebraicD Ω := by
  refine ⟨fun hconv hana => ?_, fun hconv hana halg => ?_⟩
  · exact forAllCRemainders_of_fullC hΩ hC (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
      (fun _ hr => Analytic.analyticRate_sharp_of_infimumBound hΩ hconv hana hr)
  · exact forAllCRemainders_of_fullC hΩ hC (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
      (fun _ hr => convexAlgebraicRate_of_infimumBound hΩ hconv hana
        (hVal.additiveValency d Ω hΩ hconv hana halg) hr)

/-- Conditional derivation of `Weyl.FullTheoremD` (`SpecGate.lean`, `P1-2`). -/
theorem fullTheoremD_of_interfaces (hC : FullTheoremC)
    (hB : BilliardObstructionInterface)
    (hVal : ConvexAlgebraicValencyInterface)
    (hBW : BasuWongkewPathVolume) (hSF : SingularWallCover) :
    FullTheoremD := by
  refine ⟨fun d Ω hΩ => ?_, ?_⟩
  · have hj : Jet.Terminates d := jet_terminates_of_billiard hΩ.1 hB
    have hca := convexAnalytic_and_convexAlgebraicD_of_fullC hC hVal hΩ
    refine ⟨?_, ?_, hca.1, hca.2, ?_⟩
    · refine ⟨Jet.sharpIndex_two hΩ.1, fun M hM β hβ hβ' => ⟨sharpPsi_tendsto d M hβ, ?_⟩⟩
      exact forAllCRemainders_of_fullC hΩ hC hβ hβ'
        (fun _ hr => generalRate_sharp_of_infimumBound hΩ hj hM hβ hr)
    · intro M hM β hβ hβ'
      refine ⟨saving_tendsto (complexity d M) hβ, ?_⟩
      exact forAllCRemainders_of_fullC hΩ hC hβ hβ'
        (fun _ hr => generalRate_alt_of_infimumBound hΩ hj hM hβ hr)
    · intro halg
      exact forAllCRemainders_of_fullC hΩ hC (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
        (fun _ hr => generalAlgebraicRate_of_infimumBound hΩ halg hj hBW hSF hr)
  · intro Ω hΩ c_s hc_s c
    have hj : Jet.Terminates 3 := jet_terminates_of_billiard hΩ.1 hB
    have hM_ib : ∀ β : ℝ, 0 < β → β < 1 / 2 →
        InfimumBound 3 (remainder Ω
          (positiveCount (electricMode Ω) (fun u v => ∑ i, pair Ω (u i) (v i)) c c_s)
          (1 / (3 * Real.pi ^ 2 * c_s ^ 3)) 0) (dynamicCost Ω β) :=
      fun β hβ hβ' => (hC.2.2.2.2.2 Ω hΩ β hβ hβ' c_s hc_s c).2
    refine ⟨fun M hM β hβ hβ' =>
        ⟨generalRate_sharp_of_infimumBound hΩ hj hM hβ (hM_ib β hβ hβ'),
         generalRate_alt_of_infimumBound hΩ hj hM hβ (hM_ib β hβ hβ')⟩,
      fun hconv hana =>
        Analytic.analyticRate_sharp_of_infimumBound hΩ hconv hana (hM_ib (1 / 4) (by norm_num) (by norm_num)),
      fun hconv hana halg =>
        convexAlgebraicRate_of_infimumBound hΩ hconv hana
          (hVal.additiveValency 3 Ω hΩ hconv hana halg) (hM_ib (1 / 4) (by norm_num) (by norm_num)),
      fun halg =>
        generalAlgebraicRate_of_infimumBound hΩ halg hj hBW hSF
          (hM_ib (1 / 4) (by norm_num) (by norm_num))⟩

theorem scalarRates_of_geometry (hC : TheoremC) (hB : BilliardObstructionInterface) :
    TheoremD :=
  theoremD_of_companion hC fun _ _ domain => jet_terminates_of_billiard domain.1 hB

theorem theoremB_of_local_interfaces
    (hA : TheoremA) (hpunc : ShortTimePuncturedWaveDecay)
    (hpack : AllWeightedPacketComparison) (hbnd : AllBoundaryShortTimeDensityBound)
    (hC : FullTheoremC) (hHigh : FrozenScalarWaves) :
    TheoremB := by
  refine ⟨fun d Ω hΩ => ?_, ?_⟩
  · have hSc : ScalarB Ω := scalarB_of_A_and_short_packets hA hpunc hpack hbnd hΩ
    have hF : FormsB Ω := formsB_of_A_and_formsC hA hΩ (hC.2.2.2.2.1 d Ω hΩ).1
    refine ⟨hSc,
      higherB_of_A_and_classical hA hΩ hSc (hF 0 (Nat.zero_le d) .dirichlet).1 hHigh,
      hF,
      elasticB_of_A_and_elasticC hA hΩ (hC.2.2.2.2.1 d Ω hΩ).2.1,
      stokesB_of_A_and_stokesC hA hΩ (hC.2.2.2.2.1 d Ω hΩ).2.2⟩
  · exact maxwell_from_forms fun Ω hΩ =>
      formsB_of_A_and_formsC hA hΩ (hC.2.2.2.2.1 3 Ω hΩ).1

theorem fullTheoremE_of_interfaces
    (hA : TheoremA) (hB : BilliardObstructionInterface)
    (hpunc : ShortTimePuncturedWaveDecay) (hpack : AllWeightedPacketComparison)
    (hbnd : AllBoundaryShortTimeDensityBound) (hloc : LocalWaveParametrix)
    (hC : FullTheoremC)
    (hBW : BasuWongkewPathVolume) (hSF : SingularWallCover)
    (hRow : DyadicWaveParametrix) :
    FullTheoremE := by
  refine ⟨fun d Ω hΩ => ?_, centerE⟩
  have hloops : Loops Ω := loops_of_A hA hΩ
  have hlocE : LocalE Ω := localE_of_A_and_local_inputs hA hpunc hpack hbnd hloc hΩ
  have hj : Jet.Terminates d := jet_terminates_of_billiard hΩ.1 hB
  refine ⟨hloops, hlocE, ?_, ?_, ?_⟩
  · intro D hD σ hσ
    exact ⟨smooth_basis hΩ hD hσ, fun S hS c x hx =>
      jointLocalLimit_of_qualifying hΩ hD hσ hS hloc c hx⟩
  · intro D hD σ hσ
    have hσ_lp : MemLp σ ⊤ (area Ω) := by
      have : IsFiniteMeasure (area Ω) := area_finite hΩ
      obtain ⟨M, hM⟩ := hΩ.2.2.2.1.isCompact_closure.exists_bound_of_continuousOn hσ.continuous.continuousOn
      refine memLp_top_of_bound hσ.continuous.aestronglyMeasurable (max M 0) ?_
      filter_upwards [Boundary.wall_ae Ω] with y hy
      exact (hM y (frontier_subset_closure hy)).trans (le_max_left M 0)
    refine ⟨smooth_basis hΩ hD hσ, fun S hS c ψ hψ => ?_⟩
    have hIB : ∀ β : ℝ, 0 < β → β < 1 / 2 →
        InfimumBound d (fun t => ‖weightedRemainder Ω D S c ψ t‖) (dynamicCost Ω β) :=
      fun β hβ hβ' => (hC.2.1 d Ω hΩ D hD σ hσ_lp β hβ hβ').2 S hS c ψ hψ
    refine ⟨hIB,
      fun M hM β hβ hβ' =>
        ⟨generalRate_sharp_of_infimumBound hΩ hj hM hβ (hIB β hβ hβ'),
         generalRate_alt_of_infimumBound hΩ hj hM hβ (hIB β hβ hβ')⟩,
      fun hconv hana =>
        Analytic.analyticRate_sharp_of_infimumBound hΩ hconv hana (hIB (1 / 4) (by norm_num) (by norm_num)),
      fun halg =>
        generalAlgebraicRate_of_infimumBound hΩ halg hj hBW hSF (hIB (1 / 4) (by norm_num) (by norm_num))⟩
  · intro halg
    exact maximalL2_of_algebraicWall hΩ halg hj hBW hSF hRow

theorem full_five_targets_of_local_interfaces (h : LocalAndGeometricInterfaces) :
    TheoremA ∧ TheoremB ∧ FullTheoremC ∧ FullTheoremD ∧ FullTheoremE := by
  have hA : TheoremA := theoremA_of_billiardObstruction h.billiardObstruction
  have hC : FullTheoremC := fullTheoremC_of_local_inputs
    h.puncturedWaveDecay h.weightedPackets h.boundaryShortTimeDensity
    h.collarWaves h.systemFormPerturbations
  have hB : TheoremB := theoremB_of_local_interfaces hA
    h.puncturedWaveDecay h.weightedPackets h.boundaryShortTimeDensity hC h.frozenWaves
  have hD : FullTheoremD := fullTheoremD_of_interfaces hC
    h.billiardObstruction h.convexAlgebraicValency h.basuWongkew h.singularWallCover
  have hE : FullTheoremE := fullTheoremE_of_interfaces hA h.billiardObstruction
    h.puncturedWaveDecay h.weightedPackets h.boundaryShortTimeDensity h.pointWindows
    hC h.basuWongkew h.singularWallCover h.dyadicWindows
  exact ⟨hA, hB, hC, hD, hE⟩

/-- Projection to legacy unweighted-scalar `TheoremA ∧ TheoremB ∧ TheoremC ∧ TheoremD ∧ TheoremE`
(conditional on `LocalAndGeometricInterfaces`). -/
theorem five_targets_of_local_interfaces (h : LocalAndGeometricInterfaces) :
    TheoremA ∧ TheoremB ∧ TheoremC ∧ TheoremD ∧ TheoremE := by
  obtain ⟨hA, hB, hC, _, hE⟩ := full_five_targets_of_local_interfaces h
  exact ⟨hA, hB, hC.1, scalarRates_of_geometry hC.1 h.billiardObstruction,
    ⟨fun d Ω hΩ => ⟨(hE.1 d Ω hΩ).1, (hE.1 d Ω hΩ).2.1⟩, hE.2⟩⟩

end Weyl
