module

public import TwoTermWeylLawLean.R9Gate
public import TwoTermWeylLawLean.R10TraceTests
public import TwoTermWeylLawLean.R10Grid
public import TwoTermWeylLawLean.R10Perturb
public import TwoTermWeylLawLean.R10DynTauber
public import TwoTermWeylLawLean.R10DynPacket
public import TwoTermWeylLawLean.R10DynHeatMain
public import TwoTermWeylLawLean.R10DynWaveLoc
public import TwoTermWeylLawLean.R10DynMedIBP
public import TwoTermWeylLawLean.R10DynWaveConv
public import TwoTermWeylLawLean.FullGateCDE.FullSpecs
public import TwoTermWeylLawLean.FullGateCDE.IndependenceAudit
public import TwoTermWeylLawLean.FullGateCDE.OperatorRates
public import TwoTermWeylLawLean.SystemDerivations.VectorDisk

@[expose] public section
noncomputable section

namespace Weyl

theorem v5_full_five_targets (h : LocalAndGeometricInterfaces) :
    TheoremA ∧ TheoremB ∧ FullTheoremC ∧ FullTheoremD ∧ FullTheoremE :=
  full_five_targets_of_local_interfaces h

/-- Conditional simultaneous closure including general nonlocal bounded symmetric Robin
operators (`NonlocalRobinOperatorC`) alongside all five full-quantifier `SpecGate` targets. -/
theorem v5_full_five_targets_with_nonlocal_robin (h : LocalAndGeometricInterfaces) :
    TheoremA ∧ TheoremB ∧ FullTheoremC ∧ NonlocalRobinOperatorC ∧ FullTheoremD ∧ FullTheoremE :=
  let h5 := full_five_targets_of_local_interfaces h
  ⟨h5.1, h5.2.1, h5.2.2.1,
    nonlocalRobinOperatorC_of_local_inputs h.puncturedWaveDecay h.weightedPackets
      h.boundaryShortTimeDensity,
    h5.2.2.2.1, h5.2.2.2.2⟩

theorem v5_full_five_targets_with_operators (inputs : LocalAndGeometricInterfaces)
    (matrix : VectorWall.MatrixInputs) :
    TheoremA ∧ TheoremB ∧ FullTheoremC ∧ NonlocalRobinOperatorC ∧ VectorWall.UniformC ∧
      FullTheoremD ∧ OperatorD ∧ FullTheoremE := by
  obtain ⟨geometry, counting, dynamic, scalar, rates, points⟩ :=
    v5_full_five_targets_with_nonlocal_robin inputs
  have vector := VectorWall.uniform_of_windows matrix
  exact ⟨geometry, counting, dynamic, scalar, vector, rates, operatorD_of_fullD scalar vector rates, points⟩

theorem v51_full_five_targets (inputs : LocalAndGeometricInterfaces) :
    TheoremA ∧ TheoremB ∧ FullTheoremC ∧ FullTheoremD ∧ FullTheoremE :=
  full_five_targets_of_local_interfaces inputs

theorem v51_full_five_targets_with_nonlocal_robin (inputs : LocalAndGeometricInterfaces) :
    TheoremA ∧ TheoremB ∧ FullTheoremC ∧ NonlocalRobinOperatorC ∧ FullTheoremD ∧
      ScalarOperatorD ∧ FullTheoremE := by
  obtain ⟨geometry, counting, dynamic, scalar, rates, points⟩ :=
    v5_full_five_targets_with_nonlocal_robin inputs
  exact ⟨geometry, counting, dynamic, scalar, rates, scalarOperatorD_of_fullD scalar rates, points⟩

theorem v51_full_five_targets_with_operators (inputs : LocalAndGeometricInterfaces)
    (matrix : VectorWall.MatrixInputs) :
    TheoremA ∧ TheoremB ∧ FullTheoremC ∧ NonlocalRobinOperatorC ∧ VectorWall.UniformC ∧
      FullTheoremD ∧ OperatorD ∧ FullTheoremE :=
  v5_full_five_targets_with_operators inputs matrix

end Weyl
