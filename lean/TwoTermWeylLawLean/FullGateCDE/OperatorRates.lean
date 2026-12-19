module
public import TwoTermWeylLawLean.FullGateCDE.FullSpecs
public import TwoTermWeylLawLean.SystemDerivations.MatrixDynamics

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace Weyl
open FullSpec Upgrade58.NonlocalRobinTraceNorm

variable {d rank : ℕ} {Ω D : Set (V d)}

def nonlocalDistance {operator : Operator Ω} {base changed : Spectrum d}
    (natural : Realization Ω D (constantOp Ω 0) base)
    (perturbed : Realization Ω D operator changed) (cut : Cut) (t : ℝ) : ℝ :=
  let space := joint natural perturbed cut t
  let first : range (lowVectors natural cut t) ⊆ space := fun _ hi => Submodule.subset_span (Or.inl hi)
  let second : range (lowVectors perturbed cut t) ⊆ space := fun _ hi => Submodule.subset_span (Or.inr hi)
  traceNorm (projector (inside second) - projector (inside first))

def ScalarOperatorFamily (Ω : Set (V d)) (rate : (ℝ → ℝ) → Prop) :=
  ∀ D, Partition Ω D → ∀ operator : Operator Ω, operator.IsSymmetric →
    ∀ {base changed : Spectrum d} (natural : Realization Ω D (constantOp Ω 0) base)
      (perturbed : Realization Ω D operator changed) (cut : Cut),
      rate (nonlocalDistance natural perturbed cut) ∧
      ∀ ψ, ContDiff ℝ ∞ ψ → rate (fun t => ‖weightedRemainder Ω D changed cut ψ t‖)

def OperatorFamily (Ω : Set (V d)) (rate : (ℝ → ℝ) → Prop) :=
  ScalarOperatorFamily Ω rate ∧
  (∀ rank : ℕ, 0 < rank → ∀ (projection : MatrixProjection Ω rank) (operator : VectorWall.Term Ω rank),
    operator.IsSymmetric → ∀ base, VectorWall.Realizes projection 0 base →
    ∀ changed, VectorWall.Realizes projection operator changed → ∀ cut,
      rate (VectorWall.projectorDistance base changed cut) ∧
      ∀ ψ, ContDiff ℝ ∞ ψ → rate (fun t => ‖VectorWall.weighted projection changed cut ψ t‖))

theorem dynamic_of_distance {β : ℝ} {error : ℝ → ℝ} (nonneg : ∀ t, 0 ≤ error t)
    (estimate : ∃ bound : ℝ, 0 < bound ∧ ∀ᶠ t in atTop,
      error t ≤ bound * t ^ (d - 1) * dynamicInf Ω β t) :
    InfimumBound d error (dynamicCost Ω β) := by
  obtain ⟨bound, pos, limits⟩ := estimate
  refine ⟨bound, pos, ?_⟩
  filter_upwards [limits, eventually_gt_atTop (0 : ℝ)] with t limit ht
  unfold normalized
  rw [abs_of_nonneg (nonneg t), div_le_iff₀ (by positivity : 0 < t ^ (d - 1))]
  exact limit.trans_eq (by change _ = bound * dynamicInf Ω β t * _; ring)

theorem scalar_operators_of_family (scalar : NonlocalRobinOperatorC)
    (domain : Domain Ω) {rate : (ℝ → ℝ) → Prop} (family : ForAllCRemainders Ω rate) :
    ScalarOperatorFamily Ω rate := by
  obtain ⟨_, _, _, _, _, _, _, transfer⟩ := family
  intro D partition operator symm base changed natural perturbed cut
  constructor
  · apply transfer
    intro β lower upper
    have positive : ∀ t, 0 ≤ nonlocalDistance natural perturbed cut t := by
      intro t
      unfold nonlocalDistance
      apply traceNorm_nonneg
    apply dynamic_of_distance positive
    obtain ⟨bound, pos, limits⟩ := (scalar d Ω domain D partition operator symm β lower upper
      natural perturbed).1
    exact ⟨bound, pos, limits.mono fun _ limit => limit cut⟩
  · intro ψ smooth
    exact transfer _ fun β lower upper => (scalar d Ω domain D partition operator symm β lower upper
      natural perturbed).2 cut ψ smooth

theorem operators_of_family (scalar : NonlocalRobinOperatorC) (matrix : VectorWall.UniformC)
    (domain : Domain Ω) {rate : (ℝ → ℝ) → Prop} (family : ForAllCRemainders Ω rate) :
    OperatorFamily Ω rate := by
  refine ⟨scalar_operators_of_family scalar domain family, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, transfer⟩ := family
  · intro rank positive projection operator symm base natural changed perturbed cut
    have data := (matrix d Ω domain rank positive projection ‖operator‖ (norm_nonneg _)).2 base natural
    constructor
    · apply transfer
      intro β lower upper
      have pos : ∀ t, 0 ≤ VectorWall.projectorDistance base changed cut t := by
        intro t
        unfold VectorWall.projectorDistance specTraceNorm
        apply Finset.sum_nonneg
        exact fun _ _ => Real.sqrt_nonneg _
      apply dynamic_of_distance pos
      obtain ⟨bound, hb, limits⟩ := (data β lower upper).1
      exact ⟨bound, hb, limits.mono fun _ limit => limit operator symm le_rfl changed perturbed cut⟩
    · intro ψ smooth
      apply transfer
      intro β lower upper
      apply dynamic_of_distance (fun _ => norm_nonneg _)
      obtain ⟨bound, hb, limits⟩ := (data β lower upper).2 ψ smooth
      exact ⟨bound, hb, limits.mono fun _ limit => limit operator symm le_rfl changed perturbed cut⟩

def OperatorRates (family : ∀ dim : ℕ, Set (V dim) → ((ℝ → ℝ) → Prop) → Prop) : Prop :=
  ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
    (∀ majorant, Majorants Ω majorant → ∀ β : ℝ, 0 < β → β < 1 / 2 →
      family d Ω (SmoothSharpRate Ω majorant β) ∧ family d Ω (SmoothAltRate Ω majorant β)) ∧
    (Convex ℝ Ω → (∀ pos ∈ frontier Ω, AnalyticAt ℝ (sd Ω) pos) →
      family d Ω (SharpAnalyticRate Ω)) ∧
    (Convex ℝ Ω → (∀ pos ∈ frontier Ω, AnalyticAt ℝ (sd Ω) pos) → AlgebraicWall Ω →
      family d Ω (DoubleLogRate Ω)) ∧
    (AlgebraicWall Ω → family d Ω (DoubleLogRate Ω))

def ScalarOperatorD := OperatorRates (@ScalarOperatorFamily)

def OperatorD := OperatorRates (@OperatorFamily)

theorem operatorRates_of_fullD {family : ∀ dim : ℕ, Set (V dim) → ((ℝ → ℝ) → Prop) → Prop}
    (convertRate : ∀ dim (domain : Set (V dim)), Domain domain →
      ∀ rate, ForAllCRemainders domain rate → family dim domain rate)
    (rates : FullTheoremD) : OperatorRates family := by
  intro d Ω domain
  obtain ⟨primary, alt, analytic, convex, polynomial⟩ := rates.1 d Ω domain
  have applyRate := fun {rate} => convertRate d Ω domain rate
  exact ⟨fun majorant bounds β lower upper =>
    ⟨applyRate (primary.2 majorant bounds β lower upper).2,
      applyRate (alt majorant bounds β lower upper).2⟩,
    fun shape regular => applyRate (analytic shape regular),
    fun shape regular wall => applyRate (convex shape regular wall),
    fun wall => applyRate (polynomial wall)⟩

theorem scalarOperatorD_of_fullD (scalar : NonlocalRobinOperatorC) (rates : FullTheoremD) :
    ScalarOperatorD :=
  operatorRates_of_fullD (family := @ScalarOperatorFamily)
    (fun _ _ domain _ => scalar_operators_of_family scalar domain) rates

theorem operatorD_of_fullD (scalar : NonlocalRobinOperatorC) (matrix : VectorWall.UniformC)
    (rates : FullTheoremD) : OperatorD :=
  operatorRates_of_fullD (family := @OperatorFamily)
    (fun _ _ domain _ => operators_of_family scalar matrix domain) rates

end Weyl
