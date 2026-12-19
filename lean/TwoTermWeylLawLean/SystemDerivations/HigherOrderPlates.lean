module

public import TwoTermWeylLawLean.HigherLaws
public import TwoTermWeylLawLean.SystemDerivations.FrozenChannel
public import TwoTermWeylLawLean.SystemDerivations.ScalarRayWindows
public import TwoTermWeylLawLean.R5ClampCoeff
public import TwoTermWeylLawLean.R5Trial
public import TwoTermWeylLawLean.Reduction

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.SystemDerivations
open Weyl.Systems Weyl.Windows

variable {d : ℕ} {Ω : Set (V d)}

def NonblockingNonperiodic {d : ℕ} (Ω : Set (V d)) : Prop :=
  liouville Ω (singular Ω) = 0 ∧ liouville Ω {z | RegularReturn Ω z} = 0

/-- **Internal discharge of `NonblockingNonperiodic Ω` from `TheoremA`**. -/
theorem nonblockingNonperiodic_of_A (hA : TheoremA) {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω) :
    NonblockingNonperiodic Ω :=
  theoremA_iff.mp hA d Ω hΩ

/-- **Internal derivation of `m = 1` clamped principal law** directly from `ScalarB Ω` and
the degree-0 Dirichlet Hodge form law (NO `MixedTests` and NO `HigherCopies`). -/
theorem first_clamped_of_scalar_and_form0 (hΩ : Domain Ω)
    (hSc : ScalarB Ω)
    (hF0 : PositiveLaw Ω (hodgeMode (p := 0) Ω .dirichlet false) (formPair Ω) 1
      (Nat.choose d 0 * a d) (Wall.dirichlet.sign * diffChoose (d - 1) 0 * b d)) :
    principalLaw Ω (clamped Ω 1) (energy Ω 1) 1 (clampCoeff 1 d) := by
  obtain ⟨⟨S, hS⟩, hS_law⟩ := hSc.1 .dirichlet
  have hh := hS_law S hS .closed 1 le_rfl
  have hl := (hF0 .closed).2
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, diffChoose_zero, Wall.sign,
    neg_one_mul, mul_one, div_one] at hl hh
  have hb := Clamped.bounded hΩ (m := 1) le_rfl .closed
  unfold principalLaw
  rw [clamp_one hΩ.1]
  have heq : (fun t : ℝ => ((sSup (dimensions (clamped Ω 1) (mass Ω) (energy Ω 1) .closed (t ^ (2 * 1))) : ℕ) : ℝ)) =
      fun t : ℝ => ((sSup (dimensions (clamped Ω 1) (mass Ω) (energy Ω 1) .closed (t ^ 2)) : ℕ) : ℝ) := by
    funext t; simp
  rw [heq]
  refine law_sandwich hl hh ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hlo : ((sSup (modeDims (hodgeMode (p := 0) Ω .dirichlet false) (formPair Ω) .closed (t ^ 2)) : ℕ) : ℝ) ≤
      ((sSup (dimensions (clamped Ω 1) (mass Ω) (energy Ω 1) .closed (t ^ 2)) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (csSup_le_csSup' (hb (t ^ 2)) (forms_into_clamped hΩ (t ^ 2)))
  have hhi : ((sSup (dimensions (clamped Ω 1) (mass Ω) (energy Ω 1) .closed (t ^ 2)) : ℕ) : ℝ) ≤
      count S.μ .closed 1 t := by
    simpa [pow_one] using Clamped.count_le hΩ hS le_rfl .closed ht
  exact ⟨hlo, hhi⟩

def essentialRows (Ω : Set (V d)) (value slope : Bool) (location : V d) (field : Func d) : Prop :=
  (value = true → field location = 0) ∧
  (slope = true → fderiv ℝ field location (normal Ω location) = 0)

inductive PrincipalRows (Ω : Set (V d)) (location : V d) :
    ℕ → (Func d → ℝ) → (Func d → Prop) → Channel d → Prop where
  | full (order : ℕ) (ho : 1 ≤ order) :
      PrincipalRows Ω location order (energy Ω order)
        (fun field => ∀ degree < order, ∀ indices, coordJet field location degree indices = 0)
        (jetChannel d order)
  | natural (α : ℝ) (lower : -1 / ((d : ℝ) - 1) < α) (upper : α < 1)
      (value slope : Bool) (distinct : (value && slope) = false) :
      PrincipalRows Ω location 2 (plateEnergy Ω α) (essentialRows Ω value slope location)
        (bending d α value slope)

def FrozenScalarWaves : Prop :=
  ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω → ∀ order : ℕ, 2 ≤ order →
    ∀ (bulk : Func d → ℝ) (rows : V d → Func d → Prop) (symbol : Channel d),
    (∀ location, PrincipalRows Ω location order bulk (rows location) symbol) →
    ∃ frame : PrincipalFrame Ω
        (fun field => ContDiff ℝ ∞ field ∧ ∀ location ∈ frontier Ω, rows location field) bulk order,
      ∀ shift, symbol.solves shift → ScalarRayWindows frame (shift.integral order)

theorem constant_symbol (waves : FrozenScalarWaves) (hΩ : Domain Ω)
    (geom : NonblockingNonperiodic Ω) {order : ℕ} (higher : 2 ≤ order) {bulk : Func d → ℝ}
    {rows : V d → Func d → Prop} {symbol : Channel d} {shift : Shift d}
    (frozen : ∀ location, PrincipalRows Ω location order bulk (rows location) symbol)
    (solved : symbol.solves shift) :
    principalLaw Ω (fun field => ContDiff ℝ ∞ field ∧ ∀ location ∈ frontier Ω, rows location field)
      bulk order (shift.integral order) := by
  obtain ⟨frame, windows⟩ := waves d Ω hΩ order higher bulk rows symbol frozen
  have identify (freq : ℝ) := (frame.maximal (by omega) (fun _ valid =>
    bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 valid.1.continuous) freq).csSup_eq
  have equality : (fun freq : ℝ => ({index | frame.μ index ≤ freq ^ 2}.ncard : ℝ)) =
      count frame.μ .closed 1 := by
    funext freq
    simp only [count, pow_one, mul_one, Cut.test]
  unfold principalLaw
  simp_rw [identify]
  rw [equality]
  exact (windows shift solved).law hΩ geom.1 geom.2 .closed

theorem higherB_of_A_and_classical (hA : TheoremA) (hΩ : Domain Ω)
    (hSc : ScalarB Ω)
    (hF0 : PositiveLaw Ω (hodgeMode (p := 0) Ω .dirichlet false) (formPair Ω) 1
      (Nat.choose d 0 * a d) (Wall.dirichlet.sign * diffChoose (d - 1) 0 * b d))
    (waves : FrozenScalarWaves) : HigherB Ω := by
  have geom := nonblockingNonperiodic_of_A hA hΩ
  rw [higher_iff hΩ]
  constructor
  · intro order ho
    rcases ho.eq_or_lt with rfl | htwo
    · exact first_clamped_of_scalar_and_form0 hΩ hSc hF0
    rw [← jet_integral hΩ.1 htwo]
    exact constant_symbol waves hΩ geom htwo
      (rows := fun location field => ∀ degree < order, ∀ indices,
        coordJet field location degree indices = 0)
      (fun _ => .full order ho) (solve_jet d order)
  intro α lower upper
  have hl := HalfSpace.admissible hΩ.1 lower
  have applyRows := fun (value slope : Bool) (distinct : (value && slope) = false)
      {data : Shift d} (solved : (bending d α value slope).solves data) =>
    constant_symbol waves hΩ geom (order := 2) le_rfl (rows := essentialRows Ω value slope)
      (fun _ => .natural α lower upper value slope distinct) solved
  refine ⟨?_, ?_, ?_⟩
  · simpa only [essentialRows, true_implies, Bool.false_eq_true, false_implies, and_true,
      value_integral hΩ.1] using applyRows true false (by decide) (solve_value d α)
  · simpa only [essentialRows, true_implies, Bool.false_eq_true, false_implies, true_and,
      normal_integral hΩ.1] using applyRows false true (by decide) (solve_normal d α)
  · simpa only [essentialRows, Bool.false_eq_true, false_implies, and_true, implies_true,
      free_integral hΩ.1 hl upper] using applyRows false false (by decide) (solve_free hl upper)

end Weyl.SystemDerivations
