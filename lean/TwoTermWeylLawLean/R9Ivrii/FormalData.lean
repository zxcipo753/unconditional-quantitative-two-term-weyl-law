module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Computability.Partrec
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Specifications for the Euclidean billiard problem

Section 1.1 and Theorem A use genuine first flights in an open set. Theorem B
uses formal graphs, signed travel and a free final isometry. These are different
notions of path. The propositions below are targets, not declarations of proofs.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal RealInnerProductSpace

namespace Ivrii

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev State (d : ℕ) := WithLp 2 (E d × E d)

variable {d : ℕ}

def pos (z : State d) : E d := z.ofLp.1
def vel (z : State d) : E d := z.ofLp.2
def state (x v : E d) : State d := WithLp.toLp 2 (x, v)

/-- A local defining function with the positive side inside the table.
The scale is fixed at the base point. -/
def Defines (Ω : Set (E d)) (x : E d) (f : E d → ℝ) : Prop :=
  f x = 0 ∧ ‖gradient f x‖ = 1 ∧ ∀ᶠ y in 𝓝 x, (y ∈ Ω ↔ 0 < f y)

def Domain (r : ℕ∞ω) (Ω : Set (E d)) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω ∧
  ∀ x ∈ frontier Ω, ∃ f, Defines Ω x f ∧ ∃ U ∈ 𝓝 x, ContDiffOn ℝ r f U

/-- The inward unit gradient of a local defining function. Only used on
the boundary of a domain of class at least C¹. -/
def normal (Ω : Set (E d)) (x : E d) : E d := by
  classical
  exact if h : ∃ f, Defines Ω x f ∧ ContDiffAt ℝ 1 f x then
    gradient h.choose x else 0

def sectionSpace (Ω : Set (E d)) : Set (State d) :=
  {z | pos z ∈ frontier Ω ∧ ‖vel z‖ = 1 ∧ 0 < ⟪normal Ω (pos z), vel z⟫}

def phase (Ω : Set (E d)) : Set (State d) :=
  {z | pos z ∈ Ω ∧ ‖vel z‖ = 1}

def ray (z : State d) (t : ℝ) : E d := pos z + t • vel z

def hitTimes (Ω : Set (E d)) (z : State d) : Set ℝ :=
  {t | 0 < t ∧ ray z t ∈ frontier Ω}

def flight (Ω : Set (E d)) (z : State d) : ℝ := sInf (hitTimes Ω z)

def impact (Ω : Set (E d)) (z : State d) : E d := ray z (flight Ω z)

/-- Also makes sense for an initial interior point. -/
def First (Ω : Set (E d)) (z : State d) : Prop :=
  flight Ω z ∈ hitTimes Ω z ∧ ∀ t ∈ Ioo 0 (flight Ω z), ray z t ∈ Ω

def Transverse (Ω : Set (E d)) (z : State d) : Prop :=
  First Ω z ∧ ⟪normal Ω (impact Ω z), vel z⟫ < 0

def reflect (n v : E d) : E d := v - (2 * ⟪n, v⟫) • n

/-- Values outside the regular domain never define a periodic state. -/
def B (Ω : Set (E d)) (z : State d) : State d :=
  state (impact Ω z) (reflect (normal Ω (impact Ω z)) (vel z))

def Regular (Ω : Set (E d)) (q : ℕ) (z : State d) : Prop :=
  z ∈ sectionSpace Ω ∧ ∀ i < q, Transverse Ω ((B Ω)^[i] z)

def fixed (Ω : Set (E d)) (q : ℕ) : Set (State d) :=
  {z | Regular Ω q z ∧ (B Ω)^[q] z = z}

def periodic (Ω : Set (E d)) : Set (State d) :=
  ⋃ q : ℕ, fixed Ω (q + 1)

def suspend (Ω : Set (E d)) (S : Set (State d)) : Set (State d) :=
  {w | ∃ z ∈ S, ∃ t ∈ Ioo 0 (flight Ω z), w = state (ray z t) (vel z)}

def periodicFlow (Ω : Set (E d)) := suspend Ω (periodic Ω)

/-- Initial interior ray, then zero or more regular bounces before a
grazing first hit, or infinitely many regular bounces in finite time. -/
def SingularForward (Ω : Set (E d)) (z : State d) : Prop :=
  (∃ k : ℕ, (∀ i < k, Transverse Ω ((B Ω)^[i] z)) ∧
    First Ω ((B Ω)^[k] z) ∧
    ⟪normal Ω (impact Ω ((B Ω)^[k] z)), vel ((B Ω)^[k] z)⟫ = 0) ∨
  ((∀ i : ℕ, Transverse Ω ((B Ω)^[i] z)) ∧
    Summable (fun i : ℕ => flight Ω ((B Ω)^[i] z)))

def exceptional (Ω : Set (E d)) : Set (State d) :=
  {z | z ∈ phase Ω ∧ (SingularForward Ω z ∨ SingularForward Ω (state (pos z) (-vel z)))}

/-- Flux through the collision section, and volume in the unit interior
phase space. The Euclidean product metric gives the induced surface
measures, up to the dimension-dependent normalization of Hausdorff measure. -/
def sectionMeasure (Ω : Set (E d)) : Measure (State d) :=
  ((μH[((2 * d - 2 : ℕ) : ℝ)] : Measure (State d)).restrict (sectionSpace Ω)).withDensity
    (fun z => ENNReal.ofReal ⟪normal Ω (pos z), vel z⟫)

def flowMeasure (Ω : Set (E d)) : Measure (State d) :=
  (μH[((2 * d - 1 : ℕ) : ℝ)] : Measure (State d)).restrict (phase Ω)

/-- Embedded patch with smooth inverse extending to ambient neighborhoods. -/
def Patch (r : ℕ∞ω) {k : ℕ} (U : Set (E k)) (p : E k → State d) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ r p U ∧
  ∃ a : State d → E k, LeftInvOn a p U ∧ ∀ x ∈ U, ∃ W ∈ 𝓝 (p x), ContDiffOn ℝ r a W

/-- For a section chart the patch must also be relatively open. -/
def Chart (r : ℕ∞ω) (Ω : Set (E d)) (U : Set (E (2*d-2))) (p : E (2*d-2) → State d) : Prop :=
  Patch r U p ∧ ∃ V, IsOpen V ∧ p '' U = sectionSpace Ω ∩ V

def displacement (Ω : Set (E d)) (q : ℕ) (z : State d) := (B Ω)^[q] z - z

/-- A positive-order derivative in a genuine local chart on the section.
Taking the displacement in the ambient vector space preserves the first
order of disagreement since the section is embedded. -/
def Detected (Ω : Set (E d)) (q : ℕ) (z : State d) (k : ℕ) : Prop :=
  0 < k ∧ ∃ U p x, Chart k Ω U p ∧ x ∈ U ∧ p x = z ∧
    (∀ᶠ y in 𝓝 x, Regular Ω q (p y)) ∧
    ContDiffAt ℝ k (displacement Ω q ∘ p) x ∧
    iteratedFDeriv ℝ k (displacement Ω q ∘ p) x ≠ 0

def Covered (k : ℕ) (M S : Set (State d)) : Prop :=
  ∃ U : ℕ → Set (E k), ∃ p : ℕ → E k → State d,
    (∀ i, Patch ∞ (U i) (p i) ∧ MapsTo (p i) (U i) M) ∧ S ⊆ ⋃ i, p i '' U i

def FiniteOrder (Ω : Set (E d)) : Prop :=
  ∀ q : ℕ, 0 < q → ∀ z ∈ fixed Ω q, ∃ k, Detected Ω q z k

def IvriiNull (Ω : Set (E d)) : Prop :=
  sectionMeasure Ω (periodic Ω) = 0 ∧ flowMeasure Ω (periodicFlow Ω) = 0

def Sharp (d : ℕ) : Prop :=
  let ball : Set (E d) := Metric.ball 0 1
  Domain ∞ ball ∧ dimH (fixed ball 3) = ((2*d-3 : ℕ) : ℝ≥0∞) ∧
    dimH (suspend ball (fixed ball 3)) = ((2*d-2 : ℕ) : ℝ≥0∞)

def TheoremA : Prop :=
  ∀ d : ℕ, 2 ≤ d → Sharp d ∧ ∀ Ω : Set (E d), Domain ∞ Ω →
    FiniteOrder Ω ∧ IvriiNull Ω ∧ flowMeasure Ω (exceptional Ω) = 0 ∧
    Covered (2*d-3) (sectionSpace Ω) (periodic Ω) ∧
    Covered (2*d-2) (phase Ω) (periodicFlow Ω) ∧
    dimH (periodic Ω) ≤ ((2*d-3 : ℕ) : ℝ≥0∞) ∧
    dimH (periodicFlow Ω) ≤ ((2*d-2 : ℕ) : ℝ≥0∞)

def IvriiIn (d : ℕ) : Prop := ∀ Ω : Set (E d), Domain ∞ Ω → IvriiNull Ω

/-! ## Theorem B. We write d = n + 1, with n ≥ 1. -/
namespace Formal

open MvPowerSeries

abbrev Vars (n : ℕ) := Fin n ⊕ Fin n
abbrev R (n : ℕ) := MvPowerSeries (Vars n) ℝ
abbrev Axis (n : ℕ) := Fin (n+1)
abbrev V (n : ℕ) := Axis n → R n
abbrev Axes (n : ℕ) := Option (Fin n) ≃ Axis n

variable {n : ℕ}

/-- A height series at a contact, in coordinates omitting one axis.
The constant term is the absolute height. Horizontal arguments are increments. -/
structure Graph (n : ℕ) where
  axes : Axes n
  base : Fin n → ℝ
  height : MvPowerSeries (Fin n) ℝ

def Graph.arg (g : Graph n) (p : V n) (i : Fin n) : R n :=
  p (g.axes (some i)) - C (g.base i)

def Graph.Incident (g : Graph n) (p : V n) : Prop :=
  (∀ i, constantCoeff (g.arg p i) = 0) ∧
  p (g.axes none) = MvPowerSeries.subst (g.arg p) g.height

def Graph.normal (g : Graph n) (p : V n) : V n := fun j =>
  match g.axes.symm j with
  | none => 1
  | some i => -MvPowerSeries.subst (g.arg p) (pderiv i g.height)

/-- The line parameters are slopes and intercepts. The Jacobian is tested
at the center, allowing every invertible formal change of variables. -/
def Full (p u : V n) : Prop :=
  ∃ e : Axes n, ∃ c : Vars n → R n, constantCoeff (u (e none)) ≠ 0 ∧
    (∀ i : Fin n, u (e (some i)) = c (.inl i) * u (e none) ∧
      p (e (some i)) = c (.inr i) + c (.inl i) * p (e none)) ∧
    (Matrix.of fun i j => constantCoeff (pderiv j (c i))).det ≠ 0

/-- Index zero is an arbitrary anchor on the initial ray. For i < q the
contact is p (i+1), the incoming unit vector u i, the outgoing one u (i+1).
Only the prefix through q is used. -/
structure Path (n : ℕ) where
  p : ℕ → V n
  u : ℕ → V n
  travel : ℕ → R n
  graph : ℕ → Graph n

structure Valid (q : ℕ) (P : Path n) : Prop where
  full : Full (P.p 0) (P.u 0)
  unit : ∀ i ≤ q, P.u i ⬝ᵥ P.u i = 1
  line : ∀ i < q, P.p (i+1) = P.p i + P.travel i • P.u i
  incidence : ∀ i < q, (P.graph i).Incident (P.p (i+1))
  transverse : ∀ i < q, constantCoeff (P.u i ⬝ᵥ (P.graph i).normal (P.p (i+1))) ≠ 0
  reflection : ∀ i < q, let N := (P.graph i).normal (P.p (i+1))
    (N ⬝ᵥ N) • (P.u i - P.u (i+1)) = (2 * (P.u i ⬝ᵥ N)) • N

structure Motion (n : ℕ) where
  O : Matrix (Axis n) (Axis n) ℝ
  orthogonal : O.transpose * O = 1
  t : Axis n → ℝ

def Motion.rotate (g : Motion n) (v : V n) : V n :=
  (g.O.map C).mulVec v

def Motion.shift (g : Motion n) : V n := fun j => C (g.t j)

def IdentityOnLines (q : ℕ) (P : Path n) (g : Motion n) : Prop :=
  g.rotate (P.u q) = P.u 0 ∧
  ∃ s : R n, P.p 0 = g.rotate (P.p q) + g.shift + s • P.u 0

def action (q : ℕ) (P : Path n) (g : Motion n) : R n :=
  (∑ i ∈ Finset.range q, (P.u i - P.u (i+1)) ⬝ᵥ P.p (i+1)) -
    g.rotate (P.u q) ⬝ᵥ g.shift

end Formal

def TheoremB : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ q : ℕ, ∀ P : Formal.Path n, ∀ g : Formal.Motion n,
    Formal.Valid q P → Formal.IdentityOnLines q P g → Formal.action q P g = 0

/-! ## Appendix A. Uniform order, including the least bound. -/

def Bounds (d q N : ℕ) (r : ℕ∞ω) : Prop :=
  ∀ Ω : Set (E d), Domain r Ω → ∀ z ∈ fixed Ω q, ∃ k ≤ N, Detected Ω q z k

def Optimal (d q N : ℕ) : Prop :=
  IsLeast {j : ℕ | 0 < j ∧ Bounds d q j ∞} N

def UniformFiniteOrder : Prop :=
  ∃ N : ℕ → ℕ → ℕ, Computable₂ N ∧ ∀ d : ℕ, 2 ≤ d → ∀ q : ℕ, 0 < q →
    Optimal d q (N d q) ∧ Bounds d q (N d q) (↑(N d q + 1)) ∧
    ∀ Ω : Set (E d), Domain (↑(N d q + 1)) Ω → sectionMeasure Ω (fixed Ω q) = 0

def ExactOrder (Ω : Set (E d)) (q : ℕ) (z : State d) (k : ℕ) : Prop :=
  IsLeast {j | Detected Ω q z j} k

def ShortReturns : Prop :=
  (∀ d : ℕ, 2 ≤ d → Optimal d 2 1 ∧ Optimal d 3 2) ∧
  ∃ Ω : Set (E 2), Domain ∞ Ω ∧ ∃ z ∈ fixed Ω 4,
    (∀ q : ℕ, 0 < q → q < 4 → z ∉ fixed Ω q) ∧ ExactOrder Ω 4 z 3

def doubleOrder (d : ℕ) : ℕ := if d = 2 then 7 else if d = 3 then 5 else 3

def DoubleReturns : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    IsGreatest {k | ∃ Ω : Set (E d), Domain ∞ Ω ∧
      ∃ z ∈ fixed Ω 2, ExactOrder Ω 4 z k} (doubleOrder d) ∧
    ∀ j : ℕ, 0 < j → ∀ N, Optimal d (4*j) N → doubleOrder d ≤ N

/-! ## Definitional tests. None of these tests asserts the proposition tested. -/

theorem fixed_spec (Ω : Set (E d)) (q : ℕ) (z : State d) :
    z ∈ fixed Ω q ↔ (z ∈ sectionSpace Ω ∧ ∀ i < q,
      Transverse Ω ((B Ω)^[i] z)) ∧ (B Ω)^[q] z = z := Iff.rfl

theorem ivrii_spec (d : ℕ) :
    IvriiIn d ↔ ∀ Ω : Set (E d), Domain ∞ Ω →
      sectionMeasure Ω (⋃ q : ℕ, fixed Ω (q+1)) = 0 ∧
      flowMeasure Ω (suspend Ω (⋃ q : ℕ, fixed Ω (q+1))) = 0 := Iff.rfl

theorem theoremA_spec :
    TheoremA ↔ ∀ d : ℕ, 2 ≤ d → Sharp d ∧ ∀ Ω : Set (E d), Domain ∞ Ω →
      (∀ q : ℕ, 0 < q → ∀ z ∈ fixed Ω q, ∃ k, Detected Ω q z k) ∧
      (sectionMeasure Ω (periodic Ω) = 0 ∧ flowMeasure Ω (periodicFlow Ω) = 0) ∧
      flowMeasure Ω (exceptional Ω) = 0 ∧
      Covered (2*d-3) (sectionSpace Ω) (periodic Ω) ∧
      Covered (2*d-2) (phase Ω) (periodicFlow Ω) ∧
      dimH (periodic Ω) ≤ ((2*d-3 : ℕ) : ℝ≥0∞) ∧
      dimH (periodicFlow Ω) ≤ ((2*d-2 : ℕ) : ℝ≥0∞) := Iff.rfl

open Formal in
theorem theoremB_spec :
    TheoremB ↔ ∀ n : ℕ, 1 ≤ n → ∀ q : ℕ, ∀ P : Path n, ∀ g : Motion n,
      Valid q P → (g.rotate (P.u q) = P.u 0 ∧
        ∃ s : R n, P.p 0 = g.rotate (P.p q) + g.shift + s • P.u 0) →
      (∑ i ∈ Finset.range q, (P.u i - P.u (i+1)) ⬝ᵥ P.p (i+1)) -
        g.rotate (P.u q) ⬝ᵥ g.shift = 0 := Iff.rfl

theorem uniform_spec :
    UniformFiniteOrder ↔ ∃ N : ℕ → ℕ → ℕ, Computable₂ N ∧
      ∀ d : ℕ, 2 ≤ d → ∀ q : ℕ, 0 < q →
        IsLeast {j : ℕ | 0 < j ∧ Bounds d q j ∞} (N d q) ∧
        Bounds d q (N d q) (↑(N d q + 1)) ∧
        ∀ Ω : Set (E d), Domain (↑(N d q + 1)) Ω → sectionMeasure Ω (fixed Ω q) = 0 :=
  Iff.rfl

end Ivrii
