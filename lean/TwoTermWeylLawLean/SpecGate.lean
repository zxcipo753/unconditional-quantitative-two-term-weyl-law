module

public import Mathlib

@[expose] public section

/-!
# Statements of the two-term Weyl problem

Geometric and spectral data are defined here, without fields for the
conclusions of propagation, elliptic regularity or sharp asymptotics.
The five targets at the end are propositions. Their definitions alone do
not supply proofs.
-/

noncomputable section

open Set Filter MeasureTheory Asymptotics Metric
open scoped RealInnerProductSpace ContDiff Topology ENNReal ComplexConjugate

namespace Weyl

abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Dir (d : ℕ) := ↥(sphere (0 : V d) 1)
abbrev State (d : ℕ) := V d × Dir d
abbrev Phase (d : ℕ) := V d × V d

variable {d : ℕ}

def axis (i : Fin d) : V d := EuclideanSpace.single i 1

def omega (j : ℕ) : ℝ := Real.pi ^ ((j : ℝ) / 2) / Real.Gamma (1 + (j : ℝ) / 2)
def a (j : ℕ) : ℝ := omega j / (2 * Real.pi) ^ j
def b (j : ℕ) : ℝ := a (j - 1) / 4

def sd (Ω : Set (V d)) (x : V d) : ℝ := infDist x Ωᶜ - infDist x Ω

def Domain (Ω : Set (V d)) : Prop :=
  2 ≤ d ∧ Ω.Nonempty ∧ IsOpen Ω ∧ Bornology.IsBounded Ω ∧
    ∀ y ∈ frontier Ω, ContDiffAt ℝ ∞ (sd Ω) y

def normal (Ω : Set (V d)) (x : V d) : V d := -gradient (sd Ω) x

def dx (Ω : Set (V d)) : Measure (V d) := volume.restrict Ω

/-- Mathlib uses powers of diameter in its Hausdorff measure. -/
def area (Ω : Set (V d)) : Measure (V d) :=
  ENNReal.ofReal (omega (d - 1) / 2 ^ (d - 1)) •
    (Measure.hausdorffMeasure ((d - 1 : ℕ) : ℝ)).restrict (frontier Ω)

def vol (Ω : Set (V d)) : ℝ := volume.real Ω
def surf (Ω : Set (V d)) : ℝ := (area Ω).real univ
def directions (d : ℕ) : Measure (Dir d) := (volume : Measure (V d)).toSphere
def liouville (Ω : Set (V d)) : Measure (State d) := (dx Ω).prod (directions d)

def tang (N u : V d) : V d := u - ⟪u, N⟫ • N
def reflect (N u : V d) : V d := u - (2 * ⟪u, N⟫) • N
def compress (Ω : Set (V d)) (x v : V d) : Phase d := by
  classical
  exact (x, if x ∈ Ω then v else tang (normal Ω x) v)

/-- Time 0 lies strictly between hits 0 and 1. Both ends of the sequence
escape, so a compact interval contains only finitely many hits. -/
structure Orbit (d : ℕ) where
  t : ℤ → ℝ
  y : ℤ → V d
  u : ℤ → V d

def Orbit.atFlight (o : Orbit d) (i : ℤ) (s : ℝ) : V d :=
  o.y i + (s - o.t i) • o.u i

def Regular (Ω : Set (V d)) (z : State d) (o : Orbit d) : Prop :=
  z.1 ∈ Ω ∧ o.t 0 < 0 ∧ 0 < o.t 1 ∧ o.atFlight 0 0 = z.1 ∧ o.u 0 = z.2.val ∧
  StrictMono o.t ∧ Tendsto o.t atTop atTop ∧ Tendsto o.t atBot atBot ∧
  ∀ i : ℤ, o.y i ∈ frontier Ω ∧ ‖o.u i‖ = 1 ∧
    ⟪o.u (i - 1), normal Ω (o.y i)⟫ > 0 ∧
    o.u i = reflect (normal Ω (o.y i)) (o.u (i - 1)) ∧
    o.atFlight i (o.t (i + 1)) = o.y (i + 1) ∧
    ∀ s ∈ Ioo (o.t i) (o.t (i + 1)), o.atFlight i s ∈ Ω

def shape (Ω : Set (V d)) (x v : V d) : ℝ :=
  ⟪fderiv ℝ (normal Ω) x v, v⟫

def Straight (I : Set ℝ) (γ : ℝ → Phase d) (s : ℝ) (x v : V d) : Prop :=
  ∀ᶠ t in 𝓝[I \ {s}] s, γ t = (x + (t - s) • v, v)

/-- A curve on the compressed unit characteristic set. At the wall the
second entry is tangential. In a tubular chart use position, projected
velocity and distance times normal velocity as continuous coordinates. -/
def Generalized (Ω : Set (V d)) (z : State d) (I : Set ℝ) (γ : ℝ → Phase d) : Prop :=
  I.OrdConnected ∧ 0 ∈ I ∧ z.1 ∈ Ω ∧ γ 0 = (z.1, z.2.val) ∧
  ∀ s ∈ I, let x := (γ s).1; let v := (γ s).2
    let N := normal Ω x
    let X := fun t => (γ t).1
    let P := fun t => tang (normal Ω (X t)) (γ t).2
    let R := fun t => sd Ω (X t) * ⟪(γ t).2, normal Ω (X t)⟫
    (x ∈ Ω ∧ ‖v‖ = 1 ∧ Straight I γ s x v) ∨
    (x ∈ frontier Ω ∧ ⟪v, N⟫ = 0 ∧
      ContinuousWithinAt X I s ∧ ContinuousWithinAt P I s ∧ ContinuousWithinAt R I s ∧
      ((‖v‖ < 1 ∧
        let c := Real.sqrt (1 - ‖v‖ ^ 2)
        Straight (I ∩ Iic s) γ s x (v + c • N) ∧
        Straight (I ∩ Ici s) γ s x (v - c • N)) ∨
       (‖v‖ = 1 ∧
        ((shape Ω x v < 0 ∧ Straight I γ s x v) ∨
         (0 ≤ shape Ω x v ∧ HasDerivWithinAt X v I s ∧
          HasDerivWithinAt P ((-shape Ω x v) • N) I s ∧ HasDerivWithinAt R 0 I s)))))

def Returns (Ω : Set (V d)) (z : State d) (oriented : Bool) : Prop :=
  ∃ I γ, Generalized Ω z I γ ∧ ∃ s ∈ I, 0 < s ∧ (γ s).1 = z.1 ∧
    (oriented = true → (γ s).2 = z.2.val)

def Agrees (Ω : Set (V d)) (z : State d) (o : Orbit d) : Prop :=
  ∀ I γ, Generalized Ω z I γ → ∀ s ∈ I, ∀ i : ℤ, o.t i ≤ s → s < o.t (i+1) →
    γ s = compress Ω (o.atFlight i s) (o.u i)

def TheoremA : Prop :=
  ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
    (∃ E : Set (State d), E ⊆ Ω ×ˢ univ ∧ liouville Ω E = 0 ∧
      ∀ z : State d, z.1 ∈ Ω → z ∉ E → ∃ o, Regular Ω z o ∧ Agrees Ω z o) ∧
    liouville Ω {z | Returns Ω z true} = 0

/-- Existence of a complete ordinary orbit rules out both types of
exception in Section 2. At an impact use the new flight. -/
def Near (Ω : Set (V d)) (L : ℕ) (ε : ℝ) (z : State d) (s : ℝ) : Prop :=
  0 < s ∧ s ≤ L ∧ ∃ o, Regular Ω z o ∧ ∃ j : ℕ, 1 ≤ j ∧ j ≤ L ∧
    o.t j ≤ s ∧ s < o.t (j + 1) ∧
    ‖o.atFlight j s - z.1‖ + ‖o.u j - z.2.val‖ ≤ ε

def W (Ω : Set (V d)) (L : ℕ) (ε : ℝ) (z : State d) : ℝ :=
  sSup (insert 0 ((fun s : ℝ => 1 / (1 + s)) '' {s | Near Ω L ε z s}))

/-! ## Scalar realizations, powers and cutoff conventions -/

abbrev Func (d : ℕ) := V d → ℂ

/-- Values, distributional first derivatives and boundary trace. -/
structure Field (d : ℕ) where
  f : Func d
  g : Fin d → Func d
  tr : Func d

def H1 (Ω : Set (V d)) (u : Field d) : Prop :=
  MemLp u.f 2 (dx Ω) ∧ MemLp u.tr 2 (area Ω) ∧
  ∀ i, MemLp (u.g i) 2 (dx Ω) ∧
    ∀ φ : Func d, ContDiff ℝ ∞ φ →
      (∫ x, u.g i x * φ x + u.f x * fderiv ℝ φ x (axis i) ∂dx Ω) =
      ∫ y, u.tr y * φ y * ((normal Ω y i : ℝ) : ℂ) ∂area Ω

def Essential (Ω D : Set (V d)) (u : Field d) : Prop :=
  H1 Ω u ∧ ∀ᵐ y ∂(area Ω).restrict D, u.tr y = 0

def pair (Ω : Set (V d)) (f g : Func d) : ℂ :=
  ∫ x, f x * conj (g x) ∂dx Ω

def ScalarMode (Ω D : Set (V d)) (σ : V d → ℝ) (μ : ℝ) (u : Field d) : Prop :=
  Essential Ω D u ∧ ContDiffOn ℝ ∞ u.f Ω ∧
  ∀ v, Essential Ω D v →
    (∑ i, pair Ω (u.g i) (v.g i)) +
      (∫ y, (σ y : ℂ) * u.tr y * conj (v.tr y) ∂(area Ω).restrict (frontier Ω \ D)) =
    (μ : ℂ) * pair Ω u.f v.f

structure Spectrum (d : ℕ) where
  μ : ℕ → ℝ
  φ : ℕ → Field d

/-- The enumeration may be unsorted. Completeness is by the vanishing
of the orthogonal complement in L². -/
def BasisFor (Ω D : Set (V d)) (σ : V d → ℝ) (S : Spectrum d) : Prop :=
  (∀ j, ScalarMode Ω D σ (S.μ j) (S.φ j)) ∧
  (∀ i j, pair Ω (S.φ i).f (S.φ j).f = if i = j then 1 else 0) ∧
  (∀ f, MemLp f 2 (dx Ω) → (∀ j, pair Ω f (S.φ j).f = 0) → ∀ᵐ x ∂dx Ω, f x = 0) ∧
  Tendsto S.μ atTop atTop

def Spectral (Ω D : Set (V d)) (σ : V d → ℝ) (P : Spectrum d → Prop) : Prop :=
  (∃ S, BasisFor Ω D σ S) ∧ ∀ S, BasisFor Ω D σ S → P S

inductive Cut where
  | closed
  | strict
  deriving DecidableEq

def Cut.test : Cut → ℝ → ℝ → Prop
  | .closed => (· ≤ ·)
  | .strict => (· < ·)

def count (μ : ℕ → ℝ) (c : Cut) (m : ℕ) (t : ℝ) : ℝ :=
  (({j | c.test (μ j ^ m) (t ^ (2 * m))} : Set ℕ).ncard : ℝ)

def remainder (Ω : Set (V d)) (N : ℝ → ℝ) (A B t : ℝ) : ℝ :=
  N t - A * vol Ω * t ^ d - B * surf Ω * t ^ (d - 1)

def Law (Ω : Set (V d)) (N : ℝ → ℝ) (A B : ℝ) : Prop :=
  remainder Ω N A B =o[atTop] (fun t : ℝ => t ^ (d - 1))

inductive Wall where
  | dirichlet
  | neumann
  deriving DecidableEq

def Wall.sign : Wall → ℝ
  | .dirichlet => -1
  | .neumann => 1

def Wall.D (w : Wall) (Ω : Set (V d)) : Set (V d) :=
  match w with
  | .dirichlet => frontier Ω
  | .neumann => ∅

def err (Ω : Set (V d)) (w : Wall) (S : Spectrum d) (c : Cut) : ℝ → ℝ :=
  remainder Ω (count S.μ c 1) (a d) (w.sign * b d)

def ScalarB (Ω : Set (V d)) : Prop :=
  (∀ w : Wall, Spectral Ω (w.D Ω) 0 fun S =>
    ∀ (c : Cut) (m : ℕ), 1 ≤ m → Law Ω (count S.μ c m) (a d) (w.sign * b d)) ∧
  ∀ σ : V d → ℝ, MemLp σ ⊤ (area Ω) → Spectral Ω ∅ σ fun S =>
    ∀ (c : Cut) (m : ℕ), 1 ≤ m → Law Ω (count S.μ c m) (a d) (b d)

/-! ## Higher order scalar realizations -/

def mass (Ω : Set (V d)) (u : Func d) : ℝ :=
  ∫ x, ‖u x‖ ^ 2 ∂dx Ω

/-- Dimensions of subspaces on which the quadratic form is below
the cutoff. Positivity of mass gives linear independence modulo null sets. -/
def dimensions {F : Type} [AddCommGroup F] [Module ℂ F] (admissible : F → Prop)
    (M Q : F → ℝ) (c : Cut) (E : ℝ) : Set ℕ :=
  {n | ∃ u : Fin n → F, ∀ z : Fin n → ℂ, z ≠ 0 →
    let v := ∑ i, z i • u i
    admissible v ∧ 0 < M v ∧ c.test (Q v) (E * M v)}

def Variational {F : Type} [AddCommGroup F] [Module ℂ F]
    (Ω : Set (V d)) (admissible : F → Prop) (M Q : F → ℝ) (m : ℕ) (A B : ℝ) : Prop :=
  ∀ c : Cut, (∀ E, BddAbove (dimensions admissible M Q c E)) ∧
    Law Ω (fun t => (sSup (dimensions admissible M Q c (t ^ (2*m))) : ℕ)) A B

def coordJet (u : Func d) (x : V d) (m : ℕ) (I : Fin m → Fin d) : ℂ :=
  iteratedFDeriv ℝ m u x (fun k => axis (I k))

def energy (Ω : Set (V d)) (m : ℕ) (u : Func d) : ℝ :=
  ∫ x, ∑ I : Fin m → Fin d, ‖coordJet u x m I‖ ^ 2 ∂dx Ω

def clamped (Ω : Set (V d)) (m : ℕ) (u : Func d) : Prop :=
  ContDiff ℝ ∞ u ∧ ∀ y ∈ frontier Ω, ∀ j < m, ∀ I, coordJet u y j I = 0

def clampCoeff (m d : ℕ) : ℝ :=
  (∫ η in ball (0 : V (d - 1)) 1,
    (-1 / 4 : ℝ) - (∑ j ∈ Finset.Ico 1 m,
      let ρ := ((‖η‖ : ℂ) ^ 2 - Complex.exp (2 * Real.pi * Complex.I * j / m)) ^
        ((1 : ℂ) / 2)
      (Complex.arctan ((Real.sqrt (1 - ‖η‖ ^ 2) : ℂ) / ρ)).re) / Real.pi) /
    (2 * Real.pi) ^ (d - 1)

def lap (u : Func d) (x : V d) : ℂ := ∑ i : Fin d, coordJet u x 2 (fun _ => i)

def plateEnergy (Ω : Set (V d)) (α : ℝ) (u : Func d) : ℝ :=
  (1 - α) * energy Ω 2 u + α * mass Ω (lap u)

def freeAngle (α t : ℝ) : ℝ :=
  if 1 - (1 - α) * t ^ 2 = 0 then Real.pi / 2 else
    Real.arctan (Real.sqrt (1 - t ^ 2) * (1 + (1 - α) * t ^ 2) ^ 2 /
      (Real.sqrt (1 + t ^ 2) * (1 - (1 - α) * t ^ 2) ^ 2))

def freeCoeff (d : ℕ) (α : ℝ) : ℝ :=
  let f := 4 * α - 1 - 3 * α ^ 2 + 2 * (1 - α) * Real.sqrt (2 * α ^ 2 - 2 * α + 1)
  b d * (4 * f ^ ((1 - (d : ℝ)) / 4) - 1 - 4 * ((d : ℝ) - 1) / Real.pi *
    ∫ t in (0 : ℝ)..1, t ^ (d - 2) * freeAngle α t)

def HigherB (Ω : Set (V d)) : Prop :=
  (∀ m : ℕ, 1 ≤ m → Variational Ω (clamped Ω m) (mass Ω) (energy Ω m) m (a d)
    (clampCoeff m d)) ∧
  ∀ α : ℝ, -1 / ((d : ℝ) - 1) < α → α < 1 →
    let P := fun (T : Func d → Prop) =>
      Variational Ω (fun u => ContDiff ℝ ∞ u ∧ T u) (mass Ω) (plateEnergy Ω α) 2 (a d)
    P (fun u => ∀ y ∈ frontier Ω, u y = 0) (-b d) ∧
    P (fun u => ∀ y ∈ frontier Ω, fderiv ℝ u y (normal Ω y) = 0) (b d) ∧
    Variational Ω (fun u => ContDiff ℝ ∞ u) (mass Ω) (plateEnergy Ω α) 2 (a d)
      (freeCoeff d α)

/-! ## Forms and systems -/

/-- Maximal size of an orthonormal family of modes below the cutoff.
The spectral parameter is the eigenvalue, not its square root. -/
def modeDims {F : Type} (mode : ℝ → F → Prop) (ip : F → F → ℂ)
    (c : Cut) (E : ℝ) : Set ℕ :=
  {n | ∃ u : Fin n → F, ∃ s : Fin n → ℝ,
    (∀ i, 0 < s i ∧ c.test (s i) E ∧ mode (s i) (u i)) ∧
    ∀ i j, ip (u i) (u j) = if i = j then 1 else 0}

def PositiveLaw {F : Type} (Ω : Set (V d)) (mode : ℝ → F → Prop)
    (ip : F → F → ℂ) (speed A B : ℝ) : Prop :=
  ∀ c : Cut, (∀ E, BddAbove (modeDims mode ip c E)) ∧
    Law Ω (fun t => (sSup (modeDims mode ip c ((t / speed) ^ 2)) : ℕ)) A B

abbrev Form (d p : ℕ) := V d → ContinuousAlternatingMap ℝ (V d) ℂ (Fin p)

variable {p : ℕ}

def component (u : Form d p) (w : Fin p → V d) : Func d := fun x => u x w

def formPair (Ω : Set (V d)) (u v : Form d p) : ℂ :=
  (∑ I : Fin p → Fin d, pair Ω (component u (axis ∘ I)) (component v (axis ∘ I))) /
    (Nat.factorial p : ℂ)

def exterior (u : Form d p) (x : V d) (w : Fin (p+1) → V d) : ℂ :=
  ∑ i : Fin (p+1), (-1 : ℂ) ^ i.val * fderiv ℝ (component u (w ∘ i.succAbove)) x (w i)

def codiff (u : Form d (p+1)) (x : V d) (w : Fin p → V d) : ℂ :=
  -∑ i : Fin d, fderiv ℝ (component u (Fin.cons (axis i) w)) x (axis i)

def Tangential (N : V d) (w : Fin p → V d) : Prop := ∀ i, ⟪w i, N⟫ = 0

def coclosedAt : (p : ℕ) → Form d p → V d → Prop
  | 0, _, _ => True
  | _+1, u, x => ∀ w, codiff u x w = 0

def lowerTrace : (p : ℕ) → Form d p → V d → V d → Wall → Prop
  | 0, _, _, _, _ => True
  | _+1, u, x, N, .dirichlet => ∀ w, Tangential N w → codiff u x w = 0
  | _+1, u, x, N, .neumann => ∀ w, u x (Fin.cons N w) = 0

/-- The signs of Dirichlet and Neumann label relative and absolute data. -/
def hodgeMode (Ω : Set (V d)) (w : Wall) (co : Bool) (s : ℝ) (u : Form d p) : Prop :=
  (∀ v, ContDiff ℝ ∞ (component u v)) ∧
  (∀ x ∈ Ω, (∀ v, -lap (component u v) x = (s : ℂ) * u x v) ∧
    (co = true → coclosedAt p u x)) ∧
  ∀ y ∈ frontier Ω, let N := normal Ω y
    lowerTrace p u y N w ∧
    match w with
    | .dirichlet => ∀ v, Tangential N v → u y v = 0
    | .neumann => ∀ v, exterior u y (Fin.cons N v) = 0

def diffChoose (n p : ℕ) : ℝ :=
  (Nat.choose n p : ℝ) - if p = 0 then 0 else (Nat.choose n (p-1) : ℝ)

def FormsB (Ω : Set (V d)) : Prop :=
  ∀ (p : ℕ), p ≤ d → ∀ w : Wall,
    PositiveLaw Ω (hodgeMode (p := p) Ω w false) (formPair Ω) 1
      (Nat.choose d p * a d) (w.sign * diffChoose (d-1) p * b d) ∧
    PositiveLaw Ω (hodgeMode (p := p) Ω w true) (formPair Ω) 1
      (Nat.choose (d-1) p * a d) (w.sign * diffChoose (d-2) p * b d)

abbrev Electrical := Fin 3 → Func 3

def electricMode (Ω : Set (V 3)) (s : ℝ) (u : Electrical) : Prop :=
  (∀ i, ContDiff ℝ ∞ (u i)) ∧
  (∀ x ∈ Ω, (∑ i, fderiv ℝ (u i) x (axis i)) = 0 ∧
    ∀ i, -lap (u i) x = (s : ℂ) * u i x) ∧
  ∀ y ∈ frontier Ω, ∃ z : ℂ, ∀ i, u i y = z * (normal Ω y i : ℂ)

def MaxwellB : Prop :=
  ∀ Ω : Set (V 3), Domain Ω → ∀ c : ℝ, 0 < c →
    PositiveLaw Ω (electricMode Ω) (fun u v => ∑ i, pair Ω (u i) (v i)) c
      (1 / (3 * Real.pi ^ 2 * c ^ 3)) 0

abbrev VectorField (d : ℕ) := Fin d → (Func d × (Fin d → Func d) × Func d)

def VectorField.entry (u : VectorField d) (i : Fin d) : Field d :=
  ⟨(u i).1, (u i).2.1, (u i).2.2⟩

def div (u : VectorField d) : Func d := fun x => ∑ i, (u.entry i).g i x

def velocityMass (Ω : Set (V d)) (u : VectorField d) : ℝ :=
  ∑ i, mass Ω (u.entry i).f

def strain (Ω : Set (V d)) (u : VectorField d) : ℝ :=
  ∑ i, ∑ j, mass Ω (fun x => ((u.entry i).g j x + (u.entry j).g i x) / 2)

def mixed (Ω : Set (V d)) (w : Wall) (u : VectorField d) : Prop :=
  (∀ i, H1 Ω (u.entry i)) ∧
  ∀ᵐ y ∂area Ω, match w with
    | .neumann => (∑ i, (normal Ω y i : ℂ) * (u.entry i).tr y) = 0
    | .dirichlet => ∃ z : ℂ, ∀ i, (u.entry i).tr y = z * (normal Ω y i : ℂ)

def speedFactor (j : ℕ) (c : ℝ) : ℝ := 1 / c ^ j

def ElasticB (Ω : Set (V d)) : Prop :=
  ∀ (w : Wall) (l μ : ℝ), 0 < μ → 0 < d * l + 2 * μ →
    let cs := Real.sqrt μ
    let cp := Real.sqrt (l + 2 * μ)
    Variational Ω (mixed Ω w) (velocityMass Ω)
      (fun u => 2 * μ * strain Ω u + l * mass Ω (div u)) 1
      (a d * (((d : ℝ) - 1) * speedFactor d cs + speedFactor d cp))
      (w.sign * b d * (((d : ℝ) - 3) * speedFactor (d-1) cs + speedFactor (d-1) cp))

abbrev Friction (d : ℕ) := V d → Matrix (Fin d) (Fin d) ℂ

def HermitianTangential (Ω : Set (V d)) (K : Friction d) : Prop :=
  (∀ i j, MemLp (fun y => K y i j) ⊤ (area Ω)) ∧
    ∀ᵐ y ∂area Ω, (K y).IsHermitian ∧
      ∀ i, (∑ j, K y i j * (normal Ω y j : ℂ)) = 0

def slipEnergy (Ω : Set (V d)) (μ : ℝ) (K : Friction d) (u : VectorField d) : ℝ :=
  2 * μ * strain Ω u +
    ∫ y, (∑ i, ∑ j, K y i j * (u.entry j).tr y * conj ((u.entry i).tr y)).re ∂area Ω

def StokesB (Ω : Set (V d)) : Prop :=
  ∀ μ : ℝ, 0 < μ → ∀ K, HermitianTangential Ω K →
    Variational Ω (fun u => mixed Ω .neumann u ∧ ∀ᵐ x ∂dx Ω, div u x = 0)
      (velocityMass Ω) (slipEnergy Ω μ K) 1
      (((d : ℝ) - 1) * a d * speedFactor d (Real.sqrt μ))
      (((d : ℝ) - 3) * b d * speedFactor (d-1) (Real.sqrt μ))

def TheoremB : Prop :=
  (∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
    ScalarB Ω ∧ HigherB Ω ∧ FormsB Ω ∧ ElasticB Ω ∧ StokesB Ω) ∧ MaxwellB

/-! ## Weighted near returns and the finite polynomial tests -/

def admissibleTimes (t : ℝ) : Set ℕ := {L | 2 ≤ L ∧ (L : ℝ) ≤ Real.log t}

def dynamicCost (Ω : Set (V d)) (β t : ℝ) (L : ℕ) : ℝ :=
  1 / (L : ℝ) + ∫ z, W Ω L (t ^ (-β)) z ∂liouville Ω

def normalized (d : ℕ) (R : ℝ → ℝ) (t : ℝ) : ℝ := |R t| / t ^ (d - 1)

def InfimumBound (d : ℕ) (R : ℝ → ℝ) (cost : ℝ → ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop,
    normalized d R t ≤ C * sInf (cost t '' admissibleTimes t)

def TheoremC : Prop :=
  ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
    (∀ L : ℕ, ∀ ε : ℝ, 0 < ε → Measurable (W Ω L ε)) ∧
    ∀ (w : Wall) (β : ℝ), 0 < β → β < 1 / 2 → Spectral Ω (w.D Ω) 0 fun S =>
      ∀ c, InfimumBound d (err Ω w S c) (dynamicCost Ω β)

namespace Jet

variable {k : ℕ}

def coord (x : V d) (i : ℕ) : ℝ := if h : i < d then x ⟨i,h⟩ else 0
def dropLast (x : V d) : V (d-1) := WithLp.toLp 2 (fun i => coord x i.val)
def last (x : V d) : ℝ := coord x (d-1)
def graph (ξ : V (d-1)) : V d :=
  WithLp.toLp 2 (fun i => if i.val = d-1 then 1 else coord ξ i.val)
def initial (ξ : V (d-1)) : V d :=
  (Real.sqrt (1 + ‖ξ‖ ^ 2))⁻¹ • graph (d := d) ξ

def partialAt (f : V k → ℝ) (x : V k) (j : ℕ) (I : Fin j → Fin k) : ℝ :=
  iteratedFDeriv ℝ j f x (fun i => axis (I i))

def bounded (f : V k → ℝ) (x : V k) (j : ℕ) (U : ℝ) : Prop :=
  ∀ h ≤ j, ∀ I, |partialAt f x h I| ≤ U

def poly (j : ℕ) (f : V k → ℝ) : Prop :=
  ∃ P : MvPolynomial (Fin k) ℝ, P.totalDegree ≤ j ∧
    ∀ x : V k, f x = MvPolynomial.eval (fun i => x i) P

def polyV (j : ℕ) (f : V k → V d) : Prop := ∀ i, poly j (fun x => f x i)

def same {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : ℕ) (f g : V k → F) : Prop :=
  f 0 = g 0 ∧ ∀ h ≤ j, iteratedFDeriv ℝ h f 0 = iteratedFDeriv ℝ h g 0

abbrev Lines (d : ℕ) := V (2 * (d - 1))

structure Trial (d : ℕ) where
  P : ℕ → Lines d → V d
  u : ℕ → Lines d → V d
  l : ℕ → Lines d → ℝ
  a : Lines d → V (d - 1)
  b : Lines d → V (d - 1)

def Trial.jump (T : Trial d) (i : ℕ) (s : Lines d) := T.u (i-1) s - T.u i s

/-- T_j(d,q) uses independent germs and cyclic indexing of the positions. -/
def feasible (d q j : ℕ) : Prop :=
  ∃ T : Trial d,
    polyV j T.a ∧ polyV j T.b ∧
    (∀ i ≤ q, polyV j (T.u i) ∧ same j (fun s => ⟪T.u i s, T.u i s⟫) (fun _ => 1)) ∧
    same j (T.u q) (T.u 0) ∧
    same j (fun s => dropLast (T.u 0 s)) (fun s => last (T.u 0 s) • T.a s) ∧
    same j (fun s => dropLast (T.P 1 s)) (fun s => T.b s + last (T.P 1 s) • T.a s) ∧
    last (T.u 0 0) ≠ 0 ∧
    Function.Bijective (fderiv ℝ (fun s => (T.a s, T.b s)) 0) ∧
    ∀ i ∈ Icc 1 q, polyV j (T.P i) ∧ poly j (T.l i) ∧
      same j (fun s => T.P (if i = q then 1 else i+1) s - T.P i s)
        (fun s => T.l i s • T.u i s) ∧
      (∀ k, same (j-1) (fun s => ⟪T.jump i s, fderiv ℝ (T.P i) s (axis k)⟫)
        (fun _ => 0)) ∧
      0 < T.l i 0 ∧ 0 < ‖T.jump i 0‖ ^ 2 ∧
      Module.finrank ℝ (LinearMap.range (fderiv ℝ (T.P i) 0).toLinearMap) = d - 1

def failures (d q : ℕ) : Set ℕ := {j | 1 ≤ j ∧ ¬ feasible d q j}

def index (d q : ℕ) : ℕ := sInf (failures d q)

/-- Box variables are ordered (x, ξ). A line direction fixes x_d. -/
abbrev Input (d : ℕ) := V (d + (d - 1))
def position (d : ℕ) (z : Input d) : V d :=
  WithLp.toLp 2 (fun i => coord z i.val)
def slope (d : ℕ) (z : Input d) : V (d - 1) :=
  WithLp.toLp 2 (fun i => coord z (d + i.val))

structure Branch (d : ℕ) where
  z : Input d
  r : ℕ → V d → ℝ
  P : ℕ → Input d → V d
  u : ℕ → Input d → V d
  l : ℕ → Input d → ℝ

def Branch.closing (T : Branch d) (q : ℕ) (z : Input d) : ℝ :=
  ⟪T.P 1 z - T.P q z, T.u q z⟫

def Branch.defect (T : Branch d) (q : ℕ) (z : Input d) : Phase d :=
  (T.u q z - T.u 0 z, T.P 1 z - T.P q z - T.closing q z • T.u q z)

/-- Represent each independent defining-function jet by its polynomial.
Local equalities on germs specify the implicit jets uniquely at transverse
incidence. They impose no first-contact or common-mirror condition. -/
def box (T : Branch d) (q n : ℕ) (U : ℝ) : Prop :=
  let z := T.z
  ‖position d z‖ ≤ U ∧ ‖slope d z‖ ≤ 2 * Real.sqrt d ∧
  (∀ᶠ w in 𝓝 z, T.u 0 w = initial (d := d) (slope d w)) ∧
  ∀ i ∈ Icc 1 q,
    let y := T.P i z
    let g := gradient (T.r i)
    let h := i - 1
    poly (n+2) (T.r i) ∧ bounded (T.r i) y (n+2) U ∧ ‖g y‖ = 1 ∧
    ‖y‖ ≤ U ∧ U⁻¹ ≤ T.l h z ∧ T.l h z ≤ U ∧
    U⁻¹ ≤ |⟪T.u h z, g y⟫| ∧
    ContDiffAt ℝ ∞ (T.l h) z ∧ ContDiffAt ℝ ∞ (T.P i) z ∧ ContDiffAt ℝ ∞ (T.u i) z ∧
    ∀ᶠ w in 𝓝 z, T.r i (T.P i w) = 0 ∧
      T.P i w = (if i = 1 then position d w else T.P h w) + T.l h w • T.u h w ∧
      T.u i w = T.u h w -
        (2 * ⟪T.u h w, g (T.P i w)⟫ / ‖g (T.P i w)‖ ^ 2) • g (T.P i w)

def outputs (T : Branch d) (q : ℕ) : Set (Input d → ℝ) :=
  {f | (∃ i < q, f = T.l i) ∨ f = T.closing q ∨
    (∃ i ∈ Icc 1 q, ∃ j, f = fun w => T.P i w j) ∨
    (∃ i ≤ q, ∃ j, f = fun w => T.u i w j) ∨
    (∃ j, f = fun w => (T.defect q w).1 j) ∨
    (∃ j, f = fun w => (T.defect q w).2 j)}

def grid (d n : ℕ) (v : Input d) : Prop :=
  v ≠ 0 ∧ coord v (d-1) = 0 ∧ ∀ i, ∃ j : ℕ, j ≤ n ∧ v i = j

def exponents (d q n : ℕ) : Set ℕ :=
  {A | 1 ≤ A ∧ ∀ U : ℝ, ((100 + d + q + n : ℕ) : ℝ) ≤ U →
    ∀ T : Branch d, box T q n U →
      (∀ f ∈ outputs T q, bounded f T.z (n+1) (U ^ A)) ∧
      (U⁻¹ ≤ T.closing q T.z → ∃ j ≤ n, ∃ v, grid d n v ∧ ∃ i : Fin d,
        let D := iteratedFDeriv ℝ j (T.defect q) T.z (fun _ => ‖v‖⁻¹ • v)
        (U ^ A)⁻¹ ≤ |D.1 i| ∨ (U ^ A)⁻¹ ≤ |D.2 i|)}

def power (d q : ℕ) : ℕ :=
  let n := index d q
  let A := sInf (exponents d q n)
  let k := 100 + d + q + n
  let D₁ := 10 * A + 10 * n + 100
  k * ((D₁ + 5) * (2*d - 1) + 25*q + 3*A + 10*n + 100)

def Terminates (d : ℕ) : Prop :=
  ∀ q : ℕ, 1 ≤ q → (failures d q).Nonempty ∧ (exponents d q (index d q)).Nonempty

end Jet

/-! ## Rate functions and Theorem D -/

def Majorants (Ω : Set (V d)) (M : ℕ → ℕ) : Prop :=
  Monotone M ∧ (∀ k, 2 ≤ M k) ∧
  ∃ ρ : ℝ, 0 < ρ ∧ ∀ x, |sd Ω x| ≤ ρ →
    ContDiffAt ℝ ∞ (sd Ω) x ∧ ∀ k, Jet.bounded (sd Ω) x k (M k)

def base (M : ℕ → ℕ) (n L : ℕ) : ℕ := L ^ 4 * M (n+2)

def complexityTerm (M : ℕ → ℕ) (n p L : ℕ) : ℝ :=
  (n : ℝ) * ((p : ℝ) + 3) * Real.log (base M n L)

def complexity (d : ℕ) (M : ℕ → ℕ) (L : ℕ) : ℝ :=
  sSup ((fun q => complexityTerm M (Jet.index d q) (Jet.power d q) L) '' Icc 1 L)

def choices (D : ℕ → ℝ) (β t : ℝ) : Set ℕ :=
  insert 1 {L | L ∈ admissibleTimes t ∧ D L ≤ β * Real.log t}

def saving (D : ℕ → ℝ) (β t : ℝ) : ℕ := sSup (choices D β t)

def psi (d : ℕ) (M : ℕ → ℕ) (β : ℝ) := saving (complexity d M) β

def threshold (d : ℕ) (M : ℕ → ℕ) (L : ℕ) : ℕ :=
  sSup ((fun q => base M (Jet.index d q) L ^
    (4 * Jet.index d q * (Jet.power d q + 3))) '' Icc 1 L)

def term (M : ℕ → ℕ) (n p : ℕ) (β t : ℝ) (L : ℕ) : ℝ :=
  (base M n L : ℝ) ^ p * t ^ (-β / (n : ℝ))

def sumCost (d : ℕ) (M : ℕ → ℕ) (β t : ℝ) (L : ℕ) : ℝ :=
  1 / (L : ℝ) + ∑ q ∈ Finset.Icc 1 L, term M (Jet.index d q) (Jet.power d q) β t L

def GeneralD (Ω : Set (V d)) : Prop :=
  ∀ (M : ℕ → ℕ), Majorants Ω M → ∀ β : ℝ, 0 < β → β < 1 / 2 →
    Tendsto (psi d M β) atTop atTop ∧
    ∀ w : Wall, Spectral Ω (w.D Ω) 0 fun S => ∀ c,
      InfimumBound d (err Ω w S c) (sumCost d M β) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop,
        |err Ω w S c t| ≤ C * t ^ (d-1) / (psi d M β t : ℝ)

def positiveCurvature (Ω : Set (V d)) : Prop :=
  ∀ y ∈ frontier Ω, ∀ v : V d, v ≠ 0 → ⟪v, normal Ω y⟫ = 0 → 0 < shape Ω y v

def kappa (Ω : Set (V d)) : ℕ := by
  classical
  exact if positiveCurvature Ω then 1 else 2

def tripleLog (t : ℝ) : ℝ := Real.log (Real.log (Real.log t))

def AnalyticD (Ω : Set (V d)) : Prop :=
  Convex ℝ Ω → (∀ y ∈ frontier Ω, AnalyticAt ℝ (sd Ω) y) →
    ∀ w : Wall, Spectral Ω (w.D Ω) 0 fun S => ∀ c,
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop,
        |err Ω w S c t| ≤ C * t ^ (d-1) * tripleLog t ^ (-1 / (kappa Ω : ℝ))

def TheoremD : Prop :=
  ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω → GeneralD Ω ∧ AnalyticD Ω

/-! ## Local kernels, boundary components and weights -/

def diagonal (S : Spectrum d) (c : Cut) (t : ℝ) (x : V d) : ℝ :=
  ∑ᶠ j : ℕ, if c = .closed then
    (if S.μ j ≤ t ^ 2 then ‖(S.φ j).f x‖ ^ 2 else 0)
  else (if S.μ j < t ^ 2 then ‖(S.φ j).f x‖ ^ 2 else 0)

def LocalLaw (S : Spectrum d) (c : Cut) (x : V d) : Prop :=
  (fun t => diagonal S c t x - a d * t ^ d) =o[atTop] (fun t : ℝ => t ^ (d-1))

def WeightedLaw (Ω D : Set (V d)) (S : Spectrum d) (c : Cut) (ψ : Func d) : Prop :=
  (fun t : ℝ => (∫ x, ψ x * (diagonal S c t x : ℂ) ∂dx Ω) -
    (a d : ℂ) * (t : ℂ) ^ d * (∫ x, ψ x ∂dx Ω) -
    (b d : ℂ) * (t : ℂ) ^ (d-1) *
      ((∫ y in frontier Ω \ D, ψ y ∂area Ω) - ∫ y in D, ψ y ∂area Ω))
      =o[atTop] (fun t : ℝ => t ^ (d-1))

def Partition (Ω D : Set (V d)) : Prop :=
  D ⊆ frontier Ω ∧ IsClosed D ∧ IsClosed (frontier Ω \ D)

def Loops (Ω : Set (V d)) : Prop :=
  liouville Ω {z | Returns Ω z false} = 0 ∧
    ∀ᵐ x ∂dx Ω, directions d {v | Returns Ω (x,v) false} = 0

def LocalE (Ω : Set (V d)) : Prop :=
  ∀ D, Partition Ω D → ∀ σ : V d → ℝ, ContDiff ℝ ∞ σ →
    Spectral Ω D σ fun S => ∀ c,
      (∀ᵐ x ∂dx Ω, LocalLaw S c x) ∧
      (∀ ψ, ContDiff ℝ ∞ ψ → WeightedLaw Ω D S c ψ)

def CenterE : Prop :=
  let U := ball (0 : V 3) 1
  Spectral U (frontier U) 0 fun S => ∀ c, ¬ LocalLaw S c 0

def TheoremE : Prop :=
  (∀ (d : ℕ) (Ω : Set (V d)), Domain Ω → Loops Ω ∧ LocalE Ω) ∧ CenterE

/-! ## Definitional checks for the five targets

These equalities check the binding of quantifiers and the interface to
the concrete definitions. They are deliberately distinct from A–E. -/

namespace Gate

theorem A : TheoremA =
    (∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
      (∃ E : Set (State d), E ⊆ Ω ×ˢ univ ∧ liouville Ω E = 0 ∧
        ∀ z : State d, z.1 ∈ Ω → z ∉ E → ∃ o, Regular Ω z o ∧
          ∀ I γ, Generalized Ω z I γ → ∀ s ∈ I, ∀ i : ℤ, o.t i ≤ s → s < o.t (i+1) →
            γ s = compress Ω (o.atFlight i s) (o.u i)) ∧
      liouville Ω {z | Returns Ω z true} = 0) := rfl

theorem B : TheoremB =
    ((∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
      ScalarB Ω ∧ HigherB Ω ∧ FormsB Ω ∧ ElasticB Ω ∧ StokesB Ω) ∧
      ∀ Ω : Set (V 3), Domain Ω → ∀ c : ℝ, 0 < c →
        PositiveLaw Ω (electricMode Ω) (fun u v => ∑ i, pair Ω (u i) (v i)) c
          (1 / (3 * Real.pi ^ 2 * c ^ 3)) 0) := rfl

theorem C : TheoremC =
    (∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
      (∀ L : ℕ, ∀ ε : ℝ, 0 < ε → Measurable (W Ω L ε)) ∧
      ∀ (w : Wall) (β : ℝ), 0 < β → β < 1 / 2 → Spectral Ω (w.D Ω) 0 fun S =>
        ∀ c, ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop,
          |err Ω w S c t| / t ^ (d-1) ≤ C *
            sInf ((fun L : ℕ => 1 / (L : ℝ) + ∫ z, W Ω L (t ^ (-β)) z ∂liouville Ω) ''
              {L : ℕ | 2 ≤ L ∧ (L : ℝ) ≤ Real.log t})) := rfl

theorem D : TheoremD =
    (∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
      (∀ M, Majorants Ω M → ∀ β : ℝ, 0 < β → β < 1/2 →
          Tendsto (saving (complexity d M) β) atTop atTop ∧
          ∀ w : Wall, Spectral Ω (w.D Ω) 0 fun S => ∀ c,
            InfimumBound d (err Ω w S c) (sumCost d M β) ∧
            ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop,
              |err Ω w S c t| ≤ C * t ^ (d-1) / (psi d M β t : ℝ)) ∧ AnalyticD Ω) := rfl

theorem E : TheoremE =
    ((∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
      (liouville Ω {z | Returns Ω z false} = 0 ∧
        ∀ᵐ x ∂dx Ω, directions d {v | Returns Ω (x,v) false} = 0) ∧ LocalE Ω) ∧
      Spectral (ball (0 : V 3) 1) (frontier (ball (0 : V 3) 1)) 0
        fun S => ∀ c, ¬ LocalLaw S c 0) := rfl

end Gate

namespace FullSpec

open scoped BigOperators

/-! ### Extended `Theorem C` primitives -/

/-- Weighted spectral remainder `R_A^ψ(t)` (`main.tex:284–288`). -/
def weightedRemainder {d : ℕ} (Ω D : Set (V d)) (S : Spectrum d) (c : Cut)
    (ψ : Func d) (t : ℝ) : ℂ :=
  (∫ x, ψ x * (diagonal S c t x : ℂ) ∂dx Ω) -
    (a d : ℂ) * (t : ℂ) ^ d * (∫ x, ψ x ∂dx Ω) -
    (b d : ℂ) * (t : ℂ) ^ (d - 1) *
      ((∫ y in frontier Ω \ D, ψ y ∂area Ω) - ∫ y in D, ψ y ∂area Ω)

/-- Dynamical return-cost infimum `𝓔_β(t)` (`main.tex:264–266`). -/
def dynamicInf {d : ℕ} (Ω : Set (V d)) (β t : ℝ) : ℝ :=
  sInf ((fun L : ℕ => 1 / (L : ℝ) + ∫ z, W Ω L (t ^ (-β)) z ∂liouville Ω) ''
    {L : ℕ | 2 ≤ L ∧ (L : ℝ) ≤ Real.log t})

/-- Exact positive-frequency mode counting function for Hodge and Maxwell systems. -/
def positiveCount {F : Type} (mode : ℝ → F → Prop) (ip : F → F → ℂ)
    (c : Cut) (speed t : ℝ) : ℝ :=
  ((sSup (modeDims mode ip c ((t / speed) ^ 2)) : ℕ) : ℝ)

/-- Exact variational counting function for mixed elasticity and Navier-slip Stokes. -/
def variationalCount {F : Type} [AddCommGroup F] [Module ℂ F]
    (P : F → Prop) (M Q : F → ℝ) (c : Cut) (m : ℕ) (t : ℝ) : ℝ :=
  ((sSup (dimensions P M Q c (t ^ (2 * m))) : ℕ) : ℝ)

/-- Finite-dimensional Schatten-1 trace norm `‖T‖_{S_1} = ∑_i √(λ_i(T^* T))` (pure `Mathlib`). -/
lemma specAdjointCompSymm {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    (T : H₁ →ₗ[ℂ] H₂) : (LinearMap.adjoint T ∘ₗ T).IsSymmetric := by
  intro x y
  simp only [LinearMap.comp_apply]
  rw [LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]

def specTraceNorm {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    (T : H₁ →ₗ[ℂ] H₂) : ℝ :=
  ∑ i : Fin (Module.finrank ℂ H₁),
    Real.sqrt ((specAdjointCompSymm T).eigenvalues rfl i)

def specProjector {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} [Fintype ι] (g : ι → H) : H →ₗ[ℂ] H :=
  ∑ i, (innerSL ℂ (g i)).toLinearMap.smulRight (g i)

lemma specFiniteBelow {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d}
    (hS : BasisFor Ω D σ S) (c : Cut) (r : ℝ) :
    {j : ℕ | c.test (S.μ j) (r ^ 2)}.Finite := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hS.2.2.2.eventually (eventually_gt_atTop (r ^ 2)))
  exact (Set.finite_lt_nat n₀).subset fun j hj => by
    by_contra hnot
    have hgt := hn₀ j (not_lt.mp hnot)
    cases c with
    | closed => exact not_lt_of_ge hj hgt
    | strict => exact not_lt_of_ge hgt.le hj

def specLowFinset {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d}
    (hS : BasisFor Ω D σ S) (c : Cut) (r : ℝ) : Finset ℕ :=
  (specFiniteBelow hS c r).toFinset

def specVec {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d}
    (hS : BasisFor Ω D σ S) (j : ℕ) : Lp ℂ 2 (dx Ω) :=
  (hS.1 j).1.1.1.toLp (S.φ j).f

def specLowVecs {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d}
    (hS : BasisFor Ω D σ S) (c : Cut) (r : ℝ) :
    ↥(specLowFinset hS c r) → Lp ℂ 2 (dx Ω) :=
  fun i => specVec hS i.val

def specJoint {d : ℕ} {Ω D : Set (V d)} {σ₀ σ₁ : V d → ℝ} {S₀ S₁ : Spectrum d}
    (hS₀ : BasisFor Ω D σ₀ S₀) (hS₁ : BasisFor Ω D σ₁ S₁) (c : Cut) (r : ℝ) :
    Submodule ℂ (Lp ℂ 2 (dx Ω)) :=
  Submodule.span ℂ (range (specLowVecs hS₀ c r) ∪ range (specLowVecs hS₁ c r))

instance finite_specJoint {d : ℕ} {Ω D : Set (V d)} {σ₀ σ₁ : V d → ℝ} {S₀ S₁ : Spectrum d}
    (hS₀ : BasisFor Ω D σ₀ S₀) (hS₁ : BasisFor Ω D σ₁ S₁) (c : Cut) (r : ℝ) :
    FiniteDimensional ℂ (specJoint hS₀ hS₁ c r) :=
  FiniteDimensional.span_of_finite _ ((finite_range _).union (finite_range _))

def specInside {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d}
    {hS : BasisFor Ω D σ S} {c : Cut} {r : ℝ} {K : Submodule ℂ (Lp ℂ 2 (dx Ω))}
    (hk : range (specLowVecs hS c r) ⊆ K) (i : ↥(specLowFinset hS c r)) : K :=
  ⟨specLowVecs hS c r i, hk (mem_range_self i)⟩

/-- Exact Schatten-1 norm `‖P_{D,σ₁}(r) - P_{D,σ₀}(r)‖_{S_1}` of the difference of sharp
`L²(Ω)` spectral projectors (`eq:nuclear`, `main.tex:301–303`). -/
def specTraceNormDiff {d : ℕ} {Ω D : Set (V d)} {σ₀ σ₁ : V d → ℝ} {S₀ S₁ : Spectrum d}
    (hS₀ : BasisFor Ω D σ₀ S₀) (hS₁ : BasisFor Ω D σ₁ S₁) (c : Cut) (r : ℝ) : ℝ :=
  let K := specJoint hS₀ hS₁ c r
  let h₀ : range (specLowVecs hS₀ c r) ⊆ K := fun _ h => Submodule.subset_span (Or.inl h)
  let h₁ : range (specLowVecs hS₁ c r) ⊆ K := fun _ h => Submodule.subset_span (Or.inr h)
  specTraceNorm (specProjector (specInside h₁) - specProjector (specInside h₀))

/-- Weighted scalar + bounded `L^∞` real Robin `Theorem C` (`main.tex:268–304`). -/
def WeightedRobinC : Prop :=
  ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
    ∀ D, Partition Ω D → ∀ σ : V d → ℝ, MemLp σ ⊤ (area Ω) →
      ∀ β : ℝ, 0 < β → β < 1 / 2 →
        Spectral Ω D σ fun S => ∀ (c : Cut) (ψ : Func d), ContDiff ℝ ∞ ψ →
          InfimumBound d (fun t => ‖weightedRemainder Ω D S c ψ t‖) (dynamicCost Ω β)

/-- Projector trace-norm difference `eq:nuclear` (`main.tex:301–303`) for bounded real Robin
perturbations `σ ∈ L^∞(∂Ω)` against the natural `σ = 0` realization. -/
def ProjectorTraceNormC : Prop :=
  ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
    ∀ D, Partition Ω D → ∀ σ : V d → ℝ, MemLp σ ⊤ (area Ω) →
      ∀ β : ℝ, 0 < β → β < 1 / 2 →
        ∀ {S₀ S₁ : Spectrum d} (hS₀ : BasisFor Ω D 0 S₀) (hS₁ : BasisFor Ω D σ S₁),
          ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop, ∀ c : Cut,
            specTraceNormDiff hS₀ hS₁ c r ≤ C * r ^ (d - 1) * dynamicInf Ω β r

/-- Quantitative `Theorem C` for full and co-closed Hodge Laplacians (`main.tex:304–307`). -/
def FormsC {d : ℕ} (Ω : Set (V d)) : Prop :=
  ∀ (β : ℝ), 0 < β → β < 1 / 2 → ∀ (p : ℕ), p ≤ d → ∀ (w : Wall) (c : Cut),
    ((∀ E, BddAbove (modeDims (hodgeMode (p := p) Ω w false) (formPair Ω) c E)) ∧
      InfimumBound d (remainder Ω (positiveCount (hodgeMode (p := p) Ω w false) (formPair Ω) c 1)
        (Nat.choose d p * a d) (w.sign * diffChoose (d - 1) p * b d)) (dynamicCost Ω β)) ∧
    ((∀ E, BddAbove (modeDims (hodgeMode (p := p) Ω w true) (formPair Ω) c E)) ∧
      InfimumBound d (remainder Ω (positiveCount (hodgeMode (p := p) Ω w true) (formPair Ω) c 1)
        (Nat.choose (d - 1) p * a d) (w.sign * diffChoose (d - 2) p * b d)) (dynamicCost Ω β))

/-- Quantitative `Theorem C` for 3D positive-frequency electric Maxwell (`main.tex:305`). -/
def MaxwellC : Prop :=
  ∀ (Ω : Set (V 3)), Domain Ω → ∀ (β : ℝ), 0 < β → β < 1 / 2 → ∀ (s : ℝ), 0 < s → ∀ (c : Cut),
    (∀ E, BddAbove (modeDims (electricMode Ω) (fun u v => ∑ i, pair Ω (u i) (v i)) c E)) ∧
    InfimumBound 3 (remainder Ω
      (positiveCount (electricMode Ω) (fun u v => ∑ i, pair Ω (u i) (v i)) c s)
      (1 / (3 * Real.pi ^ 2 * s ^ 3)) 0) (dynamicCost Ω β)

/-- Quantitative `Theorem C` for mixed isotropic Lamé elasticity (`main.tex:305`). -/
def ElasticC {d : ℕ} (Ω : Set (V d)) : Prop :=
  ∀ (β : ℝ), 0 < β → β < 1 / 2 → ∀ (w : Wall) (l μ : ℝ), 0 < μ → 0 < d * l + 2 * μ →
    let cs := Real.sqrt μ
    let cp := Real.sqrt (l + 2 * μ)
    ∀ (c : Cut),
      (∀ E, BddAbove (dimensions (mixed Ω w) (velocityMass Ω)
        (fun u => 2 * μ * strain Ω u + l * mass Ω (div u)) c E)) ∧
      InfimumBound d (remainder Ω
        (variationalCount (mixed Ω w) (velocityMass Ω)
          (fun u => 2 * μ * strain Ω u + l * mass Ω (div u)) c 1)
        (a d * (((d : ℝ) - 1) * speedFactor d cs + speedFactor d cp))
        (w.sign * b d * (((d : ℝ) - 3) * speedFactor (d - 1) cs + speedFactor (d - 1) cp)))
        (dynamicCost Ω β)

/-- Quantitative `Theorem C` for Navier-slip Stokes (`main.tex:305`). -/
def StokesC {d : ℕ} (Ω : Set (V d)) : Prop :=
  ∀ (β : ℝ), 0 < β → β < 1 / 2 → ∀ (μ : ℝ), 0 < μ → ∀ (K : Friction d),
    HermitianTangential Ω K → ∀ (c : Cut),
      (∀ E, BddAbove (dimensions (fun u => mixed Ω .neumann u ∧ ∀ᵐ x ∂dx Ω, div u x = 0)
        (velocityMass Ω) (slipEnergy Ω μ K) c E)) ∧
      InfimumBound d (remainder Ω
        (variationalCount (fun u => mixed Ω .neumann u ∧ ∀ᵐ x ∂dx Ω, div u x = 0)
          (velocityMass Ω) (slipEnergy Ω μ K) c 1)
        (((d : ℝ) - 1) * a d * speedFactor d (Real.sqrt μ))
        (((d : ℝ) - 3) * b d * speedFactor (d - 1) (Real.sqrt μ)))
        (dynamicCost Ω β)

/-- System dynamical remainders: Hodge, Maxwell, mixed elasticity, and slip Stokes. -/
def SystemsC : Prop :=
  (∀ (d : ℕ) (Ω : Set (V d)), Domain Ω → FormsC Ω ∧ ElasticC Ω ∧ StokesC Ω) ∧ MaxwellC

/-- Smooth orthogonal boundary projection `P(y)` on `r₀` components on `∂Ω` (`main.tex:268–275`). -/
structure MatrixProjection {d : ℕ} (Ω : Set (V d)) (r₀ : ℕ) where
  P : V d → Matrix (Fin r₀) (Fin r₀) ℂ
  smooth : ∀ a b : Fin r₀, ContDiff ℝ ∞ (fun y => P y a b)
  hermitian : ∀ y ∈ frontier Ω, (P y).IsHermitian
  idem : ∀ y ∈ frontier Ω, P y * P y = P y

/-- `r₀`-component vector spectral system on `Ω` (`main.tex:280–289`). -/
structure MatrixSpec {d : ℕ} (Ω : Set (V d)) (r₀ : ℕ) where
  μ : ℕ → ℝ
  φ : ℕ → Fin r₀ → Func d
  smooth : ∀ j a, ContDiff ℝ ∞ (φ j a)
  orthonormal : ∀ i j, (∑ a : Fin r₀, pair Ω (φ i a) (φ j a)) = if i = j then 1 else 0
  tendsto_top : Tendsto μ atTop atTop

/-- Pure-`Mathlib` Hilbert-space spectral decomposition for boundary-form perturbations. -/
structure FormDecomp {H X : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    (J : H →L[ℂ] X) (A : H →L[ℂ] H) (s : ℕ → ℝ) (u : ℕ → H) : Prop where
  orth : Orthonormal ℂ (fun i => J (u i))
  total : ∀ x, (∀ i, inner ℂ (J (u i)) x = 0) → x = 0
  eigen : ∀ i v, inner ℂ v (A (u i)) = (s i : ℂ) * inner ℂ (J v) (J (u i))

/-- Pure-`Mathlib` unit-window boundary-mass bound for abstract boundary perturbations. -/
def UnitBandMass {H Y : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (d : ℕ) (s : ℕ → ℝ) (Q : H →L[ℂ] Y) (u : ℕ → H) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ∀ I : Finset ℕ,
    (∀ i ∈ I, ⌊Real.sqrt (s i)⌋₊ = n) → (∑ i ∈ I, ‖Q (u i)‖ ^ 2) ≤ M * (1 + (n : ℝ)) ^ (d - 1)

/-- Pure-`Mathlib` rank-`r₀` matrix boundary perturbation data (`main.tex:299–303`). -/
structure MatrixFormPerturb {d r₀ : ℕ} (Ω : Set (V d))
    (_M : MatrixProjection Ω r₀) (S₀ S₁ : MatrixSpec Ω r₀) where
  H : Type
  X : Type
  Y : Type
  [instH1 : NormedAddCommGroup H]
  [instH2 : InnerProductSpace ℂ H]
  [instX1 : NormedAddCommGroup X]
  [instX2 : InnerProductSpace ℂ X]
  [instX3 : CompleteSpace X]
  [instY1 : NormedAddCommGroup Y]
  [instY2 : InnerProductSpace ℂ Y]
  [instY3 : CompleteSpace Y]
  J : H →L[ℂ] X
  Q : H →L[ℂ] Y
  A : H →L[ℂ] H
  u₀ : ℕ → H
  u₁ : ℕ → H
  C_tr : ℝ
  N_op : ℝ
  a_sh : ℝ
  hCtr : 0 ≤ C_tr
  hNop : 0 ≤ N_op
  hDecomp0 : FormDecomp J (ContinuousLinearMap.id ℂ H) (fun i => S₀.μ i + 1) u₀
  hDecomp1 : FormDecomp J A (fun i => S₁.μ i + a_sh) u₁
  hA_pos : ∀ x : H, 0 ≤ (inner ℂ x (A x)).re
  hA_symm : ∀ x y : H, inner ℂ (A x) y = inner ℂ x (A y)
  htr : ∀ x : H, ‖Q x‖ ^ 2 ≤ C_tr * ‖x‖ * ‖J x‖
  hen : ∀ x : H, ‖J x‖ = 1 → |(inner ℂ x (A x)).re - ‖x‖ ^ 2 - (a_sh - 1)| ≤ N_op * ‖Q x‖ ^ 2
  hUnit : UnitBandMass d S₀.μ Q u₀

/-- Abstract rank-`r₀` count transfer (`main.tex:293–304`). -/
def MatrixPerturbC : Prop :=
  ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω → ∀ (r₀ : ℕ) (M : MatrixProjection Ω r₀)
    (S₀ S₁ : MatrixSpec Ω r₀) (_hP : MatrixFormPerturb Ω M S₀ S₁) (A₀ A₁ : ℝ),
    (∀ β' : ℝ, 0 < β' → β' < 1 / 2 →
      InfimumBound d (remainder Ω (count S₀.μ .closed 1) A₀ A₁) (dynamicCost Ω β')) →
    ∀ β : ℝ, 0 < β → β < 1 / 2 → ∀ c : Cut,
      InfimumBound d (remainder Ω (count S₁.μ c 1) A₀ A₁) (dynamicCost Ω β)

/-! ### Extended `Theorem D` primitives -/

/-- Sharp default smooth jet index `max 1 (N - 1)` (`main.tex:330–336`), with `sharpIndex d 2 = 1`. -/
def sharpIndex (d q : ℕ) : ℕ := max 1 (Jet.index d q - 1)

def powerOf (d q n : ℕ) : ℕ :=
  let A := sInf (Jet.exponents d q n)
  let k := 100 + d + q + n
  let D₁ := 10 * A + 10 * n + 100
  k * ((D₁ + 5) * (2 * d - 1) + 25 * q + 3 * A + 10 * n + 100)

def sharpPower (d q : ℕ) : ℕ := powerOf d q (sharpIndex d q)

def sharpComplexity (d : ℕ) (M : ℕ → ℕ) (L : ℕ) : ℝ :=
  sSup ((fun q => complexityTerm M (sharpIndex d q) (sharpPower d q) L) '' Icc 1 L)

def sharpPsi (d : ℕ) (M : ℕ → ℕ) (β : ℝ) : ℝ → ℕ :=
  saving (sharpComplexity d M) β

def sharpSumCost (d : ℕ) (M : ℕ → ℕ) (β t : ℝ) (L : ℕ) : ℝ :=
  1 / (L : ℝ) + ∑ q ∈ Finset.Icc 1 L, term M (sharpIndex d q) (sharpPower d q) β t L

def doubleLog (t : ℝ) : ℝ := Real.log (Real.log t)

/-- Polynomial-wall hypothesis (`main.tex:366–379`): `∂Ω` is contained in the zero set of a
nonzero real polynomial `G ∈ ℝ[x₁, ..., x_d]`. -/
def AlgebraicWall {d : ℕ} (Ω : Set (V d)) : Prop :=
  ∃ G : MvPolynomial (Fin d) ℝ, G ≠ 0 ∧
    ∀ y ∈ frontier Ω, MvPolynomial.eval (fun i => y i) G = 0

def SmoothSharpRate {d : ℕ} (_Ω : Set (V d)) (M : ℕ → ℕ) (β : ℝ) (R : ℝ → ℝ) : Prop :=
  InfimumBound d R (sharpSumCost d M β) ∧
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop, |R t| ≤ C * t ^ (d - 1) / (sharpPsi d M β t : ℝ)

def SmoothAltRate {d : ℕ} (_Ω : Set (V d)) (M : ℕ → ℕ) (β : ℝ) (R : ℝ → ℝ) : Prop :=
  InfimumBound d R (sumCost d M β) ∧
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop, |R t| ≤ C * t ^ (d - 1) / (psi d M β t : ℝ)

def SharpAnalyticRate {d : ℕ} (_Ω : Set (V d)) (R : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop, |R t| ≤ C * t ^ (d - 1) * tripleLog t ^ (-1 : ℝ)

def DoubleLogRate {d : ℕ} (_Ω : Set (V d)) (R : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop, |R t| ≤ C * t ^ (d - 1) / doubleLog t

/-- Named `Theorem C` remainder family on `Ω`: pure scalar D/N, weighted scalar+Robin
(`σ ∈ L^∞`, smooth `ψ`), Hodge (full & co-closed), mixed elasticity, and Navier-slip Stokes. -/
def ForAllCRemainders {d : ℕ} (Ω : Set (V d)) (P : (ℝ → ℝ) → Prop) : Prop :=
  (∀ w : Wall, Spectral Ω (w.D Ω) 0 fun S => ∀ c, P (err Ω w S c)) ∧
  (∀ D, Partition Ω D → ∀ σ : V d → ℝ, MemLp σ ⊤ (area Ω) →
    Spectral Ω D σ fun S => ∀ (c : Cut) (ψ : Func d), ContDiff ℝ ∞ ψ →
      P (fun t => ‖weightedRemainder Ω D S c ψ t‖)) ∧
  (∀ (p : ℕ), p ≤ d → ∀ (w : Wall) (c : Cut),
    P (remainder Ω (positiveCount (hodgeMode (p := p) Ω w false) (formPair Ω) c 1)
      (Nat.choose d p * a d) (w.sign * diffChoose (d - 1) p * b d)) ∧
    P (remainder Ω (positiveCount (hodgeMode (p := p) Ω w true) (formPair Ω) c 1)
      (Nat.choose (d - 1) p * a d) (w.sign * diffChoose (d - 2) p * b d))) ∧
  (∀ (w : Wall) (l μ : ℝ), 0 < μ → 0 < (d : ℝ) * l + 2 * μ → ∀ (c : Cut),
    let cs := Real.sqrt μ
    let cp := Real.sqrt (l + 2 * μ)
    P (remainder Ω
      (variationalCount (mixed Ω w) (velocityMass Ω)
        (fun u => 2 * μ * strain Ω u + l * mass Ω (div u)) c 1)
      (a d * (((d : ℝ) - 1) * speedFactor d cs + speedFactor d cp))
      (w.sign * b d * (((d : ℝ) - 3) * speedFactor (d - 1) cs + speedFactor (d - 1) cp)))) ∧
  (∀ (μ : ℝ), 0 < μ → ∀ (K : Friction d), HermitianTangential Ω K → ∀ (c : Cut),
    P (remainder Ω
      (variationalCount (fun u => mixed Ω .neumann u ∧ ∀ᵐ x ∂dx Ω, div u x = 0)
        (velocityMass Ω) (slipEnergy Ω μ K) c 1)
      (((d : ℝ) - 1) * a d * speedFactor d (Real.sqrt μ))
      (((d : ℝ) - 3) * b d * speedFactor (d - 1) (Real.sqrt μ)))) ∧
  (∀ D, Partition Ω D → ∀ σ : V d → ℝ, MemLp σ ⊤ (area Ω) →
    ∀ {S R : Spectrum d} (base : BasisFor Ω D 0 S) (perturbed : BasisFor Ω D σ R) (cut : Cut),
      P (specTraceNormDiff base perturbed cut)) ∧
  (∀ rank (projection : MatrixProjection Ω rank) (base perturbed : MatrixSpec Ω rank),
    MatrixFormPerturb Ω projection base perturbed → ∀ bulk face : ℝ,
    (∀ β : ℝ, 0 < β → β < 1 / 2 →
      InfimumBound d (remainder Ω (count base.μ .closed 1) bulk face) (dynamicCost Ω β)) →
    ∀ cut, P (remainder Ω (count perturbed.μ cut 1) bulk face)) ∧
  (∀ err : ℝ → ℝ, (∀ β : ℝ, 0 < β → β < 1 / 2 → InfimumBound d err (dynamicCost Ω β)) → P err)

def SharpGeneralD {d : ℕ} (Ω : Set (V d)) : Prop :=
  sharpIndex d 2 = 1 ∧
  ∀ M, Majorants Ω M → ∀ β : ℝ, 0 < β → β < 1 / 2 →
    Tendsto (sharpPsi d M β) atTop atTop ∧
    ForAllCRemainders Ω (SmoothSharpRate Ω M β)

def AltGeneralD {d : ℕ} (Ω : Set (V d)) : Prop :=
  ∀ M, Majorants Ω M → ∀ β : ℝ, 0 < β → β < 1 / 2 →
    Tendsto (saving (complexity d M) β) atTop atTop ∧
    ForAllCRemainders Ω (SmoothAltRate Ω M β)

def SharpAnalyticD {d : ℕ} (Ω : Set (V d)) : Prop :=
  Convex ℝ Ω → (∀ y ∈ frontier Ω, AnalyticAt ℝ (sd Ω) y) →
    ForAllCRemainders Ω (SharpAnalyticRate Ω)

def ConvexAlgebraicD {d : ℕ} (Ω : Set (V d)) : Prop :=
  Convex ℝ Ω → (∀ y ∈ frontier Ω, AnalyticAt ℝ (sd Ω) y) → AlgebraicWall Ω →
    ForAllCRemainders Ω (DoubleLogRate Ω)

def GeneralAlgebraicD {d : ℕ} (Ω : Set (V d)) : Prop :=
  AlgebraicWall Ω → ForAllCRemainders Ω (DoubleLogRate Ω)

def MaxwellD : Prop :=
  ∀ Ω : Set (V 3), Domain Ω → ∀ (c_s : ℝ), 0 < c_s → ∀ (c : Cut),
    let R_max := remainder Ω
      (positiveCount (electricMode Ω) (fun u v => ∑ i, pair Ω (u i) (v i)) c c_s)
      (1 / (3 * Real.pi ^ 2 * c_s ^ 3)) 0
    (∀ M, Majorants Ω M → ∀ β : ℝ, 0 < β → β < 1 / 2 →
      SmoothSharpRate Ω M β R_max ∧ SmoothAltRate Ω M β R_max) ∧
    (Convex ℝ Ω → (∀ y ∈ frontier Ω, AnalyticAt ℝ (sd Ω) y) → SharpAnalyticRate Ω R_max) ∧
    (Convex ℝ Ω → (∀ y ∈ frontier Ω, AnalyticAt ℝ (sd Ω) y) → AlgebraicWall Ω →
      DoubleLogRate Ω R_max) ∧
    (AlgebraicWall Ω → DoubleLogRate Ω R_max)

/-! ### Extended `Theorem E` primitives -/

/-- Qualifying interior point `x ∈ Ω` (`main.tex:448–451`): directions with non-regular orbits
or positive-time spatial loops have spherical measure zero. -/
def QualifyingPoint {d : ℕ} (Ω : Set (V d)) (x : V d) : Prop :=
  x ∈ Ω ∧
  directions d {v : Dir d | ¬ ∃ o, Regular Ω (x, v) o} = 0 ∧
  directions d {v : Dir d | Returns Ω (x, v) false} = 0

/-- Joint local Weyl limit as `(t → ∞, y → x)` (`main.tex:448–451`). -/
def JointLocalLimit {d : ℕ} (S : Spectrum d) (c : Cut) (x : V d) : Prop :=
  Tendsto (fun p : ℝ × V d => |diagonal S c p.1 p.2 - a d * p.1 ^ d| / p.1 ^ (d - 1))
    (atTop ×ˢ 𝓝 x) (𝓝 0)

/-- Extended nonnegative double-log maximal function `M_A(x)` (`eq:rms`, `main.tex:456–466`). -/
def maximal {d : ℕ} (S : Spectrum d) (c : Cut) (x : V d) : ℝ≥0∞ :=
  ⨆ t : Ici (Real.exp (Real.exp 1)), ENNReal.ofReal
    (doubleLog t / (t.val ^ (d - 1)) * |diagonal S c t x - a d * t.val ^ d|)

def MaximalL2 {d : ℕ} (S : Spectrum d) (c : Cut) (K : Set (V d)) : Prop :=
  (∀ᵐ x ∂dx K, maximal S c x ≠ ⊤) ∧ MemLp (fun x => (maximal S c x).toReal) 2 (dx K)

def JointLocalE {d : ℕ} (Ω : Set (V d)) : Prop :=
  ∀ D, Partition Ω D → ∀ σ : V d → ℝ, ContDiff ℝ ∞ σ →
    Spectral Ω D σ fun S => ∀ (c : Cut) (x : V d), QualifyingPoint Ω x → JointLocalLimit S c x

def WeightedRatesE {d : ℕ} (Ω : Set (V d)) : Prop :=
  ∀ D, Partition Ω D → ∀ σ : V d → ℝ, ContDiff ℝ ∞ σ →
    Spectral Ω D σ fun S => ∀ (c : Cut) (ψ : Func d), ContDiff ℝ ∞ ψ →
      let Rw : ℝ → ℝ := fun t => ‖weightedRemainder Ω D S c ψ t‖
      (∀ β : ℝ, 0 < β → β < 1 / 2 → InfimumBound d Rw (dynamicCost Ω β)) ∧
      (∀ M, Majorants Ω M → ∀ β : ℝ, 0 < β → β < 1 / 2 →
        SmoothSharpRate Ω M β Rw ∧ SmoothAltRate Ω M β Rw) ∧
      (Convex ℝ Ω → (∀ y ∈ frontier Ω, AnalyticAt ℝ (sd Ω) y) → SharpAnalyticRate Ω Rw) ∧
      (AlgebraicWall Ω → DoubleLogRate Ω Rw)

def AlgebraicMaximalE {d : ℕ} (Ω : Set (V d)) : Prop :=
  AlgebraicWall Ω → ∀ D, Partition Ω D → ∀ σ : V d → ℝ, ContDiff ℝ ∞ σ →
    Spectral Ω D σ fun S => ∀ c : Cut,
      (∀ K : Set (V d), IsCompact K → K ⊆ Ω → MaximalL2 S c K) ∧
      (∀ᵐ x ∂dx Ω, maximal S c x ≠ ⊤ ∧ LocalLaw S c x) ∧
      (∀ᵐ x ∂dx Ω, ∃ C : ℝ, 0 < C ∧ ∀ t ≥ Real.exp (Real.exp 1),
        |diagonal S c t x - a d * t ^ d| ≤ C * t ^ (d - 1) / doubleLog t)

end FullSpec

/-- **Extended `Theorem C` (`P1-1`, `main.tex:243–308`)**. -/
def FullTheoremC : Prop :=
  TheoremC ∧ FullSpec.WeightedRobinC ∧ FullSpec.ProjectorTraceNormC ∧
    FullSpec.MatrixPerturbC ∧ FullSpec.SystemsC

/-- **Extended `Theorem D` (`P1-2`, `main.tex:329–395`)**. -/
def FullTheoremD : Prop :=
  (∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
    FullSpec.SharpGeneralD Ω ∧ FullSpec.AltGeneralD Ω ∧ FullSpec.SharpAnalyticD Ω ∧
      FullSpec.ConvexAlgebraicD Ω ∧ FullSpec.GeneralAlgebraicD Ω) ∧
  FullSpec.MaxwellD

/-- **Extended `Theorem E` (`P1-3`, `main.tex:431–470`)**. -/
def FullTheoremE : Prop :=
  (∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
    Loops Ω ∧ LocalE Ω ∧ FullSpec.JointLocalE Ω ∧ FullSpec.WeightedRatesE Ω ∧
      FullSpec.AlgebraicMaximalE Ω) ∧
  CenterE

namespace Gate

theorem higherOrder {d : ℕ} (Ω : Set (V d)) : HigherB Ω =
    ((∀ m : ℕ, 1 ≤ m → Variational Ω (clamped Ω m) (mass Ω) (energy Ω m) m
      (a d) (clampCoeff m d)) ∧
    ∀ α : ℝ, -1 / ((d : ℝ) - 1) < α → α < 1 →
      Variational Ω (fun u => ContDiff ℝ ∞ u ∧ ∀ y ∈ frontier Ω, u y = 0)
        (mass Ω) (plateEnergy Ω α) 2 (a d) (-b d) ∧
      Variational Ω (fun u => ContDiff ℝ ∞ u ∧ ∀ y ∈ frontier Ω,
        fderiv ℝ u y (normal Ω y) = 0) (mass Ω) (plateEnergy Ω α) 2 (a d) (b d) ∧
      Variational Ω (fun u => ContDiff ℝ ∞ u) (mass Ω) (plateEnergy Ω α) 2
        (a d) (freeCoeff d α)) := rfl

theorem joint {d : ℕ} (Ω : Set (V d)) : FullSpec.JointLocalE Ω =
    (∀ D, Partition Ω D → ∀ σ : V d → ℝ, ContDiff ℝ ∞ σ →
      Spectral Ω D σ fun S => ∀ (c : Cut) (x : V d), x ∈ Ω ∧
        directions d {v : Dir d | ¬ ∃ o, Regular Ω (x,v) o} = 0 ∧
        directions d {v : Dir d | Returns Ω (x,v) false} = 0 →
        Tendsto (fun p : ℝ × V d => |diagonal S c p.1 p.2 - a d * p.1 ^ d| / p.1 ^ (d-1))
          (atTop ×ˢ 𝓝 x) (𝓝 0)) := rfl

open FullSpec in
theorem hodge {d : ℕ} (Ω : Set (V d)) : FormsC Ω =
    (∀ β : ℝ, 0 < β → β < 1 / 2 → ∀ degree ≤ d, ∀ wall cut,
      ((∀ energy, BddAbove (modeDims (hodgeMode (p := degree) Ω wall false) (formPair Ω) cut energy)) ∧
        InfimumBound d (remainder Ω
          (fun t => ((sSup (modeDims (hodgeMode (p := degree) Ω wall false) (formPair Ω) cut
            ((t / 1) ^ 2)) : ℕ) : ℝ))
          (Nat.choose d degree * a d) (wall.sign * diffChoose (d - 1) degree * b d)) (dynamicCost Ω β)) ∧
      ((∀ energy, BddAbove (modeDims (hodgeMode (p := degree) Ω wall true) (formPair Ω) cut energy)) ∧
        InfimumBound d (remainder Ω
          (fun t => ((sSup (modeDims (hodgeMode (p := degree) Ω wall true) (formPair Ω) cut
            ((t / 1) ^ 2)) : ℕ) : ℝ))
          (Nat.choose (d - 1) degree * a d) (wall.sign * diffChoose (d - 2) degree * b d))
          (dynamicCost Ω β))) := rfl

open FullSpec in
theorem matrixTransfer : MatrixPerturbC =
    (∀ (d : ℕ) (Ω : Set (V d)), Domain Ω → ∀ rank (projection : MatrixProjection Ω rank)
      (base perturbed : MatrixSpec Ω rank), MatrixFormPerturb Ω projection base perturbed →
      ∀ bulk face : ℝ, (∀ β : ℝ, 0 < β → β < 1 / 2 →
        InfimumBound d (remainder Ω (count base.μ .closed 1) bulk face) (dynamicCost Ω β)) →
      ∀ β : ℝ, 0 < β → β < 1 / 2 → ∀ cut,
        InfimumBound d (remainder Ω (count perturbed.μ cut 1) bulk face) (dynamicCost Ω β)) := rfl

open FullSpec in
theorem weightedRates {d : ℕ} (Ω : Set (V d)) : WeightedRatesE Ω =
    (∀ D, Partition Ω D → ∀ σ, ContDiff ℝ ∞ σ → Spectral Ω D σ fun spectrum =>
      ∀ cut ψ, ContDiff ℝ ∞ ψ →
        let error := fun t => ‖weightedRemainder Ω D spectrum cut ψ t‖
        (∀ β : ℝ, 0 < β → β < 1 / 2 → InfimumBound d error (dynamicCost Ω β)) ∧
        (∀ majorant, Majorants Ω majorant → ∀ β : ℝ, 0 < β → β < 1 / 2 →
          SmoothSharpRate Ω majorant β error ∧ SmoothAltRate Ω majorant β error) ∧
        (Convex ℝ Ω → (∀ pos ∈ frontier Ω, AnalyticAt ℝ (sd Ω) pos) → SharpAnalyticRate Ω error) ∧
        (AlgebraicWall Ω → DoubleLogRate Ω error)) := rfl

theorem FullC : FullTheoremC =
    (TheoremC ∧ FullSpec.WeightedRobinC ∧ FullSpec.ProjectorTraceNormC ∧
      FullSpec.MatrixPerturbC ∧ FullSpec.SystemsC) := rfl

theorem FullD : FullTheoremD =
    ((∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
      FullSpec.SharpGeneralD Ω ∧ FullSpec.AltGeneralD Ω ∧ FullSpec.SharpAnalyticD Ω ∧
        FullSpec.ConvexAlgebraicD Ω ∧ FullSpec.GeneralAlgebraicD Ω) ∧
      FullSpec.MaxwellD) := rfl

theorem FullE : FullTheoremE =
    ((∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
      Loops Ω ∧ LocalE Ω ∧ FullSpec.JointLocalE Ω ∧ FullSpec.WeightedRatesE Ω ∧
        FullSpec.AlgebraicMaximalE Ω) ∧
      CenterE) := rfl

end Gate

end Weyl
