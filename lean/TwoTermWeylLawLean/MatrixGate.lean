module
public import TwoTermWeylLawLean.SpecGate

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology Classical

namespace Weyl.VectorWall
open FullSpec

variable {d rank : ℕ} {Ω : Set (V d)}

abbrev Bulk (Ω : Set (V d)) (rank : ℕ) := PiLp 2 (fun _ : Fin rank => Lp ℂ 2 (dx Ω))
abbrev Surface (Ω : Set (V d)) (rank : ℕ) := PiLp 2 (fun _ : Fin rank => Lp ℂ 2 (area Ω))
abbrev Term (Ω : Set (V d)) (rank : ℕ) := Surface Ω rank →L[ℂ] Surface Ω rank
abbrev Section (d rank : ℕ) := Fin rank → Field d

def Allowed (projection : MatrixProjection Ω rank) (field : Section d rank) : Prop :=
  (∀ slot, H1 Ω (field slot)) ∧
  ∀ᵐ pos ∂area Ω, (projection.P pos).mulVec (fun slot => (field slot).tr pos) = 0

def boundary {projection : MatrixProjection Ω rank} {field : Section d rank}
    (valid : Allowed projection field) : Surface Ω rank :=
  WithLp.toLp 2 fun slot => (valid.1 slot).2.1.toLp (field slot).tr

def observation (Ω : Set (V d)) (ψ : Func d) (field : Section d rank) : ℂ :=
  ∫ pos, ψ pos * ((∑ slot, ‖(field slot).f pos‖ ^ 2 : ℝ) : ℂ) ∂dx Ω

structure Frame (Ω : Set (V d)) (rank : ℕ) where
  μ : ℕ → ℝ
  field : ℕ → Section d rank
  vector : ℕ → Bulk Ω rank
  represents : ∀ index slot, ⇑(vector index slot) =ᵐ[dx Ω] (field index slot).f
  orth : Orthonormal ℂ vector
  complete : Dense (Submodule.span ℂ (range vector) : Set (Bulk Ω rank))
  discrete : Tendsto μ atTop atTop
  bounded : ∀ ψ : Func d, Continuous ψ → ∀ bound : ℝ, 0 ≤ bound → (∀ pos ∈ Ω, ‖ψ pos‖ ≤ bound) →
    ∀ index, ‖observation Ω ψ (field index)‖ ≤ bound

def Realizes (projection : MatrixProjection Ω rank) (operator : Term Ω rank)
    (frame : Frame Ω rank) : Prop :=
  ∀ index, ∃ valid : Allowed projection (frame.field index),
    (∀ slot, ContDiffOn ℝ ∞ (frame.field index slot).f Ω) ∧
    ∀ test, ∀ admissible : Allowed projection test,
      (∑ slot, ∑ coord, pair Ω ((frame.field index slot).g coord) ((test slot).g coord)) +
        inner ℂ (boundary admissible) (operator (boundary valid)) =
      (frame.μ index : ℂ) * ∑ slot, pair Ω (frame.field index slot).f (test slot).f

def Frame.low (frame : Frame Ω rank) (cut : Cut) (t : ℝ) : Finset ℕ :=
  Set.Finite.toFinset (s := {index | cut.test (frame.μ index) (t ^ 2)}) (by
    obtain ⟨limit, high⟩ := eventually_atTop.mp (frame.discrete.eventually (eventually_gt_atTop (t ^ 2)))
    apply (finite_lt_nat limit).subset
    intro index hi
    change index < limit
    by_contra! large
    have above := high index large
    cases cut <;> simp [Cut.test, above.not_ge, above.le.not_gt] at hi)

def Frame.lowVectors (frame : Frame Ω rank) (cut : Cut) (t : ℝ) :
    ↥(frame.low cut t) → Bulk Ω rank := fun index => frame.vector index.val

def spanPair (base changed : Frame Ω rank) (cut : Cut) (t : ℝ) :=
  Submodule.span ℂ (range (base.lowVectors cut t) ∪ range (changed.lowVectors cut t))

instance finite_spanPair (base changed : Frame Ω rank) (cut : Cut) (t : ℝ) :
    FiniteDimensional ℂ (spanPair base changed cut t) :=
  FiniteDimensional.span_of_finite _ ((finite_range _).union (finite_range _))

def includeModes {frame : Frame Ω rank} {cut : Cut} {t : ℝ} {space : Submodule ℂ (Bulk Ω rank)}
    (contains : range (frame.lowVectors cut t) ⊆ space) (index : ↥(frame.low cut t)) : space :=
  ⟨frame.lowVectors cut t index, contains (mem_range_self index)⟩

def projectorDistance (base changed : Frame Ω rank) (cut : Cut) (t : ℝ) :=
  let space := spanPair base changed cut t
  let first : range (base.lowVectors cut t) ⊆ space := fun _ hi => Submodule.subset_span (Or.inl hi)
  let second : range (changed.lowVectors cut t) ⊆ space := fun _ hi => Submodule.subset_span (Or.inr hi)
  specTraceNorm (specProjector (includeModes second) - specProjector (includeModes first))

def interior (Ω : Set (V d)) (rank : ℕ) (ψ : Func d) : ℂ :=
  rank * (a d : ℂ) * ∫ pos, ψ pos ∂dx Ω

def face (projection : MatrixProjection Ω rank) (ψ : Func d) : ℂ :=
  (b d : ℂ) * ∫ pos, ψ pos * Matrix.trace (1 - projection.P pos - projection.P pos) ∂area Ω

def weighted (projection : MatrixProjection Ω rank) (frame : Frame Ω rank) (cut : Cut)
    (ψ : Func d) (t : ℝ) : ℂ :=
  (∑ index ∈ frame.low cut t, observation Ω ψ (frame.field index)) -
    interior Ω rank ψ * (t : ℂ) ^ d - face projection ψ * (t : ℂ) ^ (d - 1)

def UniformC : Prop :=
  ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω → ∀ rank : ℕ, 0 < rank →
  ∀ (projection : MatrixProjection Ω rank) (radius : ℝ), 0 ≤ radius →
    (∀ operator : Term Ω rank, operator.IsSymmetric → ‖operator‖ ≤ radius →
      ∃ frame, Realizes projection operator frame) ∧
    ∀ base, Realizes projection 0 base → ∀ β : ℝ, 0 < β → β < 1 / 2 →
      (∃ bound : ℝ, 0 < bound ∧ ∀ᶠ t in atTop, ∀ operator : Term Ω rank,
        operator.IsSymmetric → ‖operator‖ ≤ radius → ∀ changed, Realizes projection operator changed →
        ∀ cut, projectorDistance base changed cut t ≤ bound * t ^ (d - 1) * dynamicInf Ω β t) ∧
      (∀ ψ, ContDiff ℝ ∞ ψ → ∃ bound : ℝ, 0 < bound ∧ ∀ᶠ t in atTop, ∀ operator : Term Ω rank,
        operator.IsSymmetric → ‖operator‖ ≤ radius → ∀ changed, Realizes projection operator changed →
        ∀ cut, ‖weighted projection changed cut ψ t‖ ≤ bound * t ^ (d - 1) * dynamicInf Ω β t)

end Weyl.VectorWall
