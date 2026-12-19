module
public import TwoTermWeylLawLean.Reflection

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal ComplexConjugate

namespace Weyl.HalfSpace

variable {d p : ℕ}

open scoped RealInnerProductSpace

variable {N : V d}

def reflected (w : Wall) (N u : V d) := w.sign • reflect N u

/-- Stress contracted against the fixed unit normal, without the
common factor i of a plane wave. -/
def traction (l μ : ℝ) (N ξ u : V d) :=
  (l * ⟪ξ,u⟫) • N + (μ * ⟪ξ,N⟫) • u + (μ * ⟪u,N⟫) • ξ

def navier (l μ : ℝ) (ξ u : V d) :=
  (μ * ⟪ξ,ξ⟫) • u + ((l+μ) * ⟪ξ,u⟫) • ξ

theorem reflection_dot (hn : ⟪N,N⟫ = 1) (ξ u : V d) :
    ⟪reflect N ξ,reflect N u⟫ = ⟪ξ,u⟫ := by
  simp only [reflect,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    hn,real_inner_comm N u]
  ring

theorem reflection_normal (hn : ⟪N,N⟫ = 1) (ξ : V d) :
    ⟪reflect N ξ,N⟫ = -⟪ξ,N⟫ := by
  rw [reflect,inner_sub_left,real_inner_smul_left,hn]
  ring

theorem navier_covariant (hn : ⟪N,N⟫ = 1) (w : Wall) (l μ : ℝ) (ξ u : V d) :
    navier l μ (reflect N ξ) (reflected w N u) = reflected w N (navier l μ ξ u) := by
  simp only [navier,reflected,real_inner_smul_right,reflection_dot hn]
  simp only [reflect,inner_add_left,real_inner_smul_left]
  module

theorem traction_covariant (hn : ⟪N,N⟫ = 1) (w : Wall) (l μ : ℝ) (ξ u : V d) :
    traction l μ N (reflect N ξ) (reflected w N u) =
      -reflected w N (traction l μ N ξ u) := by
  simp only [traction,reflected,real_inner_smul_right,real_inner_smul_left,
    reflection_dot hn,reflection_normal hn]
  simp only [reflect,inner_add_left,real_inner_smul_left,hn]
  module

theorem mixed_reflection (hn : ⟪N,N⟫ = 1) (w : Wall) (l μ : ℝ) (ξ u : V d) :
    let v := u + reflected w N u
    let T := traction l μ N ξ u + traction l μ N (reflect N ξ) (reflected w N u)
    match w with
    | .dirichlet => tang N v = 0 ∧ ⟪T,N⟫ = 0
    | .neumann => ⟪v,N⟫ = 0 ∧ tang N T = 0 := by
  dsimp only
  rw [traction_covariant hn]
  cases w <;> simp only [reflected,Wall.sign,tang,inner_add_left,inner_neg_left,real_inner_smul_left,
    reflect,inner_sub_left,hn] <;>
    constructor <;> first | ring1 | module

theorem incompressible (hn : ⟪N,N⟫ = 1) {ξ u : V d} (hu : ⟪ξ,u⟫ = 0) :
    ⟪reflect N ξ,reflected .neumann N u⟫ = 0 := by
  rw [reflected,real_inner_smul_right,reflection_dot hn,hu,mul_zero]

end Weyl.HalfSpace
