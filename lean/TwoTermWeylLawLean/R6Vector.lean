module
public import TwoTermWeylLawLean.R6Plate
public import TwoTermWeylLawLean.R5Gate

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}


open Windows

def fieldOf (u : Fin d → Func d) : VectorField d :=
  fun i => (u i, fun j => partialAt j (u i), 0)

theorem field_mixed (hΩ : Domain Ω) {u : Fin d → Func d} (hu : ∀ i, clamped Ω 1 (u i))
    (w : Wall) : mixed Ω w (fieldOf u) := by
  refine ⟨fun i => (smooth_essential hΩ.2.2.1 hΩ.2.2.2.1 (Impact.wall_null hΩ) (hu i).1
    (Clamped.wall (hu i) le_rfl)).1,Eventually.of_forall fun y => ?_⟩
  cases w
  · exact ⟨0,fun _ => (zero_mul _).symm⟩
  simp [fieldOf,VectorField.entry]

theorem div_mass (hΩ : Domain Ω) {u : Fin d → Func d} (hu : ∀ i, clamped Ω 1 (u i)) :
    mass Ω (div (fieldOf u)) =
      ∑ i, ∑ j, (pair Ω (partialAt i (u i)) (partialAt j (u j))).re := by
  let g := fun i => partialAt i (u i)
  have hi (i) := bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 (smooth_partial (hu i).1 i).continuous
  have hh (i j) : Integrable (fun x => g i x * conj (g j x)) (dx Ω) :=
    (hi i).integrable_mul (hi j).star
  have he : pair Ω (div (fieldOf u)) (div (fieldOf u)) =
      ∑ i, ∑ j, pair Ω (g i) (g j) := by
    simp only [pair,div,fieldOf,VectorField.entry,map_sum,Finset.sum_mul,g]
    simp only [Finset.mul_sum]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hh i j)]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hh i j
  rw [pair_self_real] at he
  simpa only [Complex.ofReal_re,Complex.re_sum,g] using congrArg Complex.re he

end Weyl.Packets
