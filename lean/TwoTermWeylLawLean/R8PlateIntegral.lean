module
public import TwoTermWeylLawLean.R8PlateSymbol

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Windows Module

variable {d n : ℕ} {Ω : Set (V d)} {S : Spectrum d} {f g k : Func d}

theorem plate_integral (hΩ : Domain Ω) (hf : ContDiff ℝ ∞ f) (α : ℝ) :
    Integrable (fun x => plateQ α (coordJet f x 2)) (dx Ω) ∧
    (∫ x, plateQ α (coordJet f x 2) ∂dx Ω) = plateEnergy Ω α f := by
  have hi (I : Fin 2 → Fin d) :=
    bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 (Clamped.smooth hf I).continuous
  have he : Integrable (fun x => sqH (coordJet f x 2)) (dx Ω) :=
    integrable_finsetSum _ fun I _ => (hi I).norm.integrable_sq
  have hl : MemLp (lap f) 2 (dx Ω) :=
    memLp_finsetSum Finset.univ (fun i _ => hi (fun _ => i))
  have hh := hl.norm.integrable_sq
  refine ⟨(he.const_mul (1-α)).add (hh.const_mul α),?_⟩
  change (∫ x, (1-α)*sqH (coordJet f x 2) + α*‖lap f x‖^2 ∂dx Ω) = _
  rw [integral_add (he.const_mul _) (hh.const_mul _),integral_const_mul,integral_const_mul]
  rfl

end Weyl.Packets
