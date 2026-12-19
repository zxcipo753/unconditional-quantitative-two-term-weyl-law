module
public import TwoTermWeylLawLean.R6Defect

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}


variable {w : V d → ℝ}

theorem localized (hΩ : Domain Ω) (h : BasisFor Ω D σ S) (hw : ContDiff ℝ ∞ w)
    (hs : tsupport w ⊆ Ω) (c : Cut) (t : ℝ) :
    ContDiff ℝ ∞ (fun x => w x * residual S c t x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ Ω
  · simp only [residual,diagonal_finite c t _ (finite_below h c t)]
    refine hw.contDiffAt.mul ((ContDiffAt.sum fun i _ => ?_).sub contDiffAt_const)
    exact ((h.1 i).2.1.contDiffAt (hΩ.2.2.1.mem_nhds hx)).norm_sq (𝕜:=ℂ)
  refine (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq ?_
  filter_upwards [isClosed_tsupport w |>.isOpen_compl.mem_nhds (show x ∉ tsupport w from
    mt (@hs x) hx)] with y hy
  simp [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport w from hy)]

end Weyl.Packets
