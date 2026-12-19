module
public import TwoTermWeylLawLean.R7InteriorMean

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ ψ : Func d}

def mainMean (d : ℕ) (t : ℝ) := 2 / ((d:ℝ)+2) * a d * t^(d+2)

def meanError (h : BasisFor Ω D σ S) (c : Cut) (t : ℝ) (x : V d) :=
  (∑ j ∈ (finite_below h c t).toFinset, (t^2-S.μ j)*‖(S.φ j).f x‖^2) - mainMean d t

theorem error_weight (hΩ : Domain Ω) (h : BasisFor Ω D σ S) (hp : ContDiff ℝ ∞ φ)
    (c : Cut) (t : ℝ) :
    Integrable (fun x => ‖φ x‖^2 * meanError h c t x) (dx Ω) ∧
    (∫ x, ‖φ x‖^2 * meanError h c t x ∂dx Ω) = localMean h φ c t - mainMean d t * mass Ω φ := by
  let L := (finite_below h c t).toFinset
  have hi (j : ℕ) (_ : j ∈ L) := (packet_energy hΩ h hp j).2.1.const_mul (t^2-S.μ j)
  have hj := (square_int hΩ hp.continuous.norm).mul_const (mainMean d t)
  simp only [meanError,mul_sub,Finset.mul_sum,mul_left_comm (‖φ _‖^2) (_ - S.μ _) _]
  refine ⟨(integrable_finsetSum L hi).sub hj,?_⟩
  rw [integral_sub (integrable_finsetSum L hi) hj,integral_finsetSum L hi,integral_mul_const]
  simp only [localMean,mass,Pi.mul_apply,norm_mul,mul_pow,integral_const_mul,L,mul_comm (mainMean d t)]

theorem error_smooth (hΩ : Domain Ω) (h : BasisFor Ω D σ S) {w : V d → ℝ}
    (hw : ContDiff ℝ ∞ w) (hs : tsupport w ⊆ Ω) (c : Cut) (t : ℝ) :
    ContDiff ℝ ∞ (fun x => w x * meanError h c t x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ Ω
  · unfold meanError
    refine hw.contDiffAt.mul ((ContDiffAt.sum fun i _ => contDiffAt_const.mul ?_).sub contDiffAt_const)
    exact ((h.1 i).2.1.contDiffAt (hΩ.2.2.1.mem_nhds hx)).norm_sq (𝕜:=ℂ)
  refine (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq ?_
  filter_upwards [isClosed_tsupport w |>.isOpen_compl.mem_nhds (show x ∉ tsupport w from
    mt (@hs x) hx)] with y hy
  simp [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport w from hy)]

end Weyl.Packets
